module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Qixin Zhang, Shi Fu, Shengminjie Chen, Chao Qian, and
Dacheng Tao, "When Weak Submodularity Meets Matroids: How Does Standard Greedy
Behave?", arXiv:2610.26967 (v2), https://arxiv.org/abs/2610.26967v2. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2610_26967.LowerUniversal

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Refined Near-One and Uniform Lower Bounds for Forward Greedy

Refined lower-bound analysis for standard forward greedy maximization of normalized monotone
`γ`-weakly submodular functions under matroid constraints in the near-submodular regime
`γ ∈ [1 / 2, 1)` and the resulting uniform lower bound across `γ ∈ (0, 1]`:

1. **Refined polynomial `polyD`**: `polyD γ = 60 - 15 * γ + γ ^ 2`, positivity, and comparison
   identity `polyD γ - 14 * polyB γ = 18 + 27 * (1 - γ) - 13 * (1 - γ) ^ 2`.
2. **Refined delayed marginal and prefix bounds**: geometric-weight batch combination proving
   `near_delayed_marginal_le`, prefix OPT inequalities `near_prefix_opt_le` (for both `t = 0` and
   `1 ≤ t < r`) and `near_prefix_opt_terminal_le` (`t = r`).
3. **Near-one and uniform worst-case lower bounds**: `near_lower_of_seq`,
   `greedyApproxRatio_ge_near`, `greedyApproxRatio_ge_uniform_fourth`, and the full four-term
   uniform lower bound `greedyApproxRatio_ge_uniform`.

## Main declarations

* `polyD`, `polyD_def`, `polyD_pos`, `polyD_sub_fourteen_mul_polyB`.
* `near_delayed_marginal_le`, `near_prefix_opt_le`, `near_prefix_opt_terminal_le`.
* `near_lower_of_seq`, `greedyApproxRatio_ge_near`, `greedyApproxRatio_ge_uniform_fourth`,
  `greedyApproxRatio_ge_uniform`.

## Source correspondence

From `Zhang_Greedy_Weak_Submodularity_arXiv.tex`
(`arXiv:2610.26967v2`, Section 4.2 and Appendix B.8–B.10):

* `\label{lem:near-delayed}`, `\label{eq:near-delayed}`: `near_delayed_marginal_le`.
* `\label{lem:near-prefix}`, `\label{eq:near-prefix-terminal}`:
  `polyD`, `near_prefix_opt_le`, `near_prefix_opt_terminal_le`.
* `\label{thm:near-lower}`, `\label{eq:near-lower}`: `near_lower_of_seq`,
  `greedyApproxRatio_ge_near`.
* `\label{thm:uniform-lower}`, `\label{eq:uniform-lower}`: `greedyApproxRatio_ge_uniform_fourth`,
  `greedyApproxRatio_ge_uniform`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_26967

/-! ### 1. Refined Polynomial `polyD` -/

section PolyD

/-- Auxiliary quadratic polynomial `D_γ = 60 - 15 * γ + γ ^ 2` for the near-submodular lower
bound. -/
def polyD (γ : ℝ) : ℝ := 60 - 15 * γ + γ ^ 2

/-- Definitional equality for `polyD`. -/
theorem polyD_def (γ : ℝ) : polyD γ = 60 - 15 * γ + γ ^ 2 := rfl

/-- `polyD γ` is strictly positive for every `γ : ℝ`. -/
theorem polyD_pos (γ : ℝ) : 0 < polyD γ := by
  rw [polyD_def]
  nlinarith [sq_nonneg (γ - 15 / 2)]

/-- Algebraic comparison identity between `polyD γ` and `14 * polyB γ`. -/
theorem polyD_sub_fourteen_mul_polyB (γ : ℝ) :
    polyD γ - 14 * polyB γ = 18 + 27 * (1 - γ) - 13 * (1 - γ) ^ 2 := by
  rw [polyD_def, polyB_def]
  ring

end PolyD

/-! ### 2. Refined Delayed Marginal and Prefix Bounds -/

section NearDelayedAndPrefix

private lemma base_card_eq_rank {U : Type*} {M : Matroid U} {r : ℕ} (hr : M.rank = r)
    {B : Finset U} (hB : M.IsBase (B : Set U)) : B.card = r := by
  have hne : M.eRank ≠ ⊤ := by
    rw [← hB.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard]
    exact ENat.natCast_ne_top B.card
  exact Nat.cast_injective (R := ℕ∞) (by
    rw [← Set.encard_coe_eq_coe_finsetCard, hB.encard_eq_eRank, ← hr, M.rank_def,
      ENat.natCast_toNat hne])

private lemma card_filter_ge_fin (r t : ℕ) :
    (Finset.univ.filter fun j : Fin r ↦ t ≤ j.val).card = r - t := by
  rw [← Nat.card_Ico t r]
  refine Finset.card_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
  obtain ⟨htm, hmr⟩ := Finset.mem_Ico.mp hm
  exact ⟨⟨m, hmr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htm⟩, rfl⟩

private lemma filter_ge_fin_eq_empty (m : ℕ) :
    (Finset.univ.filter fun j : Fin m ↦ m ≤ j.val) = ∅ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
  exact j.isLt

private lemma sum_range_greedyGain_eq {U : Type*} [DecidableEq U] {M : Matroid U}
    {f : Finset U → ℝ} {r : ℕ} {S : ℕ → Finset U}
    (hS : IsForwardGreedySeq M f r S) (hf0 : f ∅ = 0) (t : ℕ) :
    ∑ k ∈ Finset.range t, greedyGain f S (k + 1) = greedyVal f S t := by
  induction t with
  | zero => simp [greedyVal_apply, hS.init, hf0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, greedyVal_apply, greedyVal_apply, greedyGain_succ]
    ring

private lemma sum_range_mul_greedyGain_eq {U : Type*} (f : Finset U → ℝ) (S : ℕ → Finset U)
    (t : ℕ) :
    ∑ j ∈ Finset.range t, ((j + 1 : ℕ) : ℝ) * greedyGain f S (j + 1) = weightedGain f S t := by
  induction t with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, weightedGain_succ]

private lemma marginalReturn_le_greedyGain_succ {U : Type*} [DecidableEq U] {M : Matroid U}
    {f : Finset U → ℝ} {r : ℕ} {S : ℕ → Finset U} (hS : IsForwardGreedySeq M f r S)
    {t : ℕ} (htr : t < r) {e : U} (he_not : e ∉ S t)
    (he_ind : M.Indep (insert e (S t) : Set U)) :
    marginalReturn f e (S t) ≤ greedyGain f S (t + 1) := by
  have ht1 : 1 ≤ t + 1 := Nat.succ_pos t
  have ht1r : t + 1 ≤ r := Nat.succ_le_of_lt htr
  have hs_eq := greedySeq_eq_insert_greedyStepElem hS ht1 ht1r
  rw [Nat.add_sub_cancel] at hs_eq
  have hmax := greedyStepElem_max hS ht1 ht1r
    (by rwa [Nat.add_sub_cancel]) (by rwa [Nat.add_sub_cancel])
  rw [Nat.add_sub_cancel] at hmax
  exact hmax.trans_eq (by rw [marginalReturn_def, ← hs_eq, greedyGain_succ])

private lemma opt_sub_greedy_le_sum_ordering {U : Type*} [DecidableEq U] {f : Finset U → ℝ}
    {γ : ℝ} (hf_mono : Monotone f) (hws : IsWeaklySubmodular f γ) (hγ0 : 0 ≤ γ)
    (S : ℕ → Finset U) {r : ℕ} {O : Finset U} {o : Fin r → U}
    (ho_inj : Function.Injective o) (ho_img : Finset.univ.image o = O) (t : ℕ) :
    γ * (f O - greedyVal f S t) ≤ ∑ i : Fin r, marginalReturn f (o i) (S t) := by
  have hws_st := hws.apply (Finset.subset_union_left (s₁ := S t) (s₂ := O))
  have hsdiff : (S t ∪ O) \ S t = O \ S t := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hsum_sdiff :
      ∑ e ∈ O \ S t, marginalReturn f e (S t) = ∑ e ∈ O, marginalReturn f e (S t) :=
    Finset.sum_subset Finset.sdiff_subset fun e heO heNot ↦ marginalReturn_of_mem f
      (by by_contra hnot; exact heNot (Finset.mem_sdiff.mpr ⟨heO, hnot⟩))
  have hsum_img :
      ∑ e ∈ O, marginalReturn f e (S t) = ∑ i : Fin r, marginalReturn f (o i) (S t) := by
    rw [← ho_img, Finset.sum_image (fun a _ b _ hab ↦ ho_inj hab)]
  rw [hsdiff, hsum_sdiff, hsum_img] at hws_st
  have hmul : γ * (f O - greedyVal f S t) ≤ γ * (f (S t ∪ O) - f (S t)) := by
    rw [greedyVal_apply]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hf_mono Finset.subset_union_right) _) hγ0
  exact hmul.trans hws_st

private lemma sum_Ico_greedyGain_eq {U : Type*} {f : Finset U → ℝ} {S : ℕ → Finset U}
    (i₀ u v : ℕ) (huv : u ≤ v) :
    ∑ j ∈ Finset.Ico u v, greedyGain f S (i₀ + j + 1) =
      f (S (i₀ + v)) - f (S (i₀ + u)) := by
  induction v with
  | zero =>
    obtain rfl : u = 0 := Nat.eq_zero_of_le_zero huv
    simp
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hum : u ≤ m := Nat.lt_succ_iff.mp hlt
      have hico : Finset.Ico u (m + 1) = insert m (Finset.Ico u m) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.sum_insert (by simp), ih hum, greedyGain_succ, Nat.add_assoc i₀ m 1]
      ring

private lemma near_delayed_batch {U : Type*} [DecidableEq U] {M : Matroid U}
    {f : Finset U → ℝ} {γ : ℝ} {r : ℕ} {S : ℕ → Finset U}
    (hf_mono : Monotone f) (hws : IsWeaklySubmodular f γ) (hS : IsForwardGreedySeq M f r S)
    {o : Fin r → U} (i : Fin r) {h u v : ℕ} (hih : i.val + h ≤ r) (huv : u < v) (hvh : v ≤ h) :
    γ * marginalReturn f (o i) (S (i.val + v)) - marginalReturn f (o i) (S (i.val + u)) +
        γ * ∑ j ∈ Finset.Ico u v, greedyGain f S (i.val + j + 1) -
        ((v - u : ℕ) : ℝ) * greedyGain f S (i.val + u + 1) ≤
      0 := by
  let A : Finset U := S (i.val + u)
  let B : Finset U := S (i.val + v)
  let C : Finset U := insert (o i) B
  have hiur : i.val + u < r := by omega
  have hivr : i.val + v ≤ r := by omega
  have hAB : A ⊆ B := hS.mono (Nat.add_le_add_left huv.le i.val) hivr
  have hsub : C \ A ⊆ insert (o i) (B \ A) := fun e he ↦ by
    obtain ⟨heC, heA⟩ := Finset.mem_sdiff.mp he
    rcases Finset.mem_insert.mp heC with rfl | heB
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨heB, heA⟩)
  have hsum_sub :
      ∑ e ∈ C \ A, marginalReturn f e A ≤
        marginalReturn f (o i) A + ∑ e ∈ B \ A, marginalReturn f e A := by
    have h1 : ∑ e ∈ C \ A, marginalReturn f e A ≤
        ∑ e ∈ insert (o i) (B \ A), marginalReturn f e A :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hf_mono.marginalReturn_nonneg e A
    by_cases hoi : o i ∈ B \ A
    · rw [Finset.insert_eq_of_mem hoi] at h1
      linarith [hf_mono.marginalReturn_nonneg (o i) A]
    · rwa [Finset.sum_insert hoi] at h1
  have hterm_le : ∀ e ∈ B \ A, marginalReturn f e A ≤ greedyGain f S (i.val + u + 1) := by
    intro e he
    obtain ⟨heB, heA⟩ := Finset.mem_sdiff.mp he
    have he_ind : M.Indep (insert e A : Set U) :=
      (hS.indep hivr).subset (Finset.coe_insert e A ▸
        Finset.coe_subset.mpr (Finset.insert_subset_iff.mpr ⟨heB, hAB⟩))
    exact marginalReturn_le_greedyGain_succ hS hiur heA he_ind
  have hcard : (B \ A).card = v - u := by
    rw [Finset.card_sdiff_of_subset hAB, hS.card_eq hivr, hS.card_eq hiur.le]
    omega
  have hBA_sum : ∑ e ∈ B \ A, marginalReturn f e A ≤
      ((v - u : ℕ) : ℝ) * greedyGain f S (i.val + u + 1) := calc
    ∑ e ∈ B \ A, marginalReturn f e A
        ≤ ∑ _e ∈ B \ A, greedyGain f S (i.val + u + 1) := Finset.sum_le_sum hterm_le
    _ = ((v - u : ℕ) : ℝ) * greedyGain f S (i.val + u + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hdecomp : f C - f A =
      marginalReturn f (o i) B + ∑ j ∈ Finset.Ico u v, greedyGain f S (i.val + j + 1) := by
    rw [sum_Ico_greedyGain_eq i.val u v huv.le, marginalReturn_def]
    dsimp [C, B, A]
    ring
  have hws_ac := hws.apply (hAB.trans (Finset.subset_insert (o i) B))
  rw [hdecomp] at hws_ac
  linarith

private lemma near_delayed_weights {γ : ℝ} {h : ℕ} (hγ_lo : 1 / 2 ≤ γ) (hγ_hi : γ < 1)
    (hh : 1 ≤ h) :
    let M : ℝ := 3 + (1 - γ) * (h : ℝ)
    let z : ℝ := 1 + (1 - γ) / M
    let L : ℕ := Nat.ceil (5 * M)
    let G : ℝ := ∑ a ∈ Finset.range L, z ^ a
    0 < M ∧ 0 < z ∧ 1 ≤ L ∧ 0 < G ∧ (L : ℝ) ≤ γ * G ∧ 1 ≤ γ * z ^ L ∧
      z ^ (h - 1) ≤ Real.exp 1 ∧ (1 - γ + (L : ℝ)) * z ^ (h - 1) ≤ 15 * M := by
  intro M z L G
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_hi
  have hM_ge3 : 3 ≤ M := by
    have : 0 ≤ (1 - γ) * (h : ℝ) := mul_nonneg h1γ_pos.le (Nat.cast_nonneg h)
    dsimp [M]
    linarith
  have hM_pos : 0 < M := by linarith
  have hz_gt1 : 1 < z := by
    have : 0 < (1 - γ) / M := div_pos h1γ_pos hM_pos
    dsimp [z]
    linarith
  have hz_pos : 0 < z := by linarith
  have hL_ge_5M : 5 * M ≤ (L : ℝ) := Nat.le_ceil (5 * M)
  have hL_lt : (L : ℝ) < 5 * M + 1 := Nat.ceil_lt_add_one (by linarith)
  have hL_ge15 : 15 ≤ L := by
    have : (14 : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast (by linarith : (15 : ℝ) ≤ L) |>.trans' le_rfl
  have hL1 : 1 ≤ L := by omega
  have hG_ge : (L : ℝ) * (1 + (1 - γ) * ((L : ℝ) - 1) / (2 * M)) ≤ G := by
    have hterm : ∀ a ∈ Finset.range L, 1 + (a : ℝ) * ((1 - γ) / M) ≤ z ^ a := fun a _ ↦ by
      have hq : -2 ≤ (1 - γ) / M := by
        have : 0 ≤ (1 - γ) / M := div_nonneg h1γ_pos.le hM_pos.le
        linarith
      exact one_add_mul_le_pow hq a
    have hsum_lin : ∑ a ∈ Finset.range L, (1 + (a : ℝ) * ((1 - γ) / M)) =
        (L : ℝ) * (1 + (1 - γ) * ((L : ℝ) - 1) / (2 * M)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.sum_mul]
      have hnat : (∑ a ∈ Finset.range L, (a : ℝ)) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
        clear hterm hL_ge_5M hL_lt hL_ge15 hL1
        induction L with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      rw [hnat]
      have hM_ne : M ≠ 0 := hM_pos.ne'
      field_simp [hM_ne]
    exact hsum_lin.symm.trans_le (Finset.sum_le_sum hterm)
  have hG_lb : (L : ℝ) ≤ γ * G := by
    have h1 : 5 * M - 1 ≤ (L : ℝ) - 1 := by linarith
    have h2 : 1 + (1 - γ) * (5 * M - 1) / (2 * M) ≤
        1 + (1 - γ) * ((L : ℝ) - 1) / (2 * M) := by
      gcongr
    have h3 : 1 + 2 * (1 - γ) ≤ 1 + (1 - γ) * (5 * M - 1) / (2 * M) := by
      have hnum : 4 * M ≤ 5 * M - 1 := by linarith
      have hden : 0 < 2 * M := by linarith
      have hfrac : 2 ≤ (5 * M - 1) / (2 * M) := (le_div_iff₀ hden).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hfrac h1γ_pos.le
      rw [mul_div_assoc]
      linarith
    have h4 : 1 ≤ γ * (1 + 2 * (1 - γ)) := by nlinarith
    have h5 : (L : ℝ) * (1 + 2 * (1 - γ)) ≤ G :=
      (mul_le_mul_of_nonneg_left (h3.trans h2) (Nat.cast_nonneg L)).trans hG_ge
    have h6 : (L : ℝ) ≤ (L : ℝ) * (γ * (1 + 2 * (1 - γ))) :=
      le_mul_of_one_le_right (Nat.cast_nonneg L) h4
    nlinarith
  have hG_pos : 0 < G := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    have hγ_pos : 0 < γ := by linarith
    nlinarith
  have hzL_ge : 1 ≤ γ * z ^ L := by
    have hgeom : (z - 1) * G = z ^ L - 1 := by
      dsimp [G]
      rw [mul_geom_sum]
    have hz1 : z - 1 = (1 - γ) / M := by dsimp [z]; ring
    rw [hz1] at hgeom
    have hmul : 1 - γ ≤ ((1 - γ) / M) * (γ * G) := by
      have hM_le_L : M ≤ (L : ℝ) := by linarith
      have h1 : M ≤ γ * G := hM_le_L.trans hG_lb
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg h1γ_pos.le hM_pos.le)
      have hM_ne : M ≠ 0 := hM_pos.ne'
      rwa [show ((1 - γ) / M) * M = 1 - γ from by field_simp [hM_ne]] at h2
    nlinarith
  have hzh1_le : z ^ (h - 1) ≤ Real.exp 1 := by
    have hexp1 : z ≤ Real.exp ((1 - γ) / M) := by
      dsimp [z]
      linarith [Real.add_one_le_exp ((1 - γ) / M)]
    have hexp2 : z ^ (h - 1) ≤ Real.exp (((h - 1 : ℕ) : ℝ) * ((1 - γ) / M)) := by
      calc z ^ (h - 1) ≤ (Real.exp ((1 - γ) / M)) ^ (h - 1) :=
            pow_le_pow_left₀ hz_pos.le hexp1 (h - 1)
        _ = Real.exp (((h - 1 : ℕ) : ℝ) * ((1 - γ) / M)) := (Real.exp_nat_mul _ _).symm
    have harg : ((h - 1 : ℕ) : ℝ) * ((1 - γ) / M) ≤ 1 := by
      have hh1_le : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by
        exact_mod_cast Nat.sub_le h 1
      have hmul1 : ((h - 1 : ℕ) : ℝ) * ((1 - γ) / M) ≤ (h : ℝ) * ((1 - γ) / M) :=
        mul_le_mul_of_nonneg_right hh1_le (div_nonneg h1γ_pos.le hM_pos.le)
      have hmul2 : (h : ℝ) * ((1 - γ) / M) ≤ 1 := by
        rw [show (h : ℝ) * ((1 - γ) / M) = ((1 - γ) * (h : ℝ)) / M from by ring,
          div_le_one hM_pos]
        dsimp [M]
        linarith
      exact hmul1.trans hmul2
    exact hexp2.trans (Real.exp_le_exp.mpr harg)
  have hfinal : (1 - γ + (L : ℝ)) * z ^ (h - 1) ≤ 15 * M := by
    have h1 : 1 - γ + (L : ℝ) ≤ (11 / 2) * M := by linarith
    have hexp_bound : (11 / 2 : ℝ) * Real.exp 1 ≤ 15 := by
      linarith [Real.exp_one_lt_d9]
    have hz_nonneg : 0 ≤ z ^ (h - 1) := pow_nonneg hz_pos.le (h - 1)
    calc (1 - γ + (L : ℝ)) * z ^ (h - 1)
        ≤ ((11 / 2) * M) * Real.exp 1 :=
          mul_le_mul h1 hzh1_le hz_nonneg (by positivity)
      _ = M * ((11 / 2) * Real.exp 1) := by ring
      _ ≤ M * 15 := mul_le_mul_of_nonneg_left hexp_bound hM_pos.le
      _ = 15 * M := by ring
  exact ⟨hM_pos, hz_pos, hL1, hG_pos, hG_lb, hzL_ge, hzh1_le, hfinal⟩

private lemma sum_Icc_weight_eq {z G : ℝ} (hz : z ≠ 0) (hG0 : G ≠ 0) {L : ℕ}
    (hG : G = ∑ a ∈ Finset.range L, z ^ a) (h m : ℤ) :
    ∑ k ∈ Finset.Icc (m + 1 - (L : ℤ)) m, z ^ (h - 1 - k) / G = z ^ (h - 1 - m) := by
  have hbij :
      ∑ k ∈ Finset.Icc (m + 1 - (L : ℤ)) m, z ^ (h - 1 - k) / G =
        ∑ a ∈ Finset.range L, (z ^ (h - 1 - m) / G) * z ^ a := by
    refine Finset.sum_bij (fun k _ ↦ (m - k).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro a ha
      rw [Finset.mem_range] at ha
      refine ⟨m - (a : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hpow : h - 1 - k = (h - 1 - m) + ((m - k).toNat : ℤ) := by omega
      rw [hpow, zpow_add₀ hz, zpow_natCast]
      ring
  rw [hbij, ← Finset.mul_sum, ← hG, div_mul_cancel₀ _ hG0]

private lemma sum_Icc_nonpos_weight {z G : ℝ} (hz : z ≠ 0) (hG0 : G ≠ 0) {L : ℕ}
    (hG : G = ∑ a ∈ Finset.range L, z ^ a) {h : ℕ} (hh : 1 ≤ h) :
    ∑ k ∈ (Finset.Icc (1 - (L : ℤ)) ((h : ℤ) - 1)).filter (fun k ↦ k ≤ 0),
        z ^ ((h : ℤ) - 1 - k) / G =
      z ^ (h - 1) := by
  have hf1 : (Finset.Icc (1 - (L : ℤ)) ((h : ℤ) - 1)).filter (fun k ↦ k ≤ 0) =
      Finset.Icc (1 - (L : ℤ)) 0 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hf1]
  have hw0 := sum_Icc_weight_eq hz hG0 hG (h : ℤ) 0
  rwa [show (0 : ℤ) + 1 - (L : ℤ) = 1 - (L : ℤ) by ring,
    show (h : ℤ) - 1 - 0 = ((h - 1 : ℕ) : ℤ) by omega, zpow_natCast] at hw0

private lemma sum_Icc_pos_eq_Ico (L h : ℕ) (g : ℤ → ℕ → ℝ) :
    ∑ k ∈ (Finset.Icc (1 - (L : ℤ)) ((h : ℤ) - 1)).filter (fun k ↦ ¬ k ≤ 0), g k k.toNat =
      ∑ j ∈ Finset.Ico 1 h, g (j : ℤ) j := by
  refine Finset.sum_bij (fun k _ ↦ k.toNat) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, not_le] at hk
    rw [Finset.mem_Ico]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc, not_le] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    refine ⟨(j : ℤ), ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc, not_le]
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, not_le] at hk
    rw [Int.toNat_of_nonneg (by omega)]

private lemma near_delayed_sum_xv {γ z G : ℝ} (hz : z ≠ 0) (hG0 : G ≠ 0) {L h : ℕ}
    (hG : G = ∑ a ∈ Finset.range L, z ^ a) (hL1 : 1 ≤ L) (hh : 1 ≤ h) (x : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (1 - (L : ℤ)) ((h : ℤ) - 1),
        (z ^ ((h : ℤ) - 1 - k) / G) * (γ * x (min h (k + (L : ℤ)).toNat)) =
      γ * x h +
        ∑ j ∈ Finset.Ico 1 h, γ * z ^ L * (z ^ ((h : ℤ) - 1 - (j : ℤ)) / G) * x j := by
  let K_idx : Finset ℤ := Finset.Icc (1 - (L : ℤ)) ((h : ℤ) - 1)
  let w : ℤ → ℝ := fun k ↦ z ^ ((h : ℤ) - 1 - k) / G
  let v : ℤ → ℕ := fun k ↦ min h (k + (L : ℤ)).toNat
  change ∑ k ∈ K_idx, w k * (γ * x (v k)) =
    γ * x h + ∑ j ∈ Finset.Ico 1 h, γ * z ^ L * w (j : ℤ) * x j
  rw [← Finset.sum_filter_add_sum_filter_not K_idx (fun k ↦ (h : ℤ) - (L : ℤ) ≤ k)]
  have hf1 : K_idx.filter (fun k ↦ (h : ℤ) - (L : ℤ) ≤ k) =
      Finset.Icc ((h : ℤ) - (L : ℤ)) ((h : ℤ) - 1) := by
    ext k
    simp only [K_idx, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hpart1 : ∑ k ∈ K_idx.filter (fun k ↦ (h : ℤ) - (L : ℤ) ≤ k), w k * (γ * x (v k)) =
      γ * x h := by
    rw [hf1]
    have hterm : ∀ k ∈ Finset.Icc ((h : ℤ) - (L : ℤ)) ((h : ℤ) - 1),
        w k * (γ * x (v k)) = w k * (γ * x h) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hvk : v k = h := by dsimp [v]; omega
      rw [hvk]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hw1 := sum_Icc_weight_eq hz hG0 hG (h : ℤ) ((h : ℤ) - 1)
    rw [show ((h : ℤ) - 1) + 1 - (L : ℤ) = (h : ℤ) - (L : ℤ) by ring,
      show (h : ℤ) - 1 - ((h : ℤ) - 1) = 0 by ring, zpow_zero] at hw1
    change (∑ k ∈ Finset.Icc ((h : ℤ) - (L : ℤ)) ((h : ℤ) - 1), w k) * (γ * x h) = γ * x h
    rw [hw1, one_mul]
  have hpart2 :
      ∑ k ∈ K_idx.filter (fun k ↦ ¬ (h : ℤ) - (L : ℤ) ≤ k), w k * (γ * x (v k)) =
        ∑ j ∈ Finset.Ico 1 h, γ * z ^ L * w (j : ℤ) * x j := by
    refine Finset.sum_bij (fun k _ ↦ (k + (L : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [K_idx, Finset.mem_filter, Finset.mem_Icc, not_le] at hk
      rw [Finset.mem_Ico]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [K_idx, Finset.mem_filter, Finset.mem_Icc, not_le] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨(j : ℤ) - (L : ℤ), ?_, by omega⟩
      simp only [K_idx, Finset.mem_filter, Finset.mem_Icc, not_le]
      omega
    · intro k hk
      simp only [K_idx, Finset.mem_filter, Finset.mem_Icc, not_le] at hk
      have hvk : v k = (k + (L : ℤ)).toNat := by dsimp [v]; omega
      have hwk : w k = z ^ L * w ((k + (L : ℤ)).toNat : ℤ) := by
        dsimp [w]
        rw [show (h : ℤ) - 1 - k = ((h : ℤ) - 1 - ((k + (L : ℤ)).toNat : ℤ)) + (L : ℤ) by omega,
          zpow_add₀ hz, zpow_natCast]
        ring
      rw [hvk, hwk]
      ring
  rw [hpart1, hpart2]

private lemma near_delayed_sum_d_pos {γ z G : ℝ} (hz : z ≠ 0) (hG0 : G ≠ 0) {L h : ℕ}
    (hG : G = ∑ a ∈ Finset.range L, z ^ a) (hh : 1 ≤ h) (d : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (1 - (L : ℤ)) ((h : ℤ) - 1),
        (z ^ ((h : ℤ) - 1 - k) / G) *
          (γ * ∑ j ∈ Finset.Ico k.toNat (min h (k + (L : ℤ)).toNat), d j) =
      γ * z ^ (h - 1) * d 0 +
        ∑ j ∈ Finset.Ico 1 h, γ * (z ^ ((h : ℤ) - 1 - (j : ℤ)) / G) * G * d j := by
  let K_idx : Finset ℤ := Finset.Icc (1 - (L : ℤ)) ((h : ℤ) - 1)
  let w : ℤ → ℝ := fun k ↦ z ^ ((h : ℤ) - 1 - k) / G
  let u : ℤ → ℕ := fun k ↦ k.toNat
  let v : ℤ → ℕ := fun k ↦ min h (k + (L : ℤ)).toNat
  change ∑ k ∈ K_idx, w k * (γ * ∑ j ∈ Finset.Ico (u k) (v k), d j) =
    γ * z ^ (h - 1) * d 0 + ∑ j ∈ Finset.Ico 1 h, γ * w (j : ℤ) * G * d j
  have hinner : ∀ k ∈ K_idx,
      w k * (γ * ∑ j ∈ Finset.Ico (u k) (v k), d j) =
        ∑ j ∈ Finset.range h, if j ∈ Finset.Ico (u k) (v k) then w k * (γ * d j) else 0 := by
    intro k _
    have hsub : Finset.Ico (u k) (v k) ⊆ Finset.range h := fun j hj ↦
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (min_le_left h _))
    rw [Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_filter (p := fun j ↦ j ∈ Finset.Ico (u k) (v k)),
      show (Finset.range h).filter (fun j ↦ j ∈ Finset.Ico (u k) (v k)) =
        Finset.Ico (u k) (v k) from by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      exact fun hj ↦ Finset.mem_range.mp (hsub hj)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hj_term : ∀ j ∈ Finset.range h,
      (∑ k ∈ K_idx, if j ∈ Finset.Ico (u k) (v k) then w k * (γ * d j) else 0) =
        γ * (w (j : ℤ) * G) * d j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_filter]
    have hf : K_idx.filter (fun k ↦ j ∈ Finset.Ico (u k) (v k)) =
        Finset.Icc ((j : ℤ) + 1 - (L : ℤ)) (j : ℤ) := by
      ext k
      simp only [K_idx, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      dsimp [u, v]
      omega
    rw [hf, ← Finset.sum_mul]
    have hwj := sum_Icc_weight_eq hz hG0 hG (h : ℤ) (j : ℤ)
    have hwj' : ∑ k ∈ Finset.Icc ((j : ℤ) + 1 - (L : ℤ)) (j : ℤ), w k = w (j : ℤ) * G := by
      dsimp [w]
      rw [hwj, div_mul_cancel₀ _ hG0]
    rw [hwj']
    ring
  rw [Finset.sum_congr rfl hj_term]
  have hsplit_range : Finset.range h = insert 0 (Finset.Ico 1 h) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit_range, Finset.sum_insert (by simp)]
  have h0 : w 0 * G = z ^ (h - 1) := by
    dsimp [w]
    rw [div_mul_cancel₀ _ hG0, show (h : ℤ) - 1 - 0 = ((h - 1 : ℕ) : ℤ) by omega,
      zpow_natCast]
  rw [Nat.cast_zero, show γ * (w 0 * G) * d 0 = γ * z ^ (h - 1) * d 0 from by rw [h0]]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma near_delayed_combine {γ : ℝ} {h : ℕ} (hγ_lo : 1 / 2 ≤ γ) (hγ_hi : γ < 1)
    (hh : 1 ≤ h) {x d : ℕ → ℝ} (hx_nonneg : ∀ ℓ ≤ h, 0 ≤ x ℓ) (hx0 : x 0 ≤ d 0)
    (hd_nonneg : ∀ j < h, 0 ≤ d j)
    (hbatch : ∀ u v : ℕ, u < v → v ≤ h →
      γ * x v - x u + γ * ∑ j ∈ Finset.Ico u v, d j - ((v - u : ℕ) : ℝ) * d u ≤ 0) :
    γ * x h ≤ 15 * (3 + (1 - γ) * (h : ℝ)) * d 0 := by
  let M : ℝ := 3 + (1 - γ) * (h : ℝ)
  let z : ℝ := 1 + (1 - γ) / M
  let L : ℕ := Nat.ceil (5 * M)
  let G : ℝ := ∑ a ∈ Finset.range L, z ^ a
  obtain ⟨_, hz_pos, hL1, hG_pos, hG_lb, hzL_ge, _, hfinal⟩ :=
    near_delayed_weights hγ_lo hγ_hi hh
  have hz_ne : z ≠ 0 := hz_pos.ne'
  have hG_ne : G ≠ 0 := hG_pos.ne'
  let w : ℤ → ℝ := fun k ↦ z ^ ((h : ℤ) - 1 - k) / G
  have hw_nonneg : ∀ k : ℤ, 0 ≤ w k := fun k ↦
    div_nonneg (zpow_nonneg hz_pos.le _) hG_pos.le
  let u : ℤ → ℕ := fun k ↦ k.toNat
  let v : ℤ → ℕ := fun k ↦ min h (k + (L : ℤ)).toNat
  let K_idx : Finset ℤ := Finset.Icc (1 - (L : ℤ)) ((h : ℤ) - 1)
  let B : ℤ → ℝ := fun k ↦
    γ * x (v k) - x (u k) + γ * ∑ j ∈ Finset.Ico (u k) (v k), d j -
      ((v k - u k : ℕ) : ℝ) * d (u k)
  have hL_ge1 : 1 ≤ L := hL1
  have hu_lt_v : ∀ k ∈ K_idx, u k < v k := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    dsimp [u, v]
    exact lt_min (by omega) (by omega)
  have hv_le : ∀ k ∈ K_idx, v k ≤ h := fun k _ ↦ min_le_left h _
  have hvu_le : ∀ k ∈ K_idx, v k - u k ≤ L := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    dsimp [u, v]
    omega
  have hsum_nonpos : ∑ k ∈ K_idx, w k * B k ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nonneg k)
      (hbatch (u k) (v k) (hu_lt_v k hk) (hv_le k hk))
  have haux_nonneg : 0 ≤ ∑ j ∈ Finset.Ico 1 h, (γ * z ^ L - 1) * w (j : ℤ) * x j :=
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hzL_ge) (hw_nonneg _))
        (hx_nonneg j (Finset.mem_Ico.mp hj).2.le)
  have hcomb_nonpos :
      ∑ k ∈ K_idx, w k * B k - ∑ j ∈ Finset.Ico 1 h, (γ * z ^ L - 1) * w (j : ℤ) * x j ≤ 0 :=
    sub_nonpos.mpr (hsum_nonpos.trans haux_nonneg)
  have hB_split : ∑ k ∈ K_idx, w k * B k =
      (∑ k ∈ K_idx, w k * (γ * x (v k))) - (∑ k ∈ K_idx, w k * x (u k)) +
        (∑ k ∈ K_idx, w k * (γ * ∑ j ∈ Finset.Ico (u k) (v k), d j)) -
        ∑ k ∈ K_idx, w k * (((v k - u k : ℕ) : ℝ) * d (u k)) := by
    have hterm : ∀ k ∈ K_idx, w k * B k =
        w k * (γ * x (v k)) - w k * x (u k) +
          w k * (γ * ∑ j ∈ Finset.Ico (u k) (v k), d j) -
          w k * (((v k - u k : ℕ) : ℝ) * d (u k)) := fun k _ ↦ by
      dsimp [B]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  have hxv_eq : ∑ k ∈ K_idx, w k * (γ * x (v k)) =
      γ * x h + ∑ j ∈ Finset.Ico 1 h, γ * z ^ L * w (j : ℤ) * x j :=
    near_delayed_sum_xv (γ := γ) hz_ne hG_ne (L := L) (h := h) rfl hL_ge1 hh x
  have hd_pos_eq : ∑ k ∈ K_idx, w k * (γ * ∑ j ∈ Finset.Ico (u k) (v k), d j) =
      γ * z ^ (h - 1) * d 0 + ∑ j ∈ Finset.Ico 1 h, γ * w (j : ℤ) * G * d j :=
    near_delayed_sum_d_pos (γ := γ) hz_ne hG_ne (L := L) (h := h) rfl hh d
  have hw0 := sum_Icc_nonpos_weight hz_ne hG_ne (L := L) (h := h) rfl hh
  have hxu_eq : ∑ k ∈ K_idx, w k * x (u k) =
      z ^ (h - 1) * x 0 + ∑ j ∈ Finset.Ico 1 h, w (j : ℤ) * x j := by
    rw [← Finset.sum_filter_add_sum_filter_not K_idx (fun k ↦ k ≤ 0)]
    have hp1 : ∑ k ∈ K_idx.filter (fun k ↦ k ≤ 0), w k * x (u k) = z ^ (h - 1) * x 0 := by
      have hterm : ∀ k ∈ K_idx.filter (fun k ↦ k ≤ 0), w k * x (u k) = w k * x 0 := fun k hk ↦ by
        have hk0 : k ≤ 0 := (Finset.mem_filter.mp hk).2
        have huk : u k = 0 := by dsimp [u]; omega
        rw [huk]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      change (∑ k ∈ K_idx.filter (fun k ↦ k ≤ 0), w k) * x 0 = z ^ (h - 1) * x 0
      rw [hw0]
    have hp2 : ∑ k ∈ K_idx.filter (fun k ↦ ¬ k ≤ 0), w k * x (u k) =
        ∑ j ∈ Finset.Ico 1 h, w (j : ℤ) * x j :=
      sum_Icc_pos_eq_Ico L h (fun k n ↦ w k * x n)
    rw [hp1, hp2]
  have hd_neg_le : ∑ k ∈ K_idx, w k * (((v k - u k : ℕ) : ℝ) * d (u k)) ≤
      (L : ℝ) * z ^ (h - 1) * d 0 + ∑ j ∈ Finset.Ico 1 h, (L : ℝ) * w (j : ℤ) * d j := by
    have hle1 : ∑ k ∈ K_idx, w k * (((v k - u k : ℕ) : ℝ) * d (u k)) ≤
        ∑ k ∈ K_idx, w k * ((L : ℝ) * d (u k)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hu_lt : u k < h := lt_of_lt_of_le (hu_lt_v k hk) (hv_le k hk)
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hvu_le k hk) (hd_nonneg _ hu_lt))
        (hw_nonneg k)
    have hp1 : ∑ k ∈ K_idx.filter (fun k ↦ k ≤ 0), w k * ((L : ℝ) * d (u k)) =
        (L : ℝ) * z ^ (h - 1) * d 0 := by
      have hterm : ∀ k ∈ K_idx.filter (fun k ↦ k ≤ 0),
          w k * ((L : ℝ) * d (u k)) = w k * ((L : ℝ) * d 0) := fun k hk ↦ by
        have hk0 : k ≤ 0 := (Finset.mem_filter.mp hk).2
        have huk : u k = 0 := by dsimp [u]; omega
        rw [huk]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      change (∑ k ∈ K_idx.filter (fun k ↦ k ≤ 0), w k) * ((L : ℝ) * d 0) =
        (L : ℝ) * z ^ (h - 1) * d 0
      rw [hw0]
      ring
    have hp2 : ∑ k ∈ K_idx.filter (fun k ↦ ¬ k ≤ 0), w k * ((L : ℝ) * d (u k)) =
        ∑ j ∈ Finset.Ico 1 h, (L : ℝ) * w (j : ℤ) * d j := by
      simpa only [mul_assoc, mul_left_comm] using
        sum_Icc_pos_eq_Ico L h (fun k n ↦ w k * ((L : ℝ) * d n))
    have hle2 : ∑ k ∈ K_idx, w k * ((L : ℝ) * d (u k)) =
        (L : ℝ) * z ^ (h - 1) * d 0 + ∑ j ∈ Finset.Ico 1 h, (L : ℝ) * w (j : ℤ) * d j := by
      rw [← Finset.sum_filter_add_sum_filter_not K_idx (fun k ↦ k ≤ 0), hp1, hp2]
    exact hle1.trans_eq hle2
  have hx_cancel :
      (∑ j ∈ Finset.Ico 1 h, γ * z ^ L * w (j : ℤ) * x j) -
        (∑ j ∈ Finset.Ico 1 h, w (j : ℤ) * x j) -
        ∑ j ∈ Finset.Ico 1 h, (γ * z ^ L - 1) * w (j : ℤ) * x j = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by ring
  have hd_tail_nonneg :
      0 ≤ (∑ j ∈ Finset.Ico 1 h, γ * w (j : ℤ) * G * d j) -
        ∑ j ∈ Finset.Ico 1 h, (L : ℝ) * w (j : ℤ) * d j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hcoeff : 0 ≤ γ * G - (L : ℝ) := sub_nonneg.mpr hG_lb
    have hd_j : 0 ≤ d j := hd_nonneg j (Finset.mem_Ico.mp hj).2
    have hrew : γ * w (j : ℤ) * G * d j - (L : ℝ) * w (j : ℤ) * d j =
        (γ * G - (L : ℝ)) * w (j : ℤ) * d j := by ring
    rw [hrew]
    exact mul_nonneg (mul_nonneg hcoeff (hw_nonneg _)) hd_j
  have hxh_le : γ * x h ≤ (1 - γ + (L : ℝ)) * z ^ (h - 1) * d 0 := by
    have hpow_nonneg : 0 ≤ z ^ (h - 1) := pow_nonneg hz_pos.le (h - 1)
    have hx0_mul : z ^ (h - 1) * x 0 ≤ z ^ (h - 1) * d 0 :=
      mul_le_mul_of_nonneg_left hx0 hpow_nonneg
    linarith
  exact hxh_le.trans (mul_le_mul_of_nonneg_right hfinal (hd_nonneg 0 hh))

/-- **Refined delayed marginal inequality**: for `1 / 2 ≤ γ < 1` and `i.val + 1 ≤ t ≤ r`, the
marginal gain of `o i` at `S t` satisfies
`γ * marginalReturn f (o i) (S t) ≤ 15 * (3 + (1 - γ) * (t - i.val)) * greedyGain f S (i.val + 1)`.
-/
theorem near_delayed_marginal_le {U : Type*} [DecidableEq U] {M : Matroid U}
    {f : Finset U → ℝ} {γ : ℝ} {r : ℕ} {S : ℕ → Finset U}
    (hγ_lo : 1 / 2 ≤ γ) (hγ_hi : γ < 1) (hf_mono : Monotone f)
    (hws : IsWeaklySubmodular f γ) (hS : IsForwardGreedySeq M f r S)
    {o : Fin r → U} (ho_inj : Function.Injective o)
    (ho_base : ∀ t ≤ r, M.IsBase
      ((S t ∪ (Finset.univ.filter fun j : Fin r ↦ t ≤ j.val).image o : Finset U) : Set U))
    (i : Fin r) {t : ℕ} (hit : i.val + 1 ≤ t) (htr : t ≤ r) :
    γ * marginalReturn f (o i) (S t) ≤
      15 * (3 + (1 - γ) * ((t - i.val : ℕ) : ℝ)) * greedyGain f S (i.val + 1) := by
  let h : ℕ := t - i.val
  have hh1 : 1 ≤ h := by omega
  have hih : i.val + h = t := by omega
  let x : ℕ → ℝ := fun ℓ ↦ marginalReturn f (o i) (S (i.val + ℓ))
  let d : ℕ → ℝ := fun j ↦ greedyGain f S (i.val + j + 1)
  have hx_nonneg : ∀ ℓ ≤ h, 0 ≤ x ℓ := fun ℓ _ ↦ hf_mono.marginalReturn_nonneg _ _
  have hx0 : x 0 ≤ d 0 := by
    obtain ⟨hnot, hind⟩ := ordering_mem_indep_prefix hS ho_inj ho_base le_rfl
    simpa [x, d] using marginalReturn_le_greedyGain_succ hS i.isLt hnot hind
  have hd_nonneg : ∀ j < h, 0 ≤ d j := fun j hj ↦
    greedyGain_nonneg hS hf_mono (by omega : i.val + j + 1 ≤ r)
  have hbatch : ∀ u v : ℕ, u < v → v ≤ h →
      γ * x v - x u + γ * ∑ j ∈ Finset.Ico u v, d j - ((v - u : ℕ) : ℝ) * d u ≤ 0 :=
    fun u v huv hvh ↦ near_delayed_batch hf_mono hws hS i (hih.le.trans htr) huv hvh
  have hcomb := near_delayed_combine hγ_lo hγ_hi hh1 hx_nonneg hx0 hd_nonneg hbatch
  simpa [x, d, h, hih] using hcomb

private lemma near_prefix_opt_bound_aux {U : Type*} [DecidableEq U] {M : Matroid U}
    {f : Finset U → ℝ} {γ : ℝ} {r : ℕ} {S : ℕ → Finset U}
    (hγ_lo : 1 / 2 ≤ γ) (hγ_hi : γ < 1) (hf0 : f ∅ = 0) (hf_mono : Monotone f)
    (hws : IsWeaklySubmodular f γ) (hS : IsForwardGreedySeq M f r S)
    {O : Finset U} {o : Fin r → U} (ho_inj : Function.Injective o)
    (ho_img : Finset.univ.image o = O)
    (ho_base : ∀ t ≤ r, M.IsBase
      ((S t ∪ (Finset.univ.filter fun j : Fin r ↦ t ≤ j.val).image o : Finset U) : Set U))
    {t : ℕ} (htr : t ≤ r) :
    γ ^ 2 * f O ≤ polyD γ * greedyVal f S t + 15 * (1 - γ) * prefixSum f S t +
      γ * ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ t ≤ i.val),
        marginalReturn f (o i) (S t) := by
  have hγ0 : 0 ≤ γ := by linarith
  let filtLt : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ i.val < t
  let filtGe : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ t ≤ i.val
  have hpart : ∑ i : Fin r, marginalReturn f (o i) (S t) =
      (∑ i ∈ filtLt, marginalReturn f (o i) (S t)) +
        (∑ i ∈ filtGe, marginalReturn f (o i) (S t)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
      (fun i ↦ i.val < t),
      show (Finset.univ.filter fun i : Fin r ↦ ¬ i.val < t) = filtGe from by ext i; simp [filtGe]]
  have hblocked_le : ∑ i ∈ filtLt, γ * marginalReturn f (o i) (S t) ≤
      (45 + 15 * (1 - γ)) * greedyVal f S t + 15 * (1 - γ) * prefixSum f S t := by
    have hterm : ∑ i ∈ filtLt, γ * marginalReturn f (o i) (S t) ≤
        ∑ i ∈ filtLt,
          15 * (3 + (1 - γ) * ((t - i.val : ℕ) : ℝ)) * greedyGain f S (i.val + 1) :=
      Finset.sum_le_sum fun i hi ↦
        near_delayed_marginal_le hγ_lo hγ_hi hf_mono hws hS ho_inj ho_base i
          (Finset.mem_filter.mp hi).2 htr
    have hbij :
        ∑ i ∈ filtLt, 15 * (3 + (1 - γ) * ((t - i.val : ℕ) : ℝ)) * greedyGain f S (i.val + 1) =
          ∑ j ∈ Finset.range t,
            15 * (3 + (1 - γ) * ((t - j : ℕ) : ℝ)) * greedyGain f S (j + 1) :=
      Finset.sum_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ hab ↦ Fin.ext hab)
        (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) htr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hsub1 : ∀ j ∈ Finset.range t,
        15 * (3 + (1 - γ) * ((t - j : ℕ) : ℝ)) * greedyGain f S (j + 1) =
          (45 + 15 * (1 - γ) * ((t : ℝ) + 1)) * greedyGain f S (j + 1) -
            15 * (1 - γ) * (((j + 1 : ℕ) : ℝ) * greedyGain f S (j + 1)) := fun j hj ↦ by
      rw [Nat.cast_sub (Nat.le_of_lt (Finset.mem_range.mp hj))]
      push_cast
      ring
    refine hterm.trans_eq (hbij.trans ?_)
    rw [Finset.sum_congr rfl hsub1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_range_greedyGain_eq hS hf0 t, sum_range_mul_greedyGain_eq f S t,
      weightedGain_eq_mul_sub_prefixSum f S t]
    ring
  have hopt_mul : γ ^ 2 * (f O - greedyVal f S t) ≤
      γ * ∑ i : Fin r, marginalReturn f (o i) (S t) := by
    simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_left
      (opt_sub_greedy_le_sum_ordering hf_mono hws hγ0 S ho_inj ho_img t) hγ0
  rw [hpart, mul_add, Finset.mul_sum] at hopt_mul
  have hcomb := hopt_mul.trans (add_le_add hblocked_le le_rfl)
  rw [mul_sub] at hcomb
  have hpoly : polyD γ * greedyVal f S t =
      γ ^ 2 * greedyVal f S t + (45 + 15 * (1 - γ)) * greedyVal f S t := by
    rw [polyD_def]
    ring
  change γ ^ 2 * f O - γ ^ 2 * greedyVal f S t ≤
      (45 + 15 * (1 - γ)) * greedyVal f S t + 15 * (1 - γ) * prefixSum f S t +
        γ * ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ t ≤ i.val),
          marginalReturn f (o i) (S t) at hcomb
  linarith

/-- **Refined main prefix recurrence inequality**: for `1 / 2 ≤ γ < 1` and `t < r`,
`γ ^ 2 * f O ≤ polyD γ * greedyVal f S t + 15 * (1 - γ) * prefixSum f S t +`
`γ * (r - t) * greedyGain f S (t + 1)`. -/
theorem near_prefix_opt_le {U : Type*} [DecidableEq U] {M : Matroid U}
    {f : Finset U → ℝ} {γ : ℝ} {r : ℕ} {S : ℕ → Finset U}
    (hγ_lo : 1 / 2 ≤ γ) (hγ_hi : γ < 1) (hf0 : f ∅ = 0) (hf_mono : Monotone f)
    (hws : IsWeaklySubmodular f γ) (hr : M.rank = r) (hS : IsForwardGreedySeq M f r S)
    {O : Finset U} (hO : M.IsBase (O : Set U)) {t : ℕ} (htr : t < r) :
    γ ^ 2 * f O ≤ polyD γ * greedyVal f S t + 15 * (1 - γ) * prefixSum f S t +
      γ * ((r - t : ℕ) : ℝ) * greedyGain f S (t + 1) := by
  have hγ0 : 0 ≤ γ := by linarith
  rcases Nat.eq_zero_or_pos t with rfl | _
  · have hws_empty := hws.apply (Finset.empty_subset O)
    rw [Finset.sdiff_empty, hf0, sub_zero] at hws_empty
    have hsum_le : ∑ e ∈ O, marginalReturn f e ∅ ≤ (r : ℝ) * greedyGain f S 1 := calc
      ∑ e ∈ O, marginalReturn f e ∅
          ≤ ∑ _e ∈ O, greedyGain f S 1 := Finset.sum_le_sum fun e heO ↦ by
            have he_ind : M.Indep (insert e (S 0) : Set U) := by
              rw [hS.init]
              simpa using hO.indep.subset (Set.singleton_subset_iff.mpr heO)
            have hmax := marginalReturn_le_greedyGain_succ hS htr (by simp [hS.init]) he_ind
            simpa [hS.init] using hmax
      _ = (r : ℝ) * greedyGain f S 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, base_card_eq_rank hr hO]
    have hmul := mul_le_mul_of_nonneg_left (hws_empty.trans hsum_le) hγ0
    rw [greedyVal_apply, hS.init, hf0, prefixSum_zero, Nat.sub_zero]
    linarith
  · obtain ⟨o, ho_inj, ho_img, ho_base⟩ := exists_optimal_base_ordering hr hS hO
    have hbase := near_prefix_opt_bound_aux hγ_lo hγ_hi hf0 hf_mono hws hS ho_inj ho_img ho_base
      (Nat.le_of_lt htr)
    have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ t ≤ i.val),
        marginalReturn f (o i) (S t) ≤ ((r - t : ℕ) : ℝ) * greedyGain f S (t + 1) := calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ t ≤ i.val), marginalReturn f (o i) (S t)
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin r ↦ t ≤ i.val), greedyGain f S (t + 1) :=
            Finset.sum_le_sum fun i hi ↦ by
              obtain ⟨hnot, hind⟩ :=
                ordering_mem_indep_prefix hS ho_inj ho_base (Finset.mem_filter.mp hi).2
              exact marginalReturn_le_greedyGain_succ hS htr hnot hind
      _ = ((r - t : ℕ) : ℝ) * greedyGain f S (t + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_filter_ge_fin r t]
    have hmul := mul_le_mul_of_nonneg_left hsum_le hγ0
    linarith

/-- **Refined terminal prefix inequality**: for `1 / 2 ≤ γ < 1`, at step `r`,
`γ ^ 2 * f O ≤ polyD γ * greedyVal f S r + 15 * (1 - γ) * prefixSum f S r`. -/
theorem near_prefix_opt_terminal_le {U : Type*} [DecidableEq U] {M : Matroid U}
    {f : Finset U → ℝ} {γ : ℝ} {r : ℕ} {S : ℕ → Finset U}
    (hγ_lo : 1 / 2 ≤ γ) (hγ_hi : γ < 1) (hf0 : f ∅ = 0) (hf_mono : Monotone f)
    (hws : IsWeaklySubmodular f γ) (hr : M.rank = r) (hS : IsForwardGreedySeq M f r S)
    {O : Finset U} (hO : M.IsBase (O : Set U)) :
    γ ^ 2 * f O ≤ polyD γ * greedyVal f S r + 15 * (1 - γ) * prefixSum f S r := by
  obtain ⟨o, ho_inj, ho_img, ho_base⟩ := exists_optimal_base_ordering hr hS hO
  have hbase :=
    near_prefix_opt_bound_aux hγ_lo hγ_hi hf0 hf_mono hws hS ho_inj ho_img ho_base le_rfl
  simpa [filter_ge_fin_eq_empty r] using hbase

end NearDelayedAndPrefix

/-! ### 3. Near-One and Uniform Worst-Case Lower Bounds -/

section NearAndUniformLowerBound

/-- **Instance-level near-one lower bound**: for any finite matroid `M` of rank `r ≥ 1`,
normalized monotone `γ`-weakly submodular function `f` (`1 / 2 ≤ γ < 1`) with
`0 < matroidOpt M f`, and forward greedy sequence `S`,
`max (γ / r) (γ ^ 2 / (polyD γ + Real.sqrt (15 * γ * (1 - γ) * (r - 1)))) ≤`
`f (S r) / matroidOpt M f`. -/
theorem near_lower_of_seq {U : Type*} [Finite U] [DecidableEq U] {M : Matroid U}
    {f : Finset U → ℝ} {γ : ℝ} {r : ℕ} {S : ℕ → Finset U}
    (hγ_lo : 1 / 2 ≤ γ) (hγ_hi : γ < 1) (hr1 : 1 ≤ r) (hr : M.rank = r) (hf0 : f ∅ = 0)
    (hf_mono : Monotone f) (hf_ws : IsWeaklySubmodular f γ) (hopt : 0 < matroidOpt M f)
    (hS : IsForwardGreedySeq M f r S) :
    max (γ / (r : ℝ))
        (γ ^ 2 / (polyD γ + Real.sqrt (15 * γ * (1 - γ) * ((r : ℝ) - 1)))) ≤
      f (S r) / matroidOpt M f := by
  have hγ0 : 0 ≤ γ := by linarith
  have h1 : γ / (r : ℝ) ≤ f (S r) / matroidOpt M f :=
    (le_max_left _ _).trans (universal_lower_of_seq hγ0 hr1 hr hf0 hf_mono hf_ws hopt hS)
  obtain ⟨O, hO, hfO⟩ := exists_isBase_eq_matroidOpt M hf_mono
  let H : ℝ := 15 * (1 - γ)
  have hH_pos : 0 < H := by dsimp [H]; linarith
  have hH_ne : H ≠ 0 := hH_pos.ne'
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  let F_tilde : ℕ → ℝ := fun t ↦ H * greedyVal f S t
  have hF0 : F_tilde 0 = 0 := by simp [F_tilde, greedyVal_apply, hS.init, hf0]
  have hF_mono : ∀ t < r, F_tilde t ≤ F_tilde (t + 1) := fun t htr ↦ by
    have hd := greedyGain_nonneg hS hf_mono (Nat.succ_le_of_lt htr)
    rw [greedyGain_succ] at hd
    dsimp only [F_tilde]
    rw [greedyVal_apply, greedyVal_apply]
    nlinarith
  have hstep : ∀ t < r,
      γ ^ 2 * f O ≤ (γ * (r : ℝ) / H) * (F_tilde (t + 1) - F_tilde t) +
        (polyD γ / H) * F_tilde t + ∑ j ∈ Finset.range t, F_tilde j := fun t htr ↦ by
    have hpre := near_prefix_opt_le hγ_lo hγ_hi hf0 hf_mono hf_ws hr hS hO htr
    have hmul_le := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le r t : ((r - t : ℕ) : ℝ) ≤ r) hγ0)
      (greedyGain_nonneg hS hf_mono (Nat.succ_le_of_lt htr))
    have hpre' : γ ^ 2 * f O ≤
        polyD γ * greedyVal f S t + H * prefixSum f S t +
          γ * (r : ℝ) * greedyGain f S (t + 1) := by linarith
    have h1eq : (γ * (r : ℝ) / H) * (F_tilde (t + 1) - F_tilde t) =
        γ * (r : ℝ) * greedyGain f S (t + 1) := by
      dsimp only [F_tilde]
      rw [greedyVal_apply, greedyVal_apply, greedyGain_succ]
      field_simp [hH_ne]
    have h2eq : (polyD γ / H) * F_tilde t = polyD γ * greedyVal f S t := by
      dsimp only [F_tilde]
      field_simp [hH_ne]
    have h3eq : ∑ j ∈ Finset.range t, F_tilde j = H * prefixSum f S t := by
      rw [prefixSum_def, Finset.mul_sum]
    linarith
  have hterm :
      γ ^ 2 * f O ≤ (polyD γ / H) * F_tilde r + ∑ j ∈ Finset.range r, F_tilde j := by
    have hpre := near_prefix_opt_terminal_le hγ_lo hγ_hi hf0 hf_mono hf_ws hr hS hO
    have h1eq : (polyD γ / H) * F_tilde r = polyD γ * greedyVal f S r := by
      dsimp only [F_tilde]
      field_simp [hH_ne]
    have h2eq : ∑ j ∈ Finset.range r, F_tilde j = H * prefixSum f S r := by
      rw [prefixSum_def, Finset.mul_sum]
    linarith
  have hagg := recurrence_aggregation (div_nonneg (mul_nonneg hγ0 hr_pos.le) hH_pos.le)
    (div_nonneg (polyD_pos γ).le hH_pos.le) hF0 hF_mono hstep hterm
  have hsqrt_eq : Real.sqrt ((γ * (r : ℝ) / H) * (1 - 1 / (r : ℝ))) * H =
      Real.sqrt (15 * γ * (1 - γ) * ((r : ℝ) - 1)) := by
    have hrad : 0 ≤ (γ * (r : ℝ) / H) * (1 - 1 / (r : ℝ)) := by
      have h1r : 0 ≤ 1 - 1 / (r : ℝ) := by rw [sub_nonneg, div_le_one hr_pos]; exact_mod_cast hr1
      exact mul_nonneg (div_nonneg (mul_nonneg hγ0 hr_pos.le) hH_pos.le) h1r
    conv_lhs =>
      arg 2
      rw [← Real.sqrt_sq hH_pos.le]
    rw [← Real.sqrt_mul hrad]
    congr 1
    dsimp [H]
    field_simp [hH_ne, hr_ne]
  have hopt_le : γ ^ 2 * matroidOpt M f ≤
      (polyD γ + Real.sqrt (15 * γ * (1 - γ) * ((r : ℝ) - 1))) * f (S r) := by
    have hexpand :
        ((polyD γ / H + Real.sqrt ((γ * (r : ℝ) / H) * (1 - 1 / (r : ℝ)))) * (H * f (S r))) =
          ((polyD γ / H) * H +
            Real.sqrt ((γ * (r : ℝ) / H) * (1 - 1 / (r : ℝ))) * H) * f (S r) := by ring
    dsimp only [F_tilde] at hagg
    rw [greedyVal_apply, hexpand, div_mul_cancel₀ _ hH_ne, hsqrt_eq, hfO] at hagg
    exact hagg
  have hden_pos : 0 < polyD γ + Real.sqrt (15 * γ * (1 - γ) * ((r : ℝ) - 1)) :=
    add_pos_of_pos_of_nonneg (polyD_pos γ) (Real.sqrt_nonneg _)
  have h2 : γ ^ 2 / (polyD γ + Real.sqrt (15 * γ * (1 - γ) * ((r : ℝ) - 1))) ≤
      f (S r) / matroidOpt M f := by
    rw [div_le_div_iff₀ hden_pos hopt]
    exact hopt_le.trans_eq (mul_comm _ _)
  exact max_le h1 h2

/-- **Near-one worst-case lower bound**: for every `1 / 2 ≤ γ < 1` and `r ≥ 2`,
`max (γ / r) (γ ^ 2 / (polyD γ + Real.sqrt (15 * γ * (1 - γ) * (r - 1)))) ≤ greedyApproxRatio γ r`.
-/
theorem greedyApproxRatio_ge_near {γ : ℝ} {r : ℕ} (hγ_lo : 1 / 2 ≤ γ) (hγ_hi : γ < 1)
    (hr : 2 ≤ r) :
    max (γ / (r : ℝ))
        (γ ^ 2 / (polyD γ + Real.sqrt (15 * γ * (1 - γ) * ((r : ℝ) - 1)))) ≤
      greedyApproxRatio γ r := by
  refine le_greedyApproxRatio_of_forall hγ_hi.le (by omega : 1 ≤ r) fun q hq ↦ ?_
  rcases mem_greedyRatioSet_iff.mp hq with
    ⟨U, _, _, M, f, S, _, hrM, hf0, hf_mono, hf_ws, hopt, hS, rfl⟩
  exact near_lower_of_seq hγ_lo hγ_hi (by omega : 1 ≤ r) hrM hf0 hf_mono hf_ws hopt hS

private lemma uniform_fourth_near_small_u {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ) (hγ_gt : 195 / 196 < γ)
    (hγ_lt : γ < 1) (hr : 2 ≤ r)
    (hu_lt : Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) < 9 / 5) :
    γ ^ 2 / (14 * (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)))) ≤
      greedyApproxRatio γ r := by
  let u : ℝ := Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))
  let x : ℝ := γ ^ (r + 1)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hx_pos : 0 < x := pow_pos hγ0 (r + 1)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have h1γ_lt : 1 - γ < 1 / 196 := by linarith
  have hr1_nonneg : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hu_sq : u ^ 2 = γ * (1 - γ) * ((r : ℝ) - 1) :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hγ0.le h1γ_pos.le) hr1_nonneg)
  have hlog_bound : -Real.log x ≤ u ^ 2 / γ ^ 2 + 2 * (1 - γ) / γ := by
    have hlogγ : 1 - γ⁻¹ ≤ Real.log γ := Real.one_sub_inv_le_log_of_pos hγ0
    have hneg_logγ : -Real.log γ ≤ (1 - γ) / γ := by
      have : -(1 - γ⁻¹) = (1 - γ) / γ := by
        field_simp [hγ0.ne']
        ring
      linarith
    have hneg_logx : -Real.log x = ((r + 1 : ℕ) : ℝ) * (-Real.log γ) := by
      dsimp [x]
      rw [Real.log_pow]
      ring
    have hmul := mul_le_mul_of_nonneg_left hneg_logγ (Nat.cast_nonneg (r + 1))
    rw [← hneg_logx] at hmul
    have heq : ((r + 1 : ℕ) : ℝ) * ((1 - γ) / γ) = u ^ 2 / γ ^ 2 + 2 * (1 - γ) / γ := by
      rw [hu_sq]
      push_cast
      field_simp [hγ0.ne']
      ring
    exact hmul.trans_eq heq
  have hinv_γ : 1 / γ < 196 / 195 := by
    rw [div_lt_div_iff₀ hγ0 (by norm_num)]
    linarith
  have hinv_γ_sq : 1 / γ ^ 2 < (196 / 195) ^ 2 := by
    have h0 : (0 : ℝ) ≤ 1 / γ := (div_pos one_pos hγ0).le
    calc 1 / γ ^ 2 = (1 / γ) ^ 2 := by ring
      _ < (196 / 195) ^ 2 := pow_lt_pow_left₀ hinv_γ h0 (by norm_num)
  have h2_term : 2 * (1 - γ) / γ < 2 / 195 := by
    have h1 : 2 * (1 - γ) / γ = 2 * (1 - γ) * (1 / γ) := by ring
    have h2 : 2 * (1 - γ) * (1 / γ) < 2 * (1 / 196) * (196 / 195) :=
      mul_lt_mul' (by linarith) hinv_γ (div_pos one_pos hγ0).le (by norm_num)
    linarith
  let b₀ : ℝ := 2 - 1 / 196 + 1 / 196 ^ 2
  let c₀ : ℝ := 197 / 196
  have hb₀_le : b₀ ≤ polyB γ := by
    have hdiff : polyB γ - b₀ = (γ - 195 / 196) * (γ + 195 / 196 - 1) := by
      rw [polyB_def]
      dsimp [b₀]
      ring
    have hprod : 0 ≤ (γ - 195 / 196) * (γ + 195 / 196 - 1) :=
      mul_nonneg (by linarith) (by linarith)
    rw [← hdiff] at hprod
    linarith
  have hc₀_ge : 2 - γ ≤ c₀ := by dsimp [c₀]; linarith
  have hγsq_le : γ ^ 2 ≤ 1 := by nlinarith
  have hden_ep : 0 < 2 - γ + x := by linarith
  have hden_14 : 0 < 14 * (polyB γ + u) := by
    have := polyB_pos γ
    linarith
  have hgoal_of_x : c₀ + x ≤ 14 * x * (b₀ + u) →
      γ ^ 2 / (14 * (polyB γ + u)) ≤ greedyApproxRatio γ r := fun hcx ↦ by
    have h1 : γ ^ 2 * (2 - γ + x) ≤ 14 * x * (polyB γ + u) := by
      have hleft : γ ^ 2 * (2 - γ + x) ≤ c₀ + x := by
        calc γ ^ 2 * (2 - γ + x) ≤ 1 * (2 - γ + x) :=
              mul_le_mul_of_nonneg_right hγsq_le hden_ep.le
          _ = 2 - γ + x := one_mul _
          _ ≤ c₀ + x := by linarith [hc₀_ge]
      have hright : 14 * x * (b₀ + u) ≤ 14 * x * (polyB γ + u) :=
        mul_le_mul_of_nonneg_left (by linarith [hb₀_le]) (by positivity)
      exact hleft.trans (hcx.trans hright)
    have h2 : γ ^ 2 / (14 * (polyB γ + u)) ≤ x / (2 - γ + x) := by
      rw [div_le_div_iff₀ hden_14 hden_ep]
      linarith [h1]
    exact h2.trans (greedyApproxRatio_ge_endpoint hγ0 hγ_lt.le (by omega : 1 ≤ r))
  by_cases hu_ge : 1 / 64 ≤ u
  · have hu_sq_lt : u ^ 2 < 81 / 25 := by
      have hsq := pow_lt_pow_left₀ hu_lt hu_nonneg (by norm_num : 2 ≠ 0)
      linarith
    have hneg_lt : -Real.log x < (81 / 25) * (196 / 195) ^ 2 + 2 / 195 := by
      have h1 : u ^ 2 / γ ^ 2 = u ^ 2 * (1 / γ ^ 2) := by ring
      have h2 : u ^ 2 * (1 / γ ^ 2) < (81 / 25) * (196 / 195) ^ 2 :=
        mul_lt_mul' hu_sq_lt.le hinv_γ_sq (by positivity) (by norm_num)
      linarith
    have hlog27 : (81 / 25 : ℝ) * (196 / 195) ^ 2 + 2 / 195 < Real.log 27 := by
      have h27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
        rw [show (27 : ℝ) = (3 : ℝ) ^ 3 by norm_num, Real.log_pow]
        norm_num
      rw [h27]
      linarith [Real.log_three_gt_d9]
    have hx_gt : 1 / 27 < x := by
      have hlog_lt : Real.log (1 / 27 : ℝ) < Real.log x := by
        rw [one_div, Real.log_inv]
        linarith
      exact (Real.log_lt_log_iff (by norm_num) hx_pos).mp hlog_lt
    have hcx : c₀ + x ≤ 14 * x * (b₀ + u) := by
      have hbase : c₀ + 1 / 27 ≤ 14 * (1 / 27) * (b₀ + 1 / 64) := by
        dsimp [b₀, c₀]
        norm_num
      have hcoeff : 0 ≤ 14 * (b₀ + u) - 1 := by dsimp [b₀]; linarith
      have hx_diff : 0 ≤ (14 * (b₀ + u) - 1) * (x - 1 / 27) :=
        mul_nonneg hcoeff (by linarith)
      have hu_diff : 0 ≤ 14 * (1 / 27) * (u - 1 / 64) :=
        mul_nonneg (by norm_num) (by linarith)
      have hdiff_eq : 14 * x * (b₀ + u) - (c₀ + x) =
          (14 * (b₀ + u) - 1) * (x - 1 / 27) + 14 * (1 / 27) * (u - 1 / 64) +
            (14 * (1 / 27) * (b₀ + 1 / 64) - (c₀ + 1 / 27)) := by ring
      exact sub_nonneg.mp
        (hdiff_eq ▸ add_nonneg (add_nonneg hx_diff hu_diff) (sub_nonneg.mpr hbase))
    exact hgoal_of_x hcx
  · push Not at hu_ge
    have hu_sq_lt : u ^ 2 < 1 / 4096 := by
      have hsq := pow_lt_pow_left₀ hu_ge hu_nonneg (by norm_num : 2 ≠ 0)
      linarith
    have hneg_lt : -Real.log x < (1 / 4096) * (196 / 195) ^ 2 + 2 / 195 := by
      have h1 : u ^ 2 / γ ^ 2 = u ^ 2 * (1 / γ ^ 2) := by ring
      have h2 : u ^ 2 * (1 / γ ^ 2) < (1 / 4096) * (196 / 195) ^ 2 :=
        mul_lt_mul' hu_sq_lt.le hinv_γ_sq (by positivity) (by norm_num)
      linarith
    have hlog2 : (1 / 4096 : ℝ) * (196 / 195) ^ 2 + 2 / 195 < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hx_gt : 1 / 2 < x := by
      have hlog_lt : Real.log (1 / 2 : ℝ) < Real.log x := by
        rw [one_div, Real.log_inv]
        linarith
      exact (Real.log_lt_log_iff (by norm_num) hx_pos).mp hlog_lt
    have hcx : c₀ + x ≤ 14 * x * (b₀ + u) := by
      have hbase : c₀ + 1 / 2 ≤ 14 * (1 / 2) * b₀ := by
        dsimp [b₀, c₀]
        norm_num
      have hcoeff : 0 ≤ 14 * (b₀ + u) - 1 := by dsimp [b₀]; linarith
      have hx_diff : 0 ≤ (14 * (b₀ + u) - 1) * (x - 1 / 2) :=
        mul_nonneg hcoeff (by linarith)
      have hu_diff : 0 ≤ 14 * (1 / 2) * u := mul_nonneg (by norm_num) hu_nonneg
      have hdiff_eq : 14 * x * (b₀ + u) - (c₀ + x) =
          (14 * (b₀ + u) - 1) * (x - 1 / 2) + 14 * (1 / 2) * u +
            (14 * (1 / 2) * b₀ - (c₀ + 1 / 2)) := by ring
      exact sub_nonneg.mp
        (hdiff_eq ▸ add_nonneg (add_nonneg hx_diff hu_diff) (sub_nonneg.mpr hbase))
    exact hgoal_of_x hcx

/-- **Fourth uniform lower-bound term**: for every `0 < γ ≤ 1` and `r ≥ 2`,
`γ ^ 2 / (14 * (polyB γ + Real.sqrt (γ * (1 - γ) * (r - 1)))) ≤ greedyApproxRatio γ r`. -/
theorem greedyApproxRatio_ge_uniform_fourth {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hr : 2 ≤ r) :
    γ ^ 2 / (14 * (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)))) ≤
      greedyApproxRatio γ r := by
  rcases eq_or_lt_of_le hγ1 with rfl | hγ_lt
  · have hep := greedyApproxRatio_ge_endpoint hγ0 hγ1 (by omega : 1 ≤ r)
    have hnum : (1 : ℝ) ^ 2 / (14 * (polyB 1 + Real.sqrt (1 * (1 - 1) * ((r : ℝ) - 1)))) ≤
        (1 : ℝ) ^ (r + 1) / (2 - 1 + (1 : ℝ) ^ (r + 1)) := by
      rw [polyB_def]
      norm_num
    exact hnum.trans hep
  · have hr1_nonneg : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
    by_cases hγ_half : γ ≤ 1 / 2
    · have hrad : γ * ((r : ℝ) - 1) ≤ 2 * (γ * (1 - γ) * ((r : ℝ) - 1)) := by
        have h1 : 1 ≤ 2 * (1 - γ) := by linarith
        nlinarith [mul_nonneg hγ0.le hr1_nonneg]
      have hsqrt : Real.sqrt (γ * ((r : ℝ) - 1)) ≤
          Real.sqrt 2 * Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt hrad
      have hsqrt2_ge1 : 1 ≤ Real.sqrt 2 := by
        simp [Real.le_sqrt]
      have hsqrt2_le14 : Real.sqrt 2 ≤ 14 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have hden_le : polyB γ + Real.sqrt (γ * ((r : ℝ) - 1)) ≤
          14 * (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))) := by
        have hB_pos := polyB_pos γ
        have h1 : polyB γ + Real.sqrt (γ * ((r : ℝ) - 1)) ≤
            Real.sqrt 2 * (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))) := by nlinarith
        have h2 : Real.sqrt 2 * (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))) ≤
            14 * (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_right hsqrt2_le14
            (add_nonneg hB_pos.le (Real.sqrt_nonneg _))
        exact h1.trans h2
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg γ)
        (add_pos_of_pos_of_nonneg (polyB_pos γ) (Real.sqrt_nonneg _)) hden_le
      exact hdiv.trans ((le_max_right _ _).trans (greedyApproxRatio_ge_universal hγ0 hγ_lt.le hr))
    · push Not at hγ_half
      by_cases hsqrt_ge : 1 / 14 ≤ Real.sqrt (1 - γ)
      · have hsqrt_le1 : Real.sqrt (1 - γ) ≤ 1 := by
          rw [Real.sqrt_le_one]
          linarith
        have hprod : Real.sqrt (1 - γ) * Real.sqrt (γ * ((r : ℝ) - 1)) =
            Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) := by
          rw [← Real.sqrt_mul h1γ_pos.le]
          congr 1
          ring
        have hden_le : polyB γ + Real.sqrt (γ * ((r : ℝ) - 1)) ≤
            14 * (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))) := by
          have hB_pos := polyB_pos γ
          have h1 : (1 / 14 : ℝ) * (polyB γ + Real.sqrt (γ * ((r : ℝ) - 1))) ≤
              Real.sqrt (1 - γ) * (polyB γ + Real.sqrt (γ * ((r : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right hsqrt_ge
              (add_nonneg hB_pos.le (Real.sqrt_nonneg _))
          have h2 : Real.sqrt (1 - γ) * (polyB γ + Real.sqrt (γ * ((r : ℝ) - 1))) ≤
              polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1)) := by
            have h3 : Real.sqrt (1 - γ) * polyB γ ≤ polyB γ := by nlinarith
            linarith [h3, hprod]
          linarith
        have hdiv := div_le_div_of_nonneg_left (sq_nonneg γ)
          (add_pos_of_pos_of_nonneg (polyB_pos γ) (Real.sqrt_nonneg _)) hden_le
        exact hdiv.trans
          ((le_max_right _ _).trans (greedyApproxRatio_ge_universal hγ0 hγ_lt.le hr))
      · push Not at hsqrt_ge
        have h1γ_lt : 1 - γ < 1 / 196 := by
          have hsq := pow_lt_pow_left₀ hsqrt_ge (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rw [Real.sq_sqrt h1γ_pos.le] at hsq
          linarith
        have hγ_gt : 195 / 196 < γ := by linarith
        by_cases hu_ge : 9 / 5 ≤ Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))
        · let u : ℝ := Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))
          have hsqrt15 : Real.sqrt 15 < 31 / 8 := by
            rw [Real.sqrt_lt' (by norm_num)]
            norm_num
          have hmul15 : Real.sqrt (15 * γ * (1 - γ) * ((r : ℝ) - 1)) = Real.sqrt 15 * u := by
            dsimp [u]
            rw [← Real.sqrt_mul (by norm_num)]
            congr 1
            ring
          have hden_le : polyD γ + Real.sqrt (15 * γ * (1 - γ) * ((r : ℝ) - 1)) ≤
              14 * (polyB γ + u) := by
            have hpoly := polyD_sub_fourteen_mul_polyB γ
            have hleft : 18 + 27 * (1 - γ) - 13 * (1 - γ) ^ 2 < 18 + 27 / 196 := by
              nlinarith [sq_nonneg (1 - γ)]
            have hright : 18 + 27 / 196 < (14 - Real.sqrt 15) * u := by
              have h1 : (14 - 31 / 8 : ℝ) * (9 / 5) < (14 - Real.sqrt 15) * u := by
                have hA : (14 - 31 / 8 : ℝ) < 14 - Real.sqrt 15 := by linarith
                nlinarith
              linarith
            rw [hmul15]
            linarith
          have hdiv := div_le_div_of_nonneg_left (sq_nonneg γ)
            (add_pos_of_pos_of_nonneg (polyD_pos γ) (Real.sqrt_nonneg _)) hden_le
          exact hdiv.trans
            ((le_max_right _ _).trans (greedyApproxRatio_ge_near hγ_half.le hγ_lt hr))
        · push Not at hu_ge
          exact uniform_fourth_near_small_u hγ0 hγ_gt hγ_lt hr hu_ge

/-- **Uniform worst-case lower bound**: for every `0 < γ ≤ 1` and `r ≥ 2`,
`R_gr(γ, r)` dominates all four terms `γ / r`, `γ ^ 2 / (polyB γ + Real.sqrt (γ * (r - 1)))`,
`γ ^ (r + 1) / (2 - γ + γ ^ (r + 1))`, and
`γ ^ 2 / (14 * (polyB γ + Real.sqrt (γ * (1 - γ) * (r - 1))))`. -/
theorem greedyApproxRatio_ge_uniform {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hr : 2 ≤ r) :
    max (γ / (r : ℝ))
      (max (γ ^ 2 / (polyB γ + Real.sqrt (γ * ((r : ℝ) - 1))))
        (max (γ ^ (r + 1) / (2 - γ + γ ^ (r + 1)))
          (γ ^ 2 / (14 * (polyB γ + Real.sqrt (γ * (1 - γ) * ((r : ℝ) - 1))))))) ≤
      greedyApproxRatio γ r := by
  have hume := greedyApproxRatio_ge_universal_max_endpoint hγ0 hγ1 hr
  have h4 := greedyApproxRatio_ge_uniform_fourth hγ0 hγ1 hr
  exact max_le (le_trans (le_max_left _ _) hume)
    (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hume))
      (max_le (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hume)) h4))

end NearAndUniformLowerBound

end Papers.arxiv_2610_26967

end
