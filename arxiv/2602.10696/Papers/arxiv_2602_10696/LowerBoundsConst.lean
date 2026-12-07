module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Yuxuan Han, Han Zhong, Zhengyuan
   Zhou, Jose Blanchet, "Robust Assortment Optimization from Observational Data",
   arXiv:2602.10696 (v3), https://arxiv.org/abs/2602.10696. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10696.Duality
public import Papers.arxiv_2602_10696.PackingAndKL

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Minimax Suboptimality Lower Bounds for Constant Robust Set Size (Example 1)

This module formalizes the optimal robust assortment lemmas, reduction to `[4K]`, Step-2.1 dual
variable bounds, pointwise suboptimality lower bounds, and Theorem 2 (`thm:_lower_bound_1`) for
the constant robust set size model (`constRobustRevenue`, Example 1) from Lu, Han, Zhong, Zhou,
and Blanchet, *Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10696.isOptAssortment_hardDiv`,
  `Papers.arxiv_2602_10696.constRobustRevenue_hardDiv_le_tilde`: optimality of `S_star` and
  `[4K]` reduction for the non-uniform hard instance class `𝒱`.
* `Papers.arxiv_2602_10696.isOptAssortment_hardUni`,
  `Papers.arxiv_2602_10696.constRobustRevenue_hardUni_le_tilde`: optimality of `S_star` and
  `[4K]` reduction for the uniform hard instance class `𝒱_uni`.
* `Papers.arxiv_2602_10696.scalarLogDualObj`,
  `Papers.arxiv_2602_10696.deriv_reparam_lower_bound`,
  `Papers.arxiv_2602_10696.deriv_reparam_sufficient`,
  `Papers.arxiv_2602_10696.lamLowerFactorConst`: shared Step-2.1 analytic dual helpers.
* `Papers.arxiv_2602_10696.hardDiv_constDual_opt_bounds`,
  `Papers.arxiv_2602_10696.hardUni_constDual_opt_bounds`,
  `Papers.arxiv_2602_10696.subOpt_hardDiv_ge_symmDiff`,
  `Papers.arxiv_2602_10696.subOpt_hardDiv_ge_symmDiff_of_card_le`,
  `Papers.arxiv_2602_10696.subOpt_hardUni_ge_symmDiff`,
  `Papers.arxiv_2602_10696.subOpt_hardUni_ge_symmDiff_of_card_le`: dual variable bounds and
  symmetric difference suboptimality lower bounds.
* `Papers.arxiv_2602_10696.constLowerBoundMinK`, `Papers.arxiv_2602_10696.cLB`,
  `Papers.arxiv_2602_10696.thm_lower_bound_1_nonuniform`,
  `Papers.arxiv_2602_10696.thm_lower_bound_1_uniform`: Theorem 2 minimax suboptimality lower
  bounds for the non-uniform and uniform revenue cases.

## Source correspondence

* `tex/theory.tex`: Section 5.1 (`thm:_lower_bound_1`).
* `tex/appendix/proof_main_jin.tex`: Appendix B.3 (`lem: optimal robust assortment`,
  `eq: simplification jin`, `eq:_proof_lower_bound_1`, Step 2.1, Step 2.3,
  `lem: optimal robust assortment uniform`, `eq: simplification jin uniform`,
  `eq:_proof_lower_bound_3`).
-/

public section

namespace Papers.arxiv_2602_10696

open scoped ENNReal BigOperators Topology
open MeasureTheory InformationTheory Filter

section HardInstanceReductions

private lemma constDualObj_ratio_mono {D₁ D₂ W₁ W₂ rMax ρ lam : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (hrMax : 0 ≤ rMax) (hlam : 0 ≤ lam) (hWD : W₁ / D₁ ≤ W₂ / D₂) :
    -lam * Real.log ((D₁ + W₁ * Real.exp (-rMax / lam)) / (D₁ + W₁)) - lam * ρ ≤
      -lam * Real.log ((D₂ + W₂ * Real.exp (-rMax / lam)) / (D₂ + W₂)) - lam * ρ := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  · set e := Real.exp (-rMax / lam)
    have he_pos : 0 < e := Real.exp_pos _
    have he_le : e ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrMax) hlam_pos.le)
    have hWD_mul : W₁ * D₂ ≤ W₂ * D₁ := by
      have hmul := mul_le_mul_of_nonneg_right hWD (mul_pos hD₁ hD₂).le
      have h1 : W₁ / D₁ * (D₁ * D₂) = W₁ * D₂ := by field_simp [hD₁.ne']
      have h2 : W₂ / D₂ * (D₁ * D₂) = W₂ * D₁ := by field_simp [hD₂.ne']
      linarith
    have hratio : (D₂ + W₂ * e) / (D₂ + W₂) ≤ (D₁ + W₁ * e) / (D₁ + W₁) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : 0 ≤ (1 - e) * (W₂ * D₁ - W₁ * D₂) :=
        mul_nonneg (sub_nonneg.mpr he_le) (sub_nonneg.mpr hWD_mul)
      nlinarith
    have hlog := Real.log_le_log (by positivity : 0 < (D₂ + W₂ * e) / (D₂ + W₂)) hratio
    linarith [mul_le_mul_of_nonneg_left hlog hlam_pos.le]

private lemma constRobustRevenue_mono_of_dual {N : ℕ} {r v : Fin N → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {S₁ S₂ : Finset (Fin N)}
    (hdual : ∀ lam : ℝ, 0 ≤ lam → constDualObj r v ρ S₁ lam ≤ constDualObj r v ρ S₂ lam) :
    constRobustRevenue r v hv ρ S₁ ≤ constRobustRevenue r v hv ρ S₂ := by
  rw [constRobustRevenue_eq_sSup_constDualObj_ici hr hv hρ S₁,
    constRobustRevenue_eq_sSup_constDualObj_ici hr hv hρ S₂]
  have hbdd : BddAbove (constDualObj r v ρ S₂ '' Set.Ici 0) := by
    rw [show constDualObj r v ρ S₂ = pmfDualObj r (mnlPMF v hv S₂) ρ from
      funext fun lam ↦ (pmfDualObj_mnlPMF_eq_constDualObj r v hv ρ S₂ lam).symm]
    exact bddAbove_pmfDualObj_ici hr (mnlPMF v hv S₂) hρ
  refine csSup_le (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact le_trans (hdual lam hlam) (le_csSup hbdd ⟨lam, hlam, rfl⟩)

private lemma sum_filter_ite_const {N : ℕ} (S : Finset (Fin N)) (p : Fin N → Prop)
    [DecidablePred p] (a b : ℝ) :
    ∑ i ∈ S, (if p i then a else b) =
      ((S.filter p).card : ℝ) * a + ((S.filter fun i ↦ ¬ p i).card : ℝ) * b := by
  rw [← Finset.sum_filter_add_sum_filter_not S p]
  have h1 : ∑ i ∈ S.filter p, (if p i then a else b) = ((S.filter p).card : ℝ) * a := by
    rw [Finset.sum_congr rfl fun i hi ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hi).2 h,
      Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ i ∈ S.filter (fun i ↦ ¬ p i), (if p i then a else b) =
      ((S.filter fun i ↦ ¬ p i).card : ℝ) * b := by
    rw [Finset.sum_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hi).2,
      Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]

private lemma card_filter_add_card_filter_not {N : ℕ} (S : Finset (Fin N)) (p : Fin N → Prop)
    [DecidablePred p] :
    (S.filter p).card + (S.filter fun i ↦ ¬ p i).card = S.card := by
  have h := Finset.sum_filter_add_sum_filter_not S p (fun _ ↦ (1 : ℕ))
  simpa using h

private lemma hardDiv_dualRatio_eq {N K : ℕ} {rMax eps : ℝ}
    {S_star : Finset (Fin N)} (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    (S : Finset (Fin N)) (ρ lam : ℝ) :
    let n_lt : ℕ := (S.filter fun i : Fin N ↦ i.1 < 4 * K).card
    let n_ge : ℕ := (S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card
    let m : ℕ := (S ∩ S_star).card
    let D : ℝ := 1 + (n_ge : ℝ)
    let W : ℝ := (n_lt : ℝ) / (K : ℝ) + (m : ℝ) * eps
    constDualObj (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) ρ S lam =
      -lam * Real.log ((D + W * Real.exp (-rMax / lam)) / (D + W)) - lam * ρ := by
  intro n_lt n_ge m D W
  classical
  have hsplit_v : ∀ i : Fin N, hardDivAttr N K eps S_star i =
      (if i.1 < 4 * K then 1 / (K : ℝ) else 1) + (if i ∈ S_star then eps else 0) := fun i ↦ by
    rw [hardDivAttr_def]
    by_cases hi : i ∈ S_star
    · simp [hi, hS_sub i hi]
    · by_cases h4 : i.1 < 4 * K <;> simp [hi, h4]
  have hsplit_ve : ∀ i : Fin N,
      hardDivAttr N K eps S_star i * Real.exp (-hardDivRev N K rMax S_star i / lam) =
        (if i.1 < 4 * K then (1 / (K : ℝ)) * Real.exp (-rMax / lam) else 1) +
          (if i ∈ S_star then eps * Real.exp (-rMax / lam) else 0) := fun i ↦ by
    rw [hardDivAttr_def, hardDivRev_def]
    by_cases hi : i ∈ S_star
    · simp [hi, hS_sub i hi]; ring
    · by_cases h4 : i.1 < 4 * K <;> simp [hi, h4]
  have hm_sum : ∀ c : ℝ, ∑ i ∈ S, (if i ∈ S_star then c else 0) = (m : ℝ) * c := fun c ↦ by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  have htot : totalAttr (hardDivAttr N K eps S_star) S = D + W := by
    rw [totalAttr_def, Finset.sum_congr rfl fun i _ ↦ hsplit_v i, Finset.sum_add_distrib,
      sum_filter_ite_const, hm_sum]
    dsimp only [D, W, n_lt, n_ge, m]; ring
  have hnum : 1 + ∑ i ∈ S, hardDivAttr N K eps S_star i *
      Real.exp (-hardDivRev N K rMax S_star i / lam) = D + W * Real.exp (-rMax / lam) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit_ve i, Finset.sum_add_distrib,
      sum_filter_ite_const, hm_sum]
    dsimp only [D, W, n_lt, n_ge, m]; ring
  rw [constDualObj_def, htot, hnum]

private lemma exists_tilde_subset_fourK {N K : ℕ} (hN : 4 * K ≤ N)
    {S_star : Finset (Fin N)} (hS_card : S_star.card = K)
    (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    {S : Finset (Fin N)} (hS : S.card ≤ K) :
    ∃ S_tilde : Finset (Fin N),
      S_tilde.card = K ∧ (∀ i ∈ S_tilde, i.1 < 4 * K) ∧ S_tilde ∩ S_star = S ∩ S_star := by
  classical
  let U : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < 4 * K
  have hU_card : U.card = 4 * K := by
    have himg : U.image Fin.val = Finset.range (4 * K) := by
      ext m
      simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm hN⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injective U Fin.val_injective, himg, Finset.card_range]
  have hdiff_card : (U \ S_star).card = 3 * K := by
    have h1 := Finset.card_sdiff_add_card_inter U S_star
    have hS_U : S_star ⊆ U := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS_sub i hi⟩
    rw [Finset.inter_eq_right.mpr hS_U, hS_card, hU_card] at h1; omega
  have hinter_le : (S ∩ S_star).card ≤ K :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) hS
  obtain ⟨B, hB_sub, hB_card⟩ :=
    Finset.exists_subset_card_eq (by omega : K - (S ∩ S_star).card ≤ (U \ S_star).card)
  refine ⟨(S ∩ S_star) ∪ B, ?_, ?_, ?_⟩
  · have hdisj : Disjoint (S ∩ S_star) B := Finset.disjoint_left.mpr fun i hi hiB ↦
      (Finset.mem_sdiff.mp (hB_sub hiB)).2 (Finset.mem_inter.mp hi).2
    rw [Finset.card_union_of_disjoint hdisj, hB_card]; omega
  · intro i hi
    rcases Finset.mem_union.mp hi with hiA | hiB
    · exact hS_sub i (Finset.mem_inter.mp hiA).2
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hB_sub hiB)).1).2
  · ext i
    simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id (fun hB ↦ absurd h2 (Finset.mem_sdiff.mp (hB_sub hB)).2),
      fun hi ↦ ⟨Or.inl hi, hi.2⟩⟩

private lemma hardDiv_constRobustRevenue_le_of_target {N K : ℕ} (hK : 0 < K)
    {rMax eps ρ : ℝ} (hrMax : 0 ≤ rMax) (heps : 0 ≤ eps) (hρ : 0 ≤ ρ)
    {S_star S T : Finset (Fin N)} (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    (hS : S.card ≤ K) (hT_card : T.card = K) (hT_sub : ∀ i ∈ T, i.1 < 4 * K)
    (hinter : (S ∩ S_star).card ≤ (T ∩ S_star).card)
    {hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i} :
    constRobustRevenue (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) hv ρ S ≤
      constRobustRevenue (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) hv ρ T := by
  have hr : ∀ i, 0 ≤ hardDivRev N K rMax S_star i := fun i ↦ hardDivRev_nonneg hrMax S_star i
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine constRobustRevenue_mono_of_dual hr hv hρ fun lam hlam ↦ ?_
  rw [hardDiv_dualRatio_eq hS_sub S ρ lam, hardDiv_dualRatio_eq hS_sub T ρ lam]
  have hS_split := card_filter_add_card_filter_not S (fun i : Fin N ↦ i.1 < 4 * K)
  have h_lt_le : ((S.filter fun i : Fin N ↦ i.1 < 4 * K).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (by omega : (S.filter fun i : Fin N ↦ i.1 < 4 * K).card ≤ K)
  have hT_lt : (T.filter fun i : Fin N ↦ i.1 < 4 * K).card = K := by
    rw [Finset.filter_true_of_mem hT_sub, hT_card]
  have hT_ge : (T.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card = 0 := by
    rw [Finset.filter_false_of_mem fun i hi ↦ not_not.mpr (hT_sub i hi), Finset.card_empty]
  have hWD : (((S.filter fun i : Fin N ↦ i.1 < 4 * K).card : ℝ) / (K : ℝ) +
      ((S ∩ S_star).card : ℝ) * eps) /
      (1 + ((S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card : ℝ)) ≤
      (((T.filter fun i : Fin N ↦ i.1 < 4 * K).card : ℝ) / (K : ℝ) +
        ((T ∩ S_star).card : ℝ) * eps) /
      (1 + ((T.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card : ℝ)) := by
    rw [hT_lt, hT_ge, Nat.cast_zero, add_zero, div_one, div_self hKpos.ne']
    have hD1 : (1 : ℝ) ≤ 1 + ((S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card]
    have h1 : ((S.filter fun i : Fin N ↦ i.1 < 4 * K).card : ℝ) / (K : ℝ) ≤ 1 :=
      (div_le_one hKpos).mpr h_lt_le
    have h2 : ((S ∩ S_star).card : ℝ) * eps ≤ ((T ∩ S_star).card : ℝ) * eps :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hinter) heps
    exact le_trans (div_le_self (by positivity) hD1) (by linarith)
  exact constDualObj_ratio_mono (by positivity) (by positivity) (by positivity) (by positivity)
    hrMax hlam hWD

/-- Optimal robust assortment for the non-uniform hard instance class `𝒱`
(`lem: optimal robust assortment`): `S_star` maximizes `constRobustRevenue` over `|S| ≤ K`. -/
theorem isOptAssortment_hardDiv {N K : ℕ} (hK : 0 < K)
    {rMax eps ρ : ℝ} (hrMax : 0 ≤ rMax) (heps : 0 ≤ eps) (hρ : 0 ≤ ρ)
    {S_star : Finset (Fin N)} (hS_card : S_star.card = K)
    (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    {hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i} :
    IsOptAssortment
      (constRobustRevenue (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) hv ρ)
      K S_star := by
  rw [isOptAssortment_iff]
  refine ⟨hS_card.le, fun S hS ↦ ?_⟩
  refine hardDiv_constRobustRevenue_le_of_target hK hrMax heps hρ hS_sub hS hS_card hS_sub ?_
  rw [Finset.inter_self]
  exact Finset.card_le_card Finset.inter_subset_right

/-- Reduction to `[4K]` for the non-uniform hard instance class (`eq: simplification jin`):
every `S` with `|S| ≤ K` is dominated by a `K`-subset `S_tilde ⊆ [4K]` preserving `S ∩ S_star`. -/
theorem constRobustRevenue_hardDiv_le_tilde {N K : ℕ} (hK : 0 < K) (hN : 4 * K ≤ N)
    {rMax eps ρ : ℝ} (hrMax : 0 ≤ rMax) (heps : 0 ≤ eps) (hρ : 0 ≤ ρ)
    {S_star : Finset (Fin N)} (hS_card : S_star.card = K)
    (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    {hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i}
    {S : Finset (Fin N)} (hS : S.card ≤ K) :
    ∃ S_tilde : Finset (Fin N),
      S_tilde.card = K ∧ (∀ i ∈ S_tilde, i.1 < 4 * K) ∧ S_tilde ∩ S_star = S ∩ S_star ∧
      constRobustRevenue (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) hv ρ S ≤
        constRobustRevenue (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) hv ρ
          S_tilde := by
  obtain ⟨S_tilde, hT_card, hT_sub, hT_inter⟩ := exists_tilde_subset_fourK hN hS_card hS_sub hS
  exact ⟨S_tilde, hT_card, hT_sub, hT_inter,
    hardDiv_constRobustRevenue_le_of_target hK hrMax heps hρ hS_sub hS hT_card hT_sub
      (by rw [hT_inter])⟩

/-- Optimal robust assortment for the uniform hard instance class `𝒱_uni`
(`lem: optimal robust assortment uniform`): `S_star` maximizes `constRobustRevenue`. -/
theorem isOptAssortment_hardUni {N K : ℕ}
    {rMax eps' ρ : ℝ} (hrMax : 0 ≤ rMax) (heps : 0 ≤ eps') (hρ : 0 ≤ ρ)
    {S_star : Finset (Fin N)} (hS_card : S_star.card = K)
    {hv : ∀ i, 0 ≤ hardUniAttr N K eps' S_star i} :
    IsOptAssortment
      (constRobustRevenue (hardUniRev N rMax) (hardUniAttr N K eps' S_star) hv ρ)
      K S_star := by
  have hKN : K ≤ N := by simpa [hS_card] using Finset.card_le_univ S_star
  have htop : IsOptAssortment (attrSum (hardUniAttr N K eps' S_star)) K S_star := by
    refine isOptAssortment_attrSum_of_top hv (by rw [hS_card, min_eq_left hKN]) ?_
    intro i hi j hj
    rw [hardUniAttr_of_mem hi, hardUniAttr_of_notMem hj]; linarith
  exact isOptAssortment_constRobustRevenue_of_uniform hrMax (fun i ↦ hardUniRev_def N rMax i)
    hv hρ htop

private lemma attrSum_hardUni_eq {N K : ℕ} (eps' : ℝ) (S_star S : Finset (Fin N)) :
    attrSum (hardUniAttr N K eps' S_star) S =
      (S.card : ℝ) / (K : ℝ) + ((S ∩ S_star).card : ℝ) * eps' := by
  classical
  have hsplit : ∀ i : Fin N,
      hardUniAttr N K eps' S_star i = 1 / (K : ℝ) + (if i ∈ S_star then eps' else 0) := fun i ↦ by
    rw [hardUniAttr_def]; by_cases hi : i ∈ S_star <;> simp [hi]
  rw [attrSum_def, Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma constDualObj_hardUni_eq {N K : ℕ} (rMax eps' ρ : ℝ) (S_star S : Finset (Fin N))
    (lam : ℝ) :
    let W : ℝ := attrSum (hardUniAttr N K eps' S_star) S
    constDualObj (hardUniRev N rMax) (hardUniAttr N K eps' S_star) ρ S lam =
      -lam * Real.log ((1 + W * Real.exp (-rMax / lam)) / (1 + W)) - lam * ρ := by
  intro W
  have hsum : ∑ i ∈ S, hardUniAttr N K eps' S_star i * Real.exp (-hardUniRev N rMax i / lam) =
      W * Real.exp (-rMax / lam) := by
    simp only [hardUniRev_def, ← Finset.sum_mul, W, attrSum_def]
  rw [constDualObj_def, hsum, totalAttr_def, ← attrSum_def]

/-- Reduction to `[4K]` for the uniform hard instance class (`eq: simplification jin uniform`):
every `S` with `|S| ≤ K` is dominated by a `K`-subset `S_tilde ⊆ [4K]` preserving `S ∩ S_star`. -/
theorem constRobustRevenue_hardUni_le_tilde {N K : ℕ} (hK : 0 < K) (hN : 4 * K ≤ N)
    {rMax eps' ρ : ℝ} (hrMax : 0 ≤ rMax) (hρ : 0 ≤ ρ)
    {S_star : Finset (Fin N)} (hS_card : S_star.card = K)
    (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    {hv : ∀ i, 0 ≤ hardUniAttr N K eps' S_star i}
    {S : Finset (Fin N)} (hS : S.card ≤ K) :
    ∃ S_tilde : Finset (Fin N),
      S_tilde.card = K ∧ (∀ i ∈ S_tilde, i.1 < 4 * K) ∧ S_tilde ∩ S_star = S ∩ S_star ∧
      constRobustRevenue (hardUniRev N rMax) (hardUniAttr N K eps' S_star) hv ρ S ≤
        constRobustRevenue (hardUniRev N rMax) (hardUniAttr N K eps' S_star) hv ρ S_tilde := by
  obtain ⟨S_tilde, hT_card, hT_sub, hT_inter⟩ := exists_tilde_subset_fourK hN hS_card hS_sub hS
  refine ⟨S_tilde, hT_card, hT_sub, hT_inter, ?_⟩
  have hr : ∀ i, 0 ≤ hardUniRev N rMax i := fun i ↦ by rw [hardUniRev_def]; exact hrMax
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine constRobustRevenue_mono_of_dual hr hv hρ fun lam hlam ↦ ?_
  rw [constDualObj_hardUni_eq rMax eps' ρ S_star S lam,
    constDualObj_hardUni_eq rMax eps' ρ S_star S_tilde lam]
  have hW : attrSum (hardUniAttr N K eps' S_star) S ≤
      attrSum (hardUniAttr N K eps' S_star) S_tilde := by
    rw [attrSum_hardUni_eq, attrSum_hardUni_eq, hT_card, hT_inter]
    linarith [div_le_div_of_nonneg_right (Nat.cast_le.mpr hS) hKpos.le]
  exact constDualObj_ratio_mono zero_lt_one zero_lt_one (attrSum_nonneg hv S)
    (attrSum_nonneg hv S_tilde) hrMax hlam (by simpa using hW)

end HardInstanceReductions

section Step21Analytic

/-- Scalar dual objective `-λ * log((1 + x * exp(-rMax / λ)) / denom) - λ * ρ` unifying the
constant and varying Step-2.1 dual variable analyses. -/
noncomputable def scalarLogDualObj (rMax denom ρ x lam : ℝ) : ℝ :=
  -lam * Real.log ((1 + x * Real.exp (-rMax / lam)) / denom) - lam * ρ

lemma scalarLogDualObj_def (rMax denom ρ x lam : ℝ) :
    scalarLogDualObj rMax denom ρ x lam =
      -lam * Real.log ((1 + x * Real.exp (-rMax / lam)) / denom) - lam * ρ := by rfl

@[simp]
lemma scalarLogDualObj_zero (rMax denom ρ x : ℝ) :
    scalarLogDualObj rMax denom ρ x 0 = 0 := by simp [scalarLogDualObj]

lemma constDualObj_hardDiv_eq_scalarLogDualObj {N K : ℕ} (hK : 0 < K)
    {rMax eps ρ : ℝ} {S_star S : Finset (Fin N)}
    (hS_star_sub : ∀ i ∈ S_star, i.1 < 4 * K) (hS_card : S.card = K)
    (hS_sub : ∀ i ∈ S, i.1 < 4 * K) (lam : ℝ) :
    constDualObj (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) ρ S lam =
      scalarLogDualObj rMax (2 + ((S ∩ S_star).card : ℝ) * eps) ρ
        (1 + ((S ∩ S_star).card : ℝ) * eps) lam := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [hardDiv_dualRatio_eq hS_star_sub S ρ lam, scalarLogDualObj_def]
  have hS_lt : (S.filter fun i : Fin N ↦ i.1 < 4 * K).card = K := by
    rw [Finset.filter_true_of_mem hS_sub, hS_card]
  have hS_ge : (S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card = 0 := by
    rw [Finset.filter_false_of_mem fun i hi ↦ not_not.mpr (hS_sub i hi), Finset.card_empty]
  rw [hS_lt, hS_ge, Nat.cast_zero, add_zero, div_self hKpos.ne']
  congr 2; ring

lemma constDualObj_hardUni_eq_scalarLogDualObj {N K : ℕ} (hK : 0 < K)
    {rMax eps' ρ : ℝ} {S_star S : Finset (Fin N)} (hS_card : S.card = K) (lam : ℝ) :
    constDualObj (hardUniRev N rMax) (hardUniAttr N K eps' S_star) ρ S lam =
      scalarLogDualObj rMax (2 + ((S ∩ S_star).card : ℝ) * eps') ρ
        (1 + ((S ∩ S_star).card : ℝ) * eps') lam := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [constDualObj_hardUni_eq, attrSum_hardUni_eq, hS_card, div_self hKpos.ne',
    scalarLogDualObj_def]
  congr 2; ring

/-- Continuity of `scalarLogDualObj rMax denom ρ x` on `[0, ∞)` when `0 ≤ rMax`, `0 < denom`,
and `0 ≤ x`. -/
theorem continuousOn_scalarLogDualObj {rMax denom ρ x : ℝ} (hrMax : 0 ≤ rMax)
    (hdenom : 0 < denom) (hx : 0 ≤ x) :
    ContinuousOn (scalarLogDualObj rMax denom ρ x) (Set.Ici 0) := by
  intro lam hlam
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam) with rfl | hlam_pos
  · rw [ContinuousWithinAt, scalarLogDualObj_zero]
    let C := max |Real.log (1 / denom)| |Real.log ((1 + x) / denom)|
    have habs_log : ∀ t : ℝ, 0 < t →
        |Real.log ((1 + x * Real.exp (-rMax / t)) / denom)| ≤ C := fun t ht_pos ↦ by
      have harg_lo : 1 / denom ≤ (1 + x * Real.exp (-rMax / t)) / denom :=
        div_le_div_of_nonneg_right (by linarith [mul_nonneg hx (Real.exp_pos (-rMax / t)).le])
          hdenom.le
      have harg_pos : 0 < (1 + x * Real.exp (-rMax / t)) / denom :=
        lt_of_lt_of_le (div_pos zero_lt_one hdenom) harg_lo
      have hexp_le : Real.exp (-rMax / t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrMax) ht_pos.le)
      have harg_hi : (1 + x * Real.exp (-rMax / t)) / denom ≤ (1 + x) / denom :=
        div_le_div_of_nonneg_right (by nlinarith) hdenom.le
      exact abs_le.mpr
        ⟨le_trans (neg_le.mpr (le_trans (neg_le_abs _) (le_max_left _ _)))
            (Real.log_le_log (div_pos zero_lt_one hdenom) harg_lo),
          le_trans (Real.log_le_log harg_pos harg_hi)
            (le_trans (le_abs_self _) (le_max_right _ _))⟩
    have hlow : ∀ᶠ t in 𝓝[≥] (0 : ℝ), -t * (C + |ρ|) ≤ scalarLogDualObj rMax denom ρ x t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
      · simp
      · have h1 := (abs_le.mp (habs_log t ht_pos)).2; have h2 := le_abs_self ρ
        rw [scalarLogDualObj_def]; nlinarith
    have hhigh : ∀ᶠ t in 𝓝[≥] (0 : ℝ), scalarLogDualObj rMax denom ρ x t ≤ t * (C + |ρ|) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
      · simp
      · have h1 := (abs_le.mp (habs_log t ht_pos)).1; have h2 := neg_le_abs ρ
        rw [scalarLogDualObj_def]; nlinarith
    have hlin : Tendsto (fun t : ℝ ↦ t * (C + |ρ|)) (𝓝[≥] 0) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        (continuousAt_id.mul_const (C + |ρ|) :
          ContinuousAt (fun t : ℝ ↦ t * (C + |ρ|)) 0).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hlin.neg) hlin hlow hhigh
  · have hsum_pos : 0 < 1 + x * Real.exp (-rMax / lam) := by positivity
    have hcont_arg : ContinuousAt (fun t : ℝ ↦ (1 + x * Real.exp (-rMax / t)) / denom) lam :=
      (continuousAt_const.add (continuousAt_const.mul
        (continuousAt_const.div continuousAt_id hlam_pos.ne').rexp)).div_const denom
    have hcont : ContinuousAt (scalarLogDualObj rMax denom ρ x) lam :=
      (((continuousAt_id.neg.mul (hcont_arg.log (div_pos hsum_pos hdenom).ne')).sub
        (continuousAt_id.mul continuousAt_const))).congr
        (Eventually.of_forall fun t ↦ (scalarLogDualObj_def rMax denom ρ x t).symm)
    exact hcont.continuousWithinAt

/-- Derivative of `scalarLogDualObj rMax denom ρ x` at `λ > 0`. -/
lemma hasDerivAt_scalarLogDualObj {rMax denom ρ x lam : ℝ}
    (hdenom : 0 < denom) (hx : 0 ≤ x) (hlam : 0 < lam) :
    HasDerivAt (scalarLogDualObj rMax denom ρ x)
      (Real.log denom - ρ - Real.log (1 + x * Real.exp (-rMax / lam)) -
        (rMax / lam) * (x * Real.exp (-rMax / lam) / (1 + x * Real.exp (-rMax / lam))))
      lam := by
  have hsum_pos : 0 < 1 + x * Real.exp (-rMax / lam) := by positivity
  have hdiv_pos : 0 < (1 + x * Real.exp (-rMax / lam)) / denom := div_pos hsum_pos hdenom
  have hinv : HasDerivAt (fun t : ℝ ↦ -rMax / t)
      ((0 * lam - (-rMax) * 1) / lam ^ 2) lam :=
    (hasDerivAt_const lam (-rMax)).fun_div (hasDerivAt_id' lam) hlam.ne'
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((1 + x * Real.exp (-rMax / t)) / denom))
      ((x * (Real.exp (-rMax / lam) * ((0 * lam - (-rMax) * 1) / lam ^ 2)) / denom) /
        ((1 + x * Real.exp (-rMax / lam)) / denom)) lam :=
    (((hinv.exp.const_mul x).const_add 1).div_const denom).log hdiv_pos.ne'
  have hmul := ((hasDerivAt_id' lam).fun_neg.fun_mul hlog).fun_sub
    ((hasDerivAt_id' lam).mul_const ρ)
  rw [show scalarLogDualObj rMax denom ρ x = fun t : ℝ ↦
      -t * Real.log ((1 + x * Real.exp (-rMax / t)) / denom) - t * ρ from
    funext fun t ↦ scalarLogDualObj_def rMax denom ρ x t]
  convert hmul using 1
  rw [Real.log_div hsum_pos.ne' hdenom.ne']
  field_simp [hlam.ne', hdenom.ne', hsum_pos.ne']
  ring

private lemma strictAntiOn_derivAux {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun s : ℝ ↦
      Real.log (1 + x * Real.exp (-s)) +
        s * (x * Real.exp (-s) / (1 + x * Real.exp (-s)))) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  let φ : ℝ → ℝ := fun s ↦
    Real.log (1 + x * Real.exp (-s)) + s * (x * Real.exp (-s) / (1 + x * Real.exp (-s)))
  have hdiff : ∀ s ∈ Set.Ioo s₁ s₂,
      HasDerivAt φ (-s * (x * Real.exp (-s)) / (1 + x * Real.exp (-s)) ^ 2) s := fun s _ ↦ by
    have hsum_pos : 0 < 1 + x * Real.exp (-s) := by positivity
    have hq : HasDerivAt (fun t : ℝ ↦ x * Real.exp (-t)) (-(x * Real.exp (-s))) s := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (hasDerivAt_id' s).fun_neg.exp.const_mul x
    have hlog := (hq.const_add 1).log hsum_pos.ne'
    have hfrac := hq.fun_div (hq.const_add 1) hsum_pos.ne'
    dsimp only [φ]
    convert hlog.fun_add ((hasDerivAt_id' s).fun_mul hfrac) using 1
    field_simp [hsum_pos.ne']; ring
  have hcont : ContinuousOn φ (Set.Icc s₁ s₂) := fun s _ ↦ by
    have hsum_pos : 0 < 1 + x * Real.exp (-s) := by positivity
    exact ((((continuousAt_const.add (continuousAt_const.mul
      continuousAt_id.neg.rexp)).log hsum_pos.ne')).add
      (continuousAt_id.mul ((continuousAt_const.mul continuousAt_id.neg.rexp).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id.neg.rexp))
        hsum_pos.ne'))).continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hlt hcont hdiff
  have hc_pos : 0 < c := lt_trans (Set.mem_Ioi.mp hs₁) hc.1
  have hderiv_neg : -c * (x * Real.exp (-c)) / (1 + x * Real.exp (-c)) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith [mul_pos hc_pos (mul_pos hx (Real.exp_pos (-c)))])
      (sq_pos_of_pos (by positivity))
  rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
  linarith [mul_neg_of_neg_of_pos hderiv_neg (sub_pos.mpr hlt)]

/-- If the derivative of `scalarLogDualObj rMax denom ρ x` is nonnegative at `lam₀ > 0`, then
`scalarLogDualObj rMax denom ρ x` is strictly increasing on `[0, lam₀]`. -/
theorem strictMonoOn_scalarLogDualObj_of_deriv_nonneg {rMax denom ρ x lam₀ : ℝ}
    (hrMax : 0 < rMax) (hdenom : 0 < denom) (hx : 0 < x) (hlam₀ : 0 < lam₀)
    (hderiv : 0 ≤ Real.log denom - ρ - Real.log (1 + x * Real.exp (-rMax / lam₀)) -
      (rMax / lam₀) * (x * Real.exp (-rMax / lam₀) / (1 + x * Real.exp (-rMax / lam₀)))) :
    StrictMonoOn (scalarLogDualObj rMax denom ρ x) (Set.Icc 0 lam₀) := by
  intro a ha b hb hab
  have hcont : ContinuousOn (scalarLogDualObj rMax denom ρ x) (Set.Icc a b) :=
    (continuousOn_scalarLogDualObj hrMax.le hdenom hx.le).mono fun _ ht ↦
      Set.mem_Ici.mpr (le_trans ha.1 ht.1)
  have hdiff : ∀ c ∈ Set.Ioo a b,
      HasDerivAt (scalarLogDualObj rMax denom ρ x)
        (Real.log denom - ρ - Real.log (1 + x * Real.exp (-rMax / c)) -
          (rMax / c) * (x * Real.exp (-rMax / c) / (1 + x * Real.exp (-rMax / c)))) c :=
    fun c hc ↦ hasDerivAt_scalarLogDualObj hdenom hx.le (lt_of_le_of_lt ha.1 hc.1)
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope (scalarLogDualObj rMax denom ρ x) _ hab hcont hdiff
  have hc_pos : 0 < c := lt_of_le_of_lt ha.1 hc.1
  have hanti := strictAntiOn_derivAux hx (div_pos hrMax hlam₀) (div_pos hrMax hc_pos)
    (div_lt_div_of_pos_left hrMax hc_pos (lt_of_lt_of_le hc.2 hb.2))
  dsimp only at hanti
  rw [← neg_div, ← neg_div] at hanti
  have hc_deriv_pos : 0 < Real.log denom - ρ - Real.log (1 + x * Real.exp (-rMax / c)) -
      (rMax / c) * (x * Real.exp (-rMax / c) / (1 + x * Real.exp (-rMax / c))) := by linarith
  rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
  linarith [mul_pos hc_deriv_pos (sub_pos.mpr hab)]

/-- Any maximizer `lamStar ∈ [0, B]` of `scalarLogDualObj` satisfies `lam₀ ≤ lamStar` whenever
`lam₀ ∈ (0, B]` has nonnegative derivative. -/
lemma le_isMaxOn_scalarLogDualObj {rMax denom ρ x lam₀ B lamStar : ℝ}
    (hrMax : 0 < rMax) (hdenom : 0 < denom) (hx : 0 < x) (hlam₀ : 0 < lam₀) (hlam₀_le : lam₀ ≤ B)
    (hderiv : 0 ≤ Real.log denom - ρ - Real.log (1 + x * Real.exp (-rMax / lam₀)) -
      (rMax / lam₀) * (x * Real.exp (-rMax / lam₀) / (1 + x * Real.exp (-rMax / lam₀))))
    (hlamStar : lamStar ∈ Set.Icc 0 B)
    (hmax : ∀ lam ∈ Set.Icc 0 B,
      scalarLogDualObj rMax denom ρ x lam ≤ scalarLogDualObj rMax denom ρ x lamStar) :
    lam₀ ≤ lamStar := by
  by_contra hlt
  push Not at hlt
  have hmono := strictMonoOn_scalarLogDualObj_of_deriv_nonneg hrMax hdenom hx hlam₀ hderiv
  linarith [hmono ⟨hlamStar.1, hlt.le⟩ ⟨hlam₀.le, le_rfl⟩ hlt, hmax lam₀ ⟨hlam₀.le, hlam₀_le⟩]

/-- Step-2.1 reparameterization analytic bound: for `0 < x ≤ 2` and `0 < u`,
`log(1 + u) + log(x / u) * (u / (1 + u)) ≤ u + 2 * √(2 * u)`. -/
lemma deriv_reparam_lower_bound {x u : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) (hu0 : 0 < u) :
    Real.log (1 + u) + Real.log (x / u) * (u / (1 + u)) ≤ u + 2 * Real.sqrt (2 * u) := by
  have hlog1 : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u)]
  have hlog2 : Real.log (x / u) * (u / (1 + u)) ≤ 2 * Real.sqrt (2 * u) := by
    by_cases hxu : x ≤ u
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (div_pos hx0 hu0).le ((div_le_one hu0).mpr hxu)) (by positivity))
        (by positivity)
    · push Not at hxu
      have hlog_le_2 : Real.log (x / u) ≤ Real.log (2 / u) :=
        Real.log_le_log (div_pos hx0 hu0) (div_le_div_of_nonneg_right hx2 hu0.le)
      have hlog_sqrt : Real.log (2 / u) ≤ 2 * Real.sqrt (2 / u) := by
        have h1 : Real.log (Real.sqrt (2 / u)) ≤ Real.sqrt (2 / u) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
        calc Real.log (2 / u) = Real.log (Real.sqrt (2 / u) ^ 2) := by
              rw [Real.sq_sqrt (by positivity)]
          _ = 2 * Real.log (Real.sqrt (2 / u)) := by rw [Real.log_pow, Nat.cast_ofNat]
          _ ≤ 2 * Real.sqrt (2 / u) := by linarith
      have hprod_le : Real.log (x / u) * (u / (1 + u)) ≤ (2 * Real.sqrt (2 / u)) * u :=
        mul_le_mul (le_trans hlog_le_2 hlog_sqrt) (div_le_self hu0.le (by linarith))
          (by positivity) (by positivity)
      have hsq_eq : (2 * Real.sqrt (2 / u)) * u = 2 * Real.sqrt (2 * u) := by
        calc (2 * Real.sqrt (2 / u)) * u
            = 2 * (Real.sqrt (2 / u) * Real.sqrt (u ^ 2)) := by
              conv_lhs => arg 2; rw [← Real.sqrt_sq hu0.le]
              ring
          _ = 2 * Real.sqrt ((2 / u) * u ^ 2) := by
              rw [← Real.sqrt_mul (by positivity) (u ^ 2)]
          _ = 2 * Real.sqrt (2 * u) := by congr 2; field_simp [hu0.ne']
      exact hprod_le.trans_eq hsq_eq
  linarith

/-- Sufficient derivative condition at `u = α * L` for `scalarLogDualObj`: produces `lam₀ > 0`
with nonnegative derivative of `scalarLogDualObj rMax denom ρ x` at `lam₀`. -/
lemma deriv_reparam_sufficient {rMax denom ρ x α L L_min c : ℝ}
    (hrMax : 0 < rMax) (hx0 : 0 < x) (hx2 : x ≤ 2)
    (hL_min : 0 < L_min) (hL : L_min ≤ L) (hα : 0 < α) (hu_lt : α * L < x)
    (hc_bound : α + 2 * Real.sqrt (2 * α / L_min) ≤ c)
    (hc_denom : c * L ≤ Real.log denom - ρ) :
    let u := α * L
    let lam₀ := rMax / Real.log (x / u)
    0 < lam₀ ∧
      0 ≤ Real.log denom - ρ - Real.log (1 + x * Real.exp (-rMax / lam₀)) -
        (rMax / lam₀) * (x * Real.exp (-rMax / lam₀) / (1 + x * Real.exp (-rMax / lam₀))) := by
  intro u lam₀
  have hL_pos : 0 < L := lt_of_lt_of_le hL_min hL
  have hu_pos : 0 < u := mul_pos hα hL_pos
  have hlog_pos : 0 < Real.log (x / u) := Real.log_pos ((one_lt_div hu_pos).mpr hu_lt)
  refine ⟨div_pos hrMax hlog_pos, ?_⟩
  have hr_div : rMax / lam₀ = Real.log (x / u) := by
    dsimp only [lam₀]; field_simp [hrMax.ne', hlog_pos.ne']
  have hexp_eq : x * Real.exp (-rMax / lam₀) = u := by
    rw [neg_div, hr_div, ← Real.log_inv, inv_div, Real.exp_log (div_pos hu_pos hx0)]
    field_simp [hx0.ne']
  rw [hr_div, hexp_eq]
  have hbound := deriv_reparam_lower_bound hx0 hx2 hu_pos
  have hsqrt_le : Real.sqrt (2 * u) ≤ Real.sqrt (2 * α / L_min) * L := by
    have hsq : 2 * u ≤ (2 * α / L_min) * L ^ 2 := by
      have h1 : 2 * α * L = (2 * α / L_min) * (L_min * L) := by field_simp [hL_min.ne']
      dsimp only [u]; rw [← mul_assoc, h1]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    calc Real.sqrt (2 * u) ≤ Real.sqrt ((2 * α / L_min) * L ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (2 * α / L_min) * Real.sqrt (L ^ 2) := Real.sqrt_mul (by positivity) (L ^ 2)
      _ = Real.sqrt (2 * α / L_min) * L := by rw [Real.sqrt_sq hL_pos.le]
  have hsum_le : u + 2 * Real.sqrt (2 * u) ≤ c * L :=
    le_trans (by dsimp only [u]; nlinarith) (mul_le_mul_of_nonneg_right hc_bound hL_pos.le)
  linarith

/-- Closed-form positive lower-bound factor for the optimal dual variable `λ★` in terms of `cHi`,
yielding `rMax * lamLowerFactorConst cHi ≤ λ★` (`eq: lambda star lower bound`). -/
noncomputable def lamLowerFactorConst (cHi : ℝ) : ℝ :=
  1 / Real.log (64 / ((Real.log 2) ^ 2 * (min cHi 1) ^ 2))

lemma lamLowerFactorConst_def (cHi : ℝ) :
    lamLowerFactorConst cHi =
      1 / Real.log (64 / ((Real.log 2) ^ 2 * (min cHi 1) ^ 2)) := by rfl

lemma lamLowerFactorConst_pos {cHi : ℝ} (hcHi : 0 < cHi) :
    0 < lamLowerFactorConst cHi := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hc_pos : 0 < min cHi 1 := lt_min hcHi zero_lt_one
  have hden_le : (Real.log 2) ^ 2 * (min cHi 1) ^ 2 ≤ 1 := by
    have h1 : (Real.log 2) ^ 2 ≤ 1 := by nlinarith
    have h2 : (min cHi 1) ^ 2 ≤ 1 := by nlinarith [min_le_right cHi 1]
    exact (mul_le_mul h1 h2 (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hgt : 1 < 64 / ((Real.log 2) ^ 2 * (min cHi 1) ^ 2) := by
    rw [one_lt_div (by positivity)]; linarith
  rw [lamLowerFactorConst_def]
  exact div_pos zero_lt_one (Real.log_pos hgt)

private lemma scalarConstDualObj_opt_bounds {rMax ρ cLo cHi x lamStar : ℝ}
    (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hρ_lo : cLo * Real.log 2 ≤ ρ) (hρ_hi : ρ ≤ (1 - cHi) * Real.log 2)
    (hrMax : 0 < rMax) (hx1 : 1 ≤ x) (hx2 : x ≤ 2)
    (hlamStar : lamStar ∈ Set.Icc 0 (rMax / ρ))
    (hmax : ∀ lam ∈ Set.Icc 0 (rMax / ρ),
      scalarLogDualObj rMax (1 + x) ρ x lam ≤ scalarLogDualObj rMax (1 + x) ρ x lamStar) :
    rMax * lamLowerFactorConst cHi ≤ lamStar ∧ lamStar ≤ rMax / (cLo * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (mul_pos hcLo hlog2_pos) hρ_lo
  have hhi : lamStar ≤ rMax / (cLo * Real.log 2) :=
    le_trans hlamStar.2 (div_le_div_of_nonneg_left hrMax.le (mul_pos hcLo hlog2_pos) hρ_lo)
  have hcHi_lt : cHi < 1 := by
    linarith [(mul_le_mul_iff_of_pos_right hlog2_pos).mp (le_trans hρ_lo hρ_hi)]
  let α : ℝ := (Real.log 2 / 32) * cHi ^ 2
  let L : ℝ := Real.log (1 + x)
  have hx_pos : 0 < x := by linarith
  have h1x_pos : 0 < 1 + x := by linarith
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL_le : L ≤ 2 := by linarith [Real.log_le_sub_one_of_pos h1x_pos]
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 32 := by
    have hsq : cHi ^ 2 ≤ 1 := by nlinarith
    dsimp only [α]; nlinarith
  have hu_lt : α * L < x := by nlinarith
  have hsqrt_c : α + 2 * Real.sqrt (2 * α / Real.log 2) ≤ cHi := by
    have harg : 2 * α / Real.log 2 = (cHi / 4) ^ 2 := by
      dsimp only [α]; field_simp [hlog2_pos.ne']; ring
    rw [harg, Real.sqrt_sq (by positivity)]
    have hsq : cHi ^ 2 ≤ cHi := by nlinarith
    have h1 : Real.log 2 / 32 ≤ 1 / 2 := by linarith
    have hα_half : α ≤ cHi / 2 := calc
      α = (Real.log 2 / 32) * cHi ^ 2 := rfl
      _ ≤ (1 / 2) * cHi := mul_le_mul h1 hsq (sq_nonneg cHi) (by norm_num)
      _ = cHi / 2 := by ring
    linarith
  have hc_denom : cHi * L ≤ Real.log (1 + x) - ρ := by
    have h1 : ρ ≤ (1 - cHi) * L :=
      le_trans hρ_hi (mul_le_mul_of_nonneg_left hL_ge (sub_nonneg.mpr hcHi_lt.le))
    dsimp only [L]; linarith
  obtain ⟨hlam₀_pos, hderiv⟩ := deriv_reparam_sufficient hrMax hx_pos hx2 hlog2_pos hL_ge
    hα_pos hu_lt hsqrt_c hc_denom
  let u : ℝ := α * L
  let lam₀ : ℝ := rMax / Real.log (x / u)
  have hlam₀_gt0 : 0 < scalarLogDualObj rMax (1 + x) ρ x lam₀ := by
    have hmono := strictMonoOn_scalarLogDualObj_of_deriv_nonneg hrMax h1x_pos hx_pos
      hlam₀_pos hderiv
    simpa only [scalarLogDualObj_zero] using hmono ⟨le_rfl, hlam₀_pos.le⟩ ⟨hlam₀_pos.le, le_rfl⟩
      hlam₀_pos
  have hlam₀_le_B : lam₀ ≤ rMax / ρ := by
    by_contra hgt
    push Not at hgt
    have hexp_ge : Real.exp (-rMax / lam₀) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrMax.le)
        hlam₀_pos.le)
    have harg_ge : Real.exp (-rMax / lam₀) ≤ (1 + x * Real.exp (-rMax / lam₀)) / (1 + x) := by
      rw [le_div_iff₀ h1x_pos]; nlinarith
    have hlog_ge : -rMax / lam₀ ≤ Real.log ((1 + x * Real.exp (-rMax / lam₀)) / (1 + x)) :=
      calc -rMax / lam₀ = Real.log (Real.exp (-rMax / lam₀)) := (Real.log_exp _).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos _) harg_ge
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hlam₀_pos.le
    rw [mul_div_cancel₀ (-rMax) hlam₀_pos.ne'] at hmul
    rw [scalarLogDualObj_def] at hlam₀_gt0
    linarith [(div_lt_iff₀ hρ_pos).mp hgt]
  have hlam₀_le_star : lam₀ ≤ lamStar :=
    le_isMaxOn_scalarLogDualObj hrMax h1x_pos hx_pos hlam₀_pos hlam₀_le_B hderiv hlamStar hmax
  have hu_pos : 0 < u := mul_pos hα_pos (lt_of_lt_of_le hlog2_pos hL_ge)
  have hratio_le : x / u ≤ 64 / ((Real.log 2) ^ 2 * (min cHi 1) ^ 2) := by
    rw [min_eq_left hcHi_lt.le]
    have h1 : x / u ≤ 2 / (α * Real.log 2) :=
      div_le_div₀ (by norm_num) hx2 (mul_pos hα_pos hlog2_pos)
        (mul_le_mul_of_nonneg_left hL_ge hα_pos.le)
    have h2 : 2 / (α * Real.log 2) = 64 / ((Real.log 2) ^ 2 * cHi ^ 2) := by
      dsimp only [α]; field_simp [hlog2_pos.ne', hcHi.ne']; ring
    linarith
  have hlam₀_ge : rMax * lamLowerFactorConst cHi ≤ lam₀ := by
    rw [lamLowerFactorConst_def, mul_one_div]
    exact div_le_div_of_nonneg_left hrMax.le
      (Real.log_pos ((one_lt_div hu_pos).mpr hu_lt))
      (Real.log_le_log (div_pos hx_pos hu_pos) hratio_le)
  exact ⟨le_trans hlam₀_ge hlam₀_le_star, hhi⟩

/-- Step-2.1 dual variable bounds for `hardDivParams` (`eq: lambda star lower and upper bound`):
any dual maximizer `lamStar ∈ [0, rMax / ρ]` for a `K`-subset `S ⊆ [4K]` lies in
`[rMax * lamLowerFactorConst cHi, rMax / (cLo * log 2)]`. -/
theorem hardDiv_constDual_opt_bounds {N K : ℕ} (hK : 0 < K)
    {rMax eps ρ cLo cHi lamStar : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hρ_lo : cLo * Real.log 2 ≤ ρ) (hρ_hi : ρ ≤ (1 - cHi) * Real.log 2)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps) (heps1 : (K : ℝ) * eps ≤ 1)
    {S_star S : Finset (Fin N)} (hS_star_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    (hS_card : S.card = K) (hS_sub : ∀ i ∈ S, i.1 < 4 * K)
    (hlamStar : lamStar ∈ Set.Icc 0 (rMax / ρ))
    (hmax : ∀ lam ∈ Set.Icc 0 (rMax / ρ),
      constDualObj (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) ρ S lam ≤
        constDualObj (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) ρ S lamStar) :
    rMax * lamLowerFactorConst cHi ≤ lamStar ∧ lamStar ≤ rMax / (cLo * Real.log 2) := by
  let x : ℝ := 1 + ((S ∩ S_star).card : ℝ) * eps
  have hinter_le : ((S ∩ S_star).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (hS_card ▸ Finset.card_le_card Finset.inter_subset_left)
  have hx1 : 1 ≤ x := by
    dsimp only [x]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (S ∩ S_star).card) heps0]
  have hx2 : x ≤ 2 := by
    dsimp only [x]; linarith [mul_le_mul_of_nonneg_right hinter_le heps0]
  have hden : (2 : ℝ) + ((S ∩ S_star).card : ℝ) * eps = 1 + x := by dsimp only [x]; ring
  have heq : ∀ lam : ℝ,
      constDualObj (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) ρ S lam =
        scalarLogDualObj rMax (1 + x) ρ x lam := fun lam ↦ by
    rw [constDualObj_hardDiv_eq_scalarLogDualObj hK hS_star_sub hS_card hS_sub lam, hden]
  exact scalarConstDualObj_opt_bounds hcLo hcHi hρ_lo hρ_hi hrMax hx1 hx2 hlamStar
    fun lam hlam ↦ by simpa only [← heq] using hmax lam hlam

/-- Step-2.1 dual variable bounds for `hardUniParams`: any dual maximizer
`lamStar ∈ [0, rMax / ρ]` for a `K`-subset `S` lies in
`[rMax * lamLowerFactorConst cHi, rMax / (cLo * log 2)]`. -/
theorem hardUni_constDual_opt_bounds {N K : ℕ} (hK : 0 < K)
    {rMax eps' ρ cLo cHi lamStar : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hρ_lo : cLo * Real.log 2 ≤ ρ) (hρ_hi : ρ ≤ (1 - cHi) * Real.log 2)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps') (heps1 : (K : ℝ) * eps' ≤ 1)
    {S_star S : Finset (Fin N)} (hS_card : S.card = K)
    (hlamStar : lamStar ∈ Set.Icc 0 (rMax / ρ))
    (hmax : ∀ lam ∈ Set.Icc 0 (rMax / ρ),
      constDualObj (hardUniRev N rMax) (hardUniAttr N K eps' S_star) ρ S lam ≤
        constDualObj (hardUniRev N rMax) (hardUniAttr N K eps' S_star) ρ S lamStar) :
    rMax * lamLowerFactorConst cHi ≤ lamStar ∧ lamStar ≤ rMax / (cLo * Real.log 2) := by
  let x : ℝ := 1 + ((S ∩ S_star).card : ℝ) * eps'
  have hinter_le : ((S ∩ S_star).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (hS_card ▸ Finset.card_le_card Finset.inter_subset_left)
  have hx1 : 1 ≤ x := by
    dsimp only [x]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (S ∩ S_star).card) heps0]
  have hx2 : x ≤ 2 := by
    dsimp only [x]; linarith [mul_le_mul_of_nonneg_right hinter_le heps0]
  have hden : (2 : ℝ) + ((S ∩ S_star).card : ℝ) * eps' = 1 + x := by dsimp only [x]; ring
  have heq : ∀ lam : ℝ,
      constDualObj (hardUniRev N rMax) (hardUniAttr N K eps' S_star) ρ S lam =
        scalarLogDualObj rMax (1 + x) ρ x lam := fun lam ↦ by
    rw [constDualObj_hardUni_eq_scalarLogDualObj hK hS_card lam, hden]
  exact scalarConstDualObj_opt_bounds hcLo hcHi hρ_lo hρ_hi hrMax hx1 hx2 hlamStar
    fun lam hlam ↦ by simpa only [← heq] using hmax lam hlam

end Step21Analytic

section SuboptSymmetricDiff

private lemma scalar_subOpt_ge_diff {rMax ρ cLo cHi x x_star lamStar : ℝ}
    (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hrMax : 0 < rMax)
    (hx1 : 1 ≤ x) (hxx : x ≤ x_star) (hx2 : x_star ≤ 2)
    (hlam_lo : rMax * lamLowerFactorConst cHi ≤ lamStar)
    (hlam_hi : lamStar ≤ rMax / (cLo * Real.log 2)) :
    ((x_star - x) / 9) * (rMax * lamLowerFactorConst cHi) *
        (1 - Real.exp (-cLo * Real.log 2)) ≤
      scalarLogDualObj rMax (1 + x_star) ρ x_star lamStar -
        scalarLogDualObj rMax (1 + x) ρ x lamStar := by
  have hlam_pos : 0 < lamStar :=
    lt_of_lt_of_le (mul_pos hrMax (lamLowerFactorConst_pos hcHi)) hlam_lo
  set e := Real.exp (-rMax / lamStar)
  have he_le1 : e ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrMax.le) hlam_pos.le)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcLo_pos : 0 < cLo * Real.log 2 := mul_pos hcLo hlog2_pos
  have he_le_cLo : e ≤ Real.exp (-cLo * Real.log 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : cLo * Real.log 2 ≤ rMax / lamStar := by
      rw [le_div_iff₀ hlam_pos]
      have hmul := mul_le_mul_of_nonneg_right hlam_hi hcLo_pos.le
      rw [div_mul_cancel₀ rMax hcLo_pos.ne'] at hmul
      linarith
    rw [neg_div]; linarith
  have hx_pos : 0 < x := by linarith
  have hxs_pos : 0 < x_star := by linarith
  have h1x_pos : 0 < 1 + x := by linarith
  have h1xs_pos : 0 < 1 + x_star := by linarith
  have h1xe_pos : 0 < 1 + x * e := by positivity
  have h1xse_pos : 0 < 1 + x_star * e := by positivity
  have hdiff_eq : scalarLogDualObj rMax (1 + x_star) ρ x_star lamStar -
      scalarLogDualObj rMax (1 + x) ρ x lamStar =
      -lamStar * Real.log (((1 + x_star * e) * (1 + x)) / ((1 + x_star) * (1 + x * e))) := by
    rw [scalarLogDualObj_def, scalarLogDualObj_def]
    have hlog_sub : Real.log ((1 + x_star * e) / (1 + x_star)) -
        Real.log ((1 + x * e) / (1 + x)) =
        Real.log (((1 + x_star * e) * (1 + x)) / ((1 + x_star) * (1 + x * e))) := by
      rw [← Real.log_div (div_pos h1xse_pos h1xs_pos).ne' (div_pos h1xe_pos h1x_pos).ne']
      congr 1; field_simp [h1xs_pos.ne', h1xe_pos.ne', h1x_pos.ne']
    calc -lamStar * Real.log ((1 + x_star * e) / (1 + x_star)) - lamStar * ρ -
          (-lamStar * Real.log ((1 + x * e) / (1 + x)) - lamStar * ρ)
        = -lamStar * (Real.log ((1 + x_star * e) / (1 + x_star)) -
            Real.log ((1 + x * e) / (1 + x))) := by ring
      _ = _ := by rw [hlog_sub]
  have hlog_le := Real.log_le_sub_one_of_pos
    (div_pos (mul_pos h1xse_pos h1x_pos) (mul_pos h1xs_pos h1xe_pos))
  have hstep1 : lamStar * (1 - ((1 + x_star * e) * (1 + x)) / ((1 + x_star) * (1 + x * e))) ≤
      scalarLogDualObj rMax (1 + x_star) ρ x_star lamStar -
        scalarLogDualObj rMax (1 + x) ρ x lamStar := by
    rw [hdiff_eq]; linarith [mul_le_mul_of_nonneg_left hlog_le hlam_pos.le]
  have hfrac_id : 1 - ((1 + x_star * e) * (1 + x)) / ((1 + x_star) * (1 + x * e)) =
      (1 - e) * (x_star - x) / ((1 + x_star) * (1 + x * e)) := by
    rw [one_sub_div (mul_pos h1xs_pos h1xe_pos).ne']; congr 1; ring
  have hden_le : (1 + x_star) * (1 + x * e) ≤ 9 := by
    have h1xe_le : 1 + x * e ≤ 3 := by nlinarith
    have h1xs_le : 1 + x_star ≤ 3 := by linarith
    nlinarith
  have h1e_nn : 0 ≤ 1 - Real.exp (-cLo * Real.log 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hnum_le :
      (rMax * lamLowerFactorConst cHi) * ((1 - Real.exp (-cLo * Real.log 2)) * (x_star - x)) ≤
        lamStar * ((1 - e) * (x_star - x)) :=
    mul_le_mul hlam_lo (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hxx))
      (mul_nonneg h1e_nn (sub_nonneg.mpr hxx)) hlam_pos.le
  have hfrac_le :
      ((1 - e) * (x_star - x)) / 9 ≤ ((1 - e) * (x_star - x)) / ((1 + x_star) * (1 + x * e)) :=
    div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr he_le1) (sub_nonneg.mpr hxx))
      (mul_pos h1xs_pos h1xe_pos) hden_le
  have hfinal :
      ((x_star - x) / 9) * (rMax * lamLowerFactorConst cHi) * (1 - Real.exp (-cLo * Real.log 2)) ≤
        lamStar * (((1 - e) * (x_star - x)) / ((1 + x_star) * (1 + x * e))) := by
    calc ((x_star - x) / 9) * (rMax * lamLowerFactorConst cHi) *
          (1 - Real.exp (-cLo * Real.log 2))
        = (rMax * lamLowerFactorConst cHi) *
            ((1 - Real.exp (-cLo * Real.log 2)) * (x_star - x)) / 9 := by ring
      _ ≤ (lamStar * ((1 - e) * (x_star - x))) / 9 := by linarith
      _ = lamStar * (((1 - e) * (x_star - x)) / 9) := by ring
      _ ≤ lamStar * (((1 - e) * (x_star - x)) / ((1 + x_star) * (1 + x * e))) :=
          mul_le_mul_of_nonneg_left hfrac_le hlam_pos.le
  rw [hfrac_id] at hstep1
  exact le_trans hfinal hstep1

private lemma inter_sub_symmDiff_eq {N K : ℕ} {S_star S : Finset (Fin N)}
    (hS_star : S_star.card = K) (hS : S.card = K) :
    ((K : ℝ) - ((S ∩ S_star).card : ℝ)) = (symmDiffCard S_star S : ℝ) / 2 := by
  have hsymm := symmDiffCard_eq_add_sub_two_mul_inter S_star S
  rw [Finset.inter_comm, hS_star, hS] at hsymm
  have hreal : (symmDiffCard S_star S : ℝ) + 2 * ((S ∩ S_star).card : ℝ) =
      (K : ℝ) + (K : ℝ) := by exact_mod_cast hsymm
  linarith

private lemma symmDiffCard_le_of_inter_eq {N K : ℕ} {S_star S S_tilde : Finset (Fin N)}
    (hS : S.card ≤ K) (hT : S_tilde.card = K) (hinter : S_tilde ∩ S_star = S ∩ S_star) :
    symmDiffCard S_star S ≤ symmDiffCard S_star S_tilde := by
  have h1 := symmDiffCard_eq_add_sub_two_mul_inter S_star S
  have h2 := symmDiffCard_eq_add_sub_two_mul_inter S_star S_tilde
  rw [Finset.inter_comm S_star S, ← hinter, Finset.inter_comm S_tilde S_star] at h1
  omega

private lemma subOpt_const_ge_symmDiff_core {N K : ℕ} {r v : Fin N → ℝ}
    {rMax eps ρ cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hρ_lo : cLo * Real.log 2 ≤ ρ) (hrMax : 0 < rMax) (heps0 : 0 ≤ eps)
    (heps1 : (K : ℝ) * eps ≤ 1) (hr : ∀ i, 0 ≤ r i) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {S_star S : Finset (Fin N)} (hS_star_card : S_star.card = K) (hS_card : S.card = K)
    (hopt : IsOptAssortment (constRobustRevenue r v hv ρ) K S_star)
    (heq_S : ∀ lam : ℝ, constDualObj r v ρ S lam =
      scalarLogDualObj rMax (2 + ((S ∩ S_star).card : ℝ) * eps) ρ
        (1 + ((S ∩ S_star).card : ℝ) * eps) lam)
    (heq_star : ∀ lam : ℝ, constDualObj r v ρ S_star lam =
      scalarLogDualObj rMax (2 + (K : ℝ) * eps) ρ (1 + (K : ℝ) * eps) lam)
    (hbounds : ∀ lamStar ∈ Set.Icc 0 (rMax / ρ),
      (∀ lam ∈ Set.Icc 0 (rMax / ρ), constDualObj r v ρ S lam ≤ constDualObj r v ρ S lamStar) →
      rMax * lamLowerFactorConst cHi ≤ lamStar ∧ lamStar ≤ rMax / (cLo * Real.log 2)) :
    (eps / 18) * (rMax * lamLowerFactorConst cHi) * (1 - Real.exp (-cLo * Real.log 2)) *
        (symmDiffCard S_star S : ℝ) ≤
      subOpt (constRobustRevenue r v hv ρ) K S := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (mul_pos hcLo (Real.log_pos (by norm_num))) hρ_lo
  rw [subOpt_eq_sub hopt]
  obtain ⟨lamStar, hlamStar, hlam_eq⟩ :=
    exists_mem_Icc_constDualObj_eq hr hrMax.le hrm hv hρ_pos S
  obtain ⟨hlam_lo, hlam_hi⟩ := hbounds lamStar hlamStar fun lam hlam ↦ by
    rw [hlam_eq]; exact constDualObj_le_constRobustRevenue hr hv hρ_pos.le hlam.1 S
  have hstar_ge := constDualObj_le_constRobustRevenue hr hv hρ_pos.le hlamStar.1 S_star
  let x : ℝ := 1 + ((S ∩ S_star).card : ℝ) * eps
  let x_star : ℝ := 1 + (K : ℝ) * eps
  have hinter_le : ((S ∩ S_star).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (hS_card ▸ Finset.card_le_card Finset.inter_subset_left)
  have hx1 : 1 ≤ x := by
    dsimp only [x]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (S ∩ S_star).card) heps0]
  have hxx : x ≤ x_star := by
    dsimp only [x, x_star]; linarith [mul_le_mul_of_nonneg_right hinter_le heps0]
  have hx2 : x_star ≤ 2 := by dsimp only [x_star]; linarith
  have hgap := scalar_subOpt_ge_diff (ρ := ρ) hcLo hcHi hrMax hx1 hxx hx2 hlam_lo hlam_hi
  have hx_diff : (x_star - x) / 9 = (eps / 18) * (symmDiffCard S_star S : ℝ) := by
    have hdiff : x_star - x = ((K : ℝ) - ((S ∩ S_star).card : ℝ)) * eps := by
      dsimp only [x, x_star]; ring
    rw [hdiff, inter_sub_symmDiff_eq hS_star_card hS_card]; ring
  have h2S : (2 : ℝ) + ((S ∩ S_star).card : ℝ) * eps = 1 + x := by dsimp only [x]; ring
  have h2star : (2 : ℝ) + (K : ℝ) * eps = 1 + x_star := by dsimp only [x_star]; ring
  rw [hx_diff, ← h2S, ← h2star, ← heq_S lamStar, ← heq_star lamStar, hlam_eq] at hgap
  linarith

private lemma subOpt_ge_of_tilde {N K : ℕ} {obj : Finset (Fin N) → ℝ}
    {eps rMax cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hrMax : 0 < rMax)
    (heps0 : 0 ≤ eps) {S_star S S_tilde : Finset (Fin N)}
    (hS : S.card ≤ K) (hT : S_tilde.card = K) (hinter : S_tilde ∩ S_star = S ∩ S_star)
    (hrev_le : obj S ≤ obj S_tilde)
    (hsub_ge : (eps / 18) * (rMax * lamLowerFactorConst cHi) *
        (1 - Real.exp (-cLo * Real.log 2)) * (symmDiffCard S_star S_tilde : ℝ) ≤
      subOpt obj K S_tilde) :
    (eps / 18) * (rMax * lamLowerFactorConst cHi) * (1 - Real.exp (-cLo * Real.log 2)) *
        (symmDiffCard S_star S : ℝ) ≤
      subOpt obj K S := by
  have h1e_nn : 0 ≤ 1 - Real.exp (-cLo * Real.log 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by linarith [mul_pos hcLo (Real.log_pos (by norm_num : (1 : ℝ) < 2))]))
  have hcoeff_nn : 0 ≤ (eps / 18) * (rMax * lamLowerFactorConst cHi) *
      (1 - Real.exp (-cLo * Real.log 2)) :=
    mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg hrMax.le (lamLowerFactorConst_pos hcHi).le)) h1e_nn
  have hmono_symm := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (symmDiffCard_le_of_inter_eq hS hT hinter) :
      (symmDiffCard S_star S : ℝ) ≤ (symmDiffCard S_star S_tilde : ℝ)) hcoeff_nn
  have hsub_le : subOpt obj K S_tilde ≤ subOpt obj K S := by rw [subOpt_def, subOpt_def]; linarith
  exact le_trans hmono_symm (le_trans hsub_ge hsub_le)

/-- Symmetric-difference suboptimality lower bound for `hardDivParams` (`eq:_proof_lower_bound_1`)
on `K`-subsets `S ⊆ [4K]`. -/
theorem subOpt_hardDiv_ge_symmDiff {N K : ℕ} (hK : 0 < K)
    {rMax eps ρ cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hρ_lo : cLo * Real.log 2 ≤ ρ) (hρ_hi : ρ ≤ (1 - cHi) * Real.log 2)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps) (heps1 : (K : ℝ) * eps ≤ 1)
    {S_star S : Finset (Fin N)} (hS_star_card : S_star.card = K)
    (hS_star_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    (hS_card : S.card = K) (hS_sub : ∀ i ∈ S, i.1 < 4 * K)
    {hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i} :
    (eps / 18) * (rMax * lamLowerFactorConst cHi) * (1 - Real.exp (-cLo * Real.log 2)) *
        (symmDiffCard S_star S : ℝ) ≤
      subOpt
        (constRobustRevenue (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) hv ρ)
        K S := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (mul_pos hcLo (Real.log_pos (by norm_num))) hρ_lo
  refine subOpt_const_ge_symmDiff_core hcLo hcHi hρ_lo hrMax heps0 heps1
    (fun i ↦ hardDivRev_nonneg hrMax.le S_star i) (fun i ↦ hardDivRev_le hrMax.le S_star i)
    hv hS_star_card hS_card
    (isOptAssortment_hardDiv hK hrMax.le heps0 hρ_pos.le hS_star_card hS_star_sub)
    (fun lam ↦ constDualObj_hardDiv_eq_scalarLogDualObj hK hS_star_sub hS_card hS_sub lam)
    (fun lam ↦ by
      rw [constDualObj_hardDiv_eq_scalarLogDualObj hK hS_star_sub hS_star_card hS_star_sub lam,
        Finset.inter_self, hS_star_card])
    (fun lamStar hlamStar hmax ↦ hardDiv_constDual_opt_bounds hK hcLo hcHi hρ_lo hρ_hi hrMax
      heps0 heps1 hS_star_sub hS_card hS_sub hlamStar hmax)

/-- Symmetric-difference suboptimality lower bound for `hardDivParams` extended to any
assortment `S` with `|S| ≤ K` via `S_tilde`. -/
theorem subOpt_hardDiv_ge_symmDiff_of_card_le {N K : ℕ} (hK : 0 < K) (hN : 4 * K ≤ N)
    {rMax eps ρ cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hρ_lo : cLo * Real.log 2 ≤ ρ) (hρ_hi : ρ ≤ (1 - cHi) * Real.log 2)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps) (heps1 : (K : ℝ) * eps ≤ 1)
    {S_star S : Finset (Fin N)} (hS_star_card : S_star.card = K)
    (hS_star_sub : ∀ i ∈ S_star, i.1 < 4 * K) (hS : S.card ≤ K)
    {hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i} :
    (eps / 18) * (rMax * lamLowerFactorConst cHi) * (1 - Real.exp (-cLo * Real.log 2)) *
        (symmDiffCard S_star S : ℝ) ≤
      subOpt
        (constRobustRevenue (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) hv ρ)
        K S := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (mul_pos hcLo (Real.log_pos (by norm_num))) hρ_lo
  obtain ⟨S_tilde, hT_card, hT_sub, hT_inter, hrev_le⟩ :=
    constRobustRevenue_hardDiv_le_tilde hK hN hrMax.le heps0 hρ_pos.le hS_star_card hS_star_sub hS
  exact subOpt_ge_of_tilde hcLo hcHi hrMax heps0 hS hT_card hT_inter hrev_le
    (subOpt_hardDiv_ge_symmDiff hK hcLo hcHi hρ_lo hρ_hi hrMax heps0 heps1 hS_star_card
      hS_star_sub hT_card hT_sub (hv := hv))

/-- Symmetric-difference suboptimality lower bound for `hardUniParams` (`eq:_proof_lower_bound_3`)
on `K`-subsets `S`. -/
theorem subOpt_hardUni_ge_symmDiff {N K : ℕ} (hK : 0 < K)
    {rMax eps' ρ cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hρ_lo : cLo * Real.log 2 ≤ ρ) (hρ_hi : ρ ≤ (1 - cHi) * Real.log 2)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps') (heps1 : (K : ℝ) * eps' ≤ 1)
    {S_star S : Finset (Fin N)} (hS_star_card : S_star.card = K) (hS_card : S.card = K)
    {hv : ∀ i, 0 ≤ hardUniAttr N K eps' S_star i} :
    (eps' / 18) * (rMax * lamLowerFactorConst cHi) * (1 - Real.exp (-cLo * Real.log 2)) *
        (symmDiffCard S_star S : ℝ) ≤
      subOpt
        (constRobustRevenue (hardUniRev N rMax) (hardUniAttr N K eps' S_star) hv ρ)
        K S := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (mul_pos hcLo (Real.log_pos (by norm_num))) hρ_lo
  refine subOpt_const_ge_symmDiff_core hcLo hcHi hρ_lo hrMax heps0 heps1
    (fun i ↦ by rw [hardUniRev_def]; exact hrMax.le) (fun i ↦ by rw [hardUniRev_def])
    hv hS_star_card hS_card
    (isOptAssortment_hardUni hrMax.le heps0 hρ_pos.le hS_star_card)
    (fun lam ↦ constDualObj_hardUni_eq_scalarLogDualObj hK hS_card lam)
    (fun lam ↦ by
      rw [constDualObj_hardUni_eq_scalarLogDualObj hK hS_star_card lam,
        Finset.inter_self, hS_star_card])
    (fun lamStar hlamStar hmax ↦ hardUni_constDual_opt_bounds hK hcLo hcHi hρ_lo hρ_hi hrMax
      heps0 heps1 hS_card hlamStar hmax)

/-- Symmetric-difference suboptimality lower bound for `hardUniParams` extended to any
assortment `S` with `|S| ≤ K` via `S_tilde`. -/
theorem subOpt_hardUni_ge_symmDiff_of_card_le {N K : ℕ} (hK : 0 < K) (hN : 4 * K ≤ N)
    {rMax eps' ρ cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hρ_lo : cLo * Real.log 2 ≤ ρ) (hρ_hi : ρ ≤ (1 - cHi) * Real.log 2)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps') (heps1 : (K : ℝ) * eps' ≤ 1)
    {S_star S : Finset (Fin N)} (hS_star_card : S_star.card = K)
    (hS_star_sub : ∀ i ∈ S_star, i.1 < 4 * K) (hS : S.card ≤ K)
    {hv : ∀ i, 0 ≤ hardUniAttr N K eps' S_star i} :
    (eps' / 18) * (rMax * lamLowerFactorConst cHi) * (1 - Real.exp (-cLo * Real.log 2)) *
        (symmDiffCard S_star S : ℝ) ≤
      subOpt
        (constRobustRevenue (hardUniRev N rMax) (hardUniAttr N K eps' S_star) hv ρ)
        K S := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (mul_pos hcLo (Real.log_pos (by norm_num))) hρ_lo
  obtain ⟨S_tilde, hT_card, _, hT_inter, hrev_le⟩ :=
    constRobustRevenue_hardUni_le_tilde hK hN hrMax.le hρ_pos.le hS_star_card hS_star_sub hS
  exact subOpt_ge_of_tilde hcLo hcHi hrMax heps0 hS hT_card hT_inter hrev_le
    (subOpt_hardUni_ge_symmDiff hK hcLo hcHi hρ_lo hρ_hi hrMax heps0 heps1 hS_star_card hT_card
      (hv := hv))

end SuboptSymmetricDiff

section LowerBoundsConstMain

/-- Minimum assortment cardinality threshold `C₀ = max 1 packingMinK` for Theorem 2. -/
noncomputable def constLowerBoundMinK : ℕ :=
  max 1 packingMinK

lemma constLowerBoundMinK_def : constLowerBoundMinK = max 1 packingMinK := by rfl

lemma one_le_constLowerBoundMinK : 1 ≤ constLowerBoundMinK := by
  rw [constLowerBoundMinK_def]; exact le_max_left _ _

lemma packingMinK_le_constLowerBoundMinK : packingMinK ≤ constLowerBoundMinK := by
  rw [constLowerBoundMinK_def]; exact le_max_right _ _

/-- Universal positive lower-bound constant for Theorem 2 (`thm:_lower_bound_1`):
`cLB cLo cHi = (1 / 2304) * √(packingConst / 5) * (1 - 2 ^ (-cLo)) * lamLowerFactorConst cHi`. -/
noncomputable def cLB (cLo cHi : ℝ) : ℝ :=
  (1 / 2304 : ℝ) * Real.sqrt (packingConst / 5) * (1 - Real.exp (-cLo * Real.log 2)) *
    lamLowerFactorConst cHi

lemma cLB_def (cLo cHi : ℝ) :
    cLB cLo cHi = (1 / 2304 : ℝ) * Real.sqrt (packingConst / 5) *
      (1 - Real.exp (-cLo * Real.log 2)) * lamLowerFactorConst cHi := by rfl

lemma cLB_pos {cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi) :
    0 < cLB cLo cHi := by
  have hexp_lt : Real.exp (-cLo * Real.log 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  have h1e_pos : 0 < 1 - Real.exp (-cLo * Real.log 2) := by linarith
  rw [cLB_def]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos packingConst_pos
    (by norm_num)))) h1e_pos) (lamLowerFactorConst_pos hcHi)

private lemma minimax_ciInf_ciSup_ge {N : ℕ} {X : Type*} (ℱ : Finset (Finset (Fin N)))
    (hℱ : ℱ.Nonempty) (feasible : (X → Finset (Fin N)) → Prop) (hempty : feasible fun _ ↦ ∅)
    (risk : (X → Finset (Fin N)) → Finset (Fin N) → ℝ)
    (hrisk_nn : ∀ π, feasible π → ∀ S_star ∈ ℱ, 0 ≤ risk π S_star)
    {B : ℝ} (hbound : ∀ π, feasible π → ∃ S_star ∈ ℱ, B ≤ risk π S_star) :
    B ≤ ⨅ π : {π : X → Finset (Fin N) // feasible π},
      ⨆ S_star : ↥ℱ, risk π.1 S_star.1 := by
  let _ : Nonempty {π : X → Finset (Fin N) // feasible π} := ⟨⟨fun _ ↦ ∅, hempty⟩⟩
  have hbdd_below : BddBelow (Set.range fun π : {π : X → Finset (Fin N) // feasible π} ↦
      ⨆ S_star : ↥ℱ, risk π.1 S_star.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨π, rfl⟩
    obtain ⟨S₀, hS₀⟩ := hℱ
    have hbdd : BddAbove (Set.range fun S_star : ↥ℱ ↦ risk π.1 S_star.1) :=
      (Set.finite_range _).bddAbove
    exact le_trans (hrisk_nn π.1 π.2 S₀ hS₀) (le_ciSup hbdd ⟨S₀, hS₀⟩)
  refine le_ciInf fun π ↦ ?_
  have hbdd : BddAbove (Set.range fun S_star : ↥ℱ ↦ risk π.1 S_star.1) :=
    (Set.finite_range _).bddAbove
  obtain ⟨S_star, hS_mem, hS_ge⟩ := hbound π.1 π.2
  exact le_trans hS_ge (le_ciSup hbdd ⟨S_star, hS_mem⟩)

private lemma thm_lower_bound_1_expected_core {N K nMin : ℕ}
    (hn_pos : 0 < nMin) (ℱ : Finset (Finset (Fin N)))
    (S_seq : Fin (4 * K * nMin) → Finset (Fin N))
    (attr : Finset (Fin N) → Fin N → ℝ) (hattr_nn : ∀ S_star i, 0 ≤ attr S_star i)
    (rev : Finset (Fin N) → Fin N → ℝ) (ρ : ℝ)
    {eps rMax cLo cHi rate : ℝ} (heps_pos : 0 < eps) (hrMax : 0 < rMax)
    (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N))
    (hπ : ∀ D, (π D).card ≤ K)
    (hminimax : ∃ S_star ∈ ℱ, (1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * rate /
        (eps * Real.sqrt (nMin : ℝ)) ≤
      ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
        (datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
          (symmDiffCard S_star (π D) : ℝ))
    (hsub_pt : ∀ S_star ∈ ℱ, ∀ S : Finset (Fin N), S.card ≤ K →
      (eps / 18) * (rMax * lamLowerFactorConst cHi) * (1 - Real.exp (-cLo * Real.log 2)) *
          (symmDiffCard S_star S : ℝ) ≤
        subOpt (constRobustRevenue (rev S_star) (attr S_star) (hattr_nn S_star) ρ) K S) :
    ∃ S_star ∈ ℱ,
      cLB cLo cHi * rMax * rate / Real.sqrt (nMin : ℝ) ≤
        ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
          (datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
            subOpt (constRobustRevenue (rev S_star) (attr S_star) (hattr_nn S_star) ρ) K
              (π D) := by
  obtain ⟨S_star, hS_mem, hS_symm⟩ := hminimax
  refine ⟨S_star, hS_mem, ?_⟩
  let A : ℝ := (eps / 18) * (rMax * lamLowerFactorConst cHi) *
    (1 - Real.exp (-cLo * Real.log 2))
  have h1e_nn : 0 ≤ 1 - Real.exp (-cLo * Real.log 2) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by linarith [mul_pos hcLo (Real.log_pos (by norm_num : (1 : ℝ) < 2))]))
  have hA_nn : 0 ≤ A :=
    mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg hrMax.le (lamLowerFactorConst_pos hcHi).le)) h1e_nn
  have hsum_le : A * ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
      (datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
        (symmDiffCard S_star (π D) : ℝ) ≤
      ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
        (datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
          subOpt (constRobustRevenue (rev S_star) (attr S_star) (hattr_nn S_star) ρ)
            K (π D) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D _ ↦ ?_
    calc A * ((datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
          (symmDiffCard S_star (π D) : ℝ))
        = (datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
            (A * (symmDiffCard S_star (π D) : ℝ)) := by ring
      _ ≤ (datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
            subOpt (constRobustRevenue (rev S_star) (attr S_star) (hattr_nn S_star) ρ)
              K (π D) :=
          mul_le_mul_of_nonneg_left (hsub_pt S_star hS_mem (π D) (hπ D)) ENNReal.toReal_nonneg
  have hsq_pos : 0 < Real.sqrt (nMin : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hconst_eq : cLB cLo cHi * rMax * rate / Real.sqrt (nMin : ℝ) =
      A * ((1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * rate /
        (eps * Real.sqrt (nMin : ℝ))) := by
    rw [cLB_def]; dsimp only [A]; field_simp [heps_pos.ne', hsq_pos.ne']; ring
  rw [hconst_eq]
  exact le_trans (mul_le_mul_of_nonneg_left hS_symm hA_nn) hsum_le

/-- **Theorem 2 (Non-uniform revenue minimax lower bound for Example 1, `thm:_lower_bound_1`)**:
for `K ≥ constLowerBoundMinK`, `5 * K ≤ N`, `K ^ 2 ≤ nMin`, `rMax > 0`, and
`cLo * log 2 ≤ ρ ≤ (1 - cHi) * log 2`, there exist an offline dataset `S_seq` of `K`-sized
assortments and a nonempty packing family `ℱ` of `K`-subsets of `[4K]` (with optimal robust
assortments `S_star` and `obsCount S_seq i = nMin` for all `i ∈ S_star`) such that every
cardinality-feasible estimator incurs expected suboptimality at least
`cLB cLo cHi * rMax * K / √nMin` on some instance in `ℱ`. -/
theorem thm_lower_bound_1_nonuniform {N K nMin : ℕ}
    (hK : constLowerBoundMinK ≤ K) (hN : 5 * K ≤ N) (hn : K ^ 2 ≤ nMin)
    {rMax ρ cLo cHi : ℝ} (hrMax : 0 < rMax) (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hρ_lo : cLo * Real.log 2 ≤ ρ) (hρ_hi : ρ ≤ (1 - cHi) * Real.log 2) :
    ∃ (S_seq : Fin (4 * K * nMin) → Finset (Fin N))
      (ℱ : Finset (Finset (Fin N))) (eps : ℝ) (heps : 0 < eps),
      (∀ k, (S_seq k).card = K) ∧
      ℱ.Nonempty ∧
      (∀ S_star ∈ ℱ,
        S_star.card = K ∧
        (∀ i ∈ S_star, i.1 < 4 * K) ∧
        (∀ i ∈ S_star, obsCount S_seq i = nMin) ∧
        IsOptAssortment
          (constRobustRevenue (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star)
            (hardDivAttr_nonneg heps.le S_star) ρ)
          K S_star) ∧
      (∀ π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N),
        (∀ D, (π D).card ≤ K) →
        ∃ S_star ∈ ℱ,
          cLB cLo cHi * rMax * (K : ℝ) / Real.sqrt (nMin : ℝ) ≤
            ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
              (datasetMeasure (hardDivAttr N K eps S_star)
                  (hardDivAttr_nonneg heps.le S_star) S_seq {D}).toReal *
                subOpt
                  (constRobustRevenue (hardDivRev N K rMax S_star)
                    (hardDivAttr N K eps S_star) (hardDivAttr_nonneg heps.le S_star) ρ)
                  K (π D)) ∧
      cLB cLo cHi * rMax * (K : ℝ) / Real.sqrt (nMin : ℝ) ≤
        ⨅ π : {π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N) //
            ∀ D, (π D).card ≤ K},
          ⨆ S_star : ↥ℱ,
            ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
              (datasetMeasure (hardDivAttr N K eps S_star.1)
                  (hardDivAttr_nonneg heps.le S_star.1) S_seq {D}).toReal *
                subOpt
                  (constRobustRevenue (hardDivRev N K rMax S_star.1)
                    (hardDivAttr N K eps S_star.1) (hardDivAttr_nonneg heps.le S_star.1) ρ)
                  K (π.1 D) := by
  have hKpos : 0 < K := le_trans one_le_constLowerBoundMinK hK
  have hK_pack : packingMinK ≤ K := le_trans packingMinK_le_constLowerBoundMinK hK
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hn_pos : 0 < nMin := by omega
  have hn_real_pos : (0 : ℝ) < nMin := Nat.cast_pos.mpr hn_pos
  let eps : ℝ := Real.sqrt (packingConst / (80 * (nMin : ℝ)))
  have heps_pos : 0 < eps :=
    Real.sqrt_pos.mpr (div_pos packingConst_pos (mul_pos (by norm_num) hn_real_pos))
  have heps1 : (K : ℝ) * eps ≤ 1 := by
    have hK2_le : (K : ℝ) ^ 2 ≤ (nMin : ℝ) := by exact_mod_cast hn
    have hsq : ((K : ℝ) * eps) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg packingConst_pos.le (by positivity))]
      calc (K : ℝ) ^ 2 * (packingConst / (80 * (nMin : ℝ)))
          ≤ (nMin : ℝ) * ((1 / 4 : ℝ) / (80 * (nMin : ℝ))) :=
            mul_le_mul hK2_le (div_le_div_of_nonneg_right packingConst_le_quarter (by positivity))
              (div_nonneg packingConst_pos.le (by positivity)) (by positivity)
        _ = 1 / 320 := by field_simp [hn_real_pos.ne']; ring
        _ ≤ 1 ^ 2 := by norm_num
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) heps_pos.le]
  obtain ⟨ℱ, hcard, hsub, hsep, _, hlog⟩ :=
    exists_sparse_packing (N := N) (K := K) hKpos (by omega)
  have hℱ_ne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
  let S_seq := hardDatasetAssortments N K nMin hKpos hN hn_pos
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (mul_pos hcLo (Real.log_pos (by norm_num))) hρ_lo
  have hbound_all : ∀ π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N),
      (∀ D, (π D).card ≤ K) →
      ∃ S_star ∈ ℱ,
        cLB cLo cHi * rMax * (K : ℝ) / Real.sqrt (nMin : ℝ) ≤
          ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
            (datasetMeasure (hardDivAttr N K eps S_star)
                (hardDivAttr_nonneg heps_pos.le S_star) S_seq {D}).toReal *
              subOpt
                (constRobustRevenue (hardDivRev N K rMax S_star)
                  (hardDivAttr N K eps S_star) (hardDivAttr_nonneg heps_pos.le S_star) ρ)
                K (π D) := fun π hπ ↦
    thm_lower_bound_1_expected_core hn_pos ℱ S_seq (hardDivAttr N K eps)
      (hardDivAttr_nonneg heps_pos.le) (hardDivRev N K rMax) ρ heps_pos hrMax hcLo hcHi π hπ
      (minimax_symmDiff_nonuniform_of_packing hK_pack hN hn_pos hsub hsep hlog rfl π)
      (fun S_star hS_mem S hS ↦ subOpt_hardDiv_ge_symmDiff_of_card_le hKpos (by omega) hcLo hcHi
        hρ_lo hρ_hi hrMax heps_pos.le heps1 (hcard S_star hS_mem) (hsub S_star hS_mem) hS)
  refine ⟨S_seq, ℱ, eps, heps_pos,
    fun k ↦ card_hardDatasetAssortments N K nMin hKpos hN hn_pos k, hℱ_ne, ?_, hbound_all, ?_⟩
  · intro S_star hS_mem
    refine ⟨hcard S_star hS_mem, hsub S_star hS_mem,
      fun i hi ↦
        obsCount_hardDatasetAssortments N K nMin hKpos hN hn_pos (hsub S_star hS_mem i hi),
      isOptAssortment_hardDiv hKpos hrMax.le heps_pos.le hρ_pos.le (hcard S_star hS_mem)
        (hsub S_star hS_mem)⟩
  · refine minimax_ciInf_ciSup_ge ℱ hℱ_ne (fun π ↦ ∀ D, (π D).card ≤ K)
      (fun _ ↦ by simp) _ ?_ hbound_all
    exact fun π hπ S_star _ ↦ Finset.sum_nonneg fun D _ ↦
      mul_nonneg ENNReal.toReal_nonneg (subOpt_nonneg _ (hπ D))

/-- **Theorem 2 (Uniform revenue minimax lower bound for Example 1, `thm:_lower_bound_1`)**:
under the same parameter assumptions as `thm_lower_bound_1_nonuniform`, for uniform-revenue hard
instances `hardUniParams` (`∀ i, r i = rMax`), every cardinality-feasible estimator incurs
expected suboptimality at least `cLB cLo cHi * rMax * √K / √nMin` on some instance in `ℱ`. -/
theorem thm_lower_bound_1_uniform {N K nMin : ℕ}
    (hK : constLowerBoundMinK ≤ K) (hN : 5 * K ≤ N) (hn : K ^ 2 ≤ nMin)
    {rMax ρ cLo cHi : ℝ} (hrMax : 0 < rMax) (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hρ_lo : cLo * Real.log 2 ≤ ρ) (hρ_hi : ρ ≤ (1 - cHi) * Real.log 2) :
    ∃ (S_seq : Fin (4 * K * nMin) → Finset (Fin N))
      (ℱ : Finset (Finset (Fin N))) (eps' : ℝ) (heps : 0 < eps'),
      (∀ k, (S_seq k).card = K) ∧
      ℱ.Nonempty ∧
      (∀ i, hardUniRev N rMax i = rMax) ∧
      (∀ S_star ∈ ℱ,
        S_star.card = K ∧
        (∀ i ∈ S_star, i.1 < 4 * K) ∧
        (∀ i ∈ S_star, obsCount S_seq i = nMin) ∧
        IsOptAssortment
          (constRobustRevenue (hardUniRev N rMax) (hardUniAttr N K eps' S_star)
            (hardUniAttr_nonneg heps.le S_star) ρ)
          K S_star) ∧
      (∀ π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N),
        (∀ D, (π D).card ≤ K) →
        ∃ S_star ∈ ℱ,
          cLB cLo cHi * rMax * Real.sqrt (K : ℝ) / Real.sqrt (nMin : ℝ) ≤
            ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
              (datasetMeasure (hardUniAttr N K eps' S_star)
                  (hardUniAttr_nonneg heps.le S_star) S_seq {D}).toReal *
                subOpt
                  (constRobustRevenue (hardUniRev N rMax)
                    (hardUniAttr N K eps' S_star) (hardUniAttr_nonneg heps.le S_star) ρ)
                  K (π D)) ∧
      cLB cLo cHi * rMax * Real.sqrt (K : ℝ) / Real.sqrt (nMin : ℝ) ≤
        ⨅ π : {π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N) //
            ∀ D, (π D).card ≤ K},
          ⨆ S_star : ↥ℱ,
            ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
              (datasetMeasure (hardUniAttr N K eps' S_star.1)
                  (hardUniAttr_nonneg heps.le S_star.1) S_seq {D}).toReal *
                subOpt
                  (constRobustRevenue (hardUniRev N rMax)
                    (hardUniAttr N K eps' S_star.1) (hardUniAttr_nonneg heps.le S_star.1) ρ)
                  K (π.1 D) := by
  have hKpos : 0 < K := le_trans one_le_constLowerBoundMinK hK
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have hK_pack : packingMinK ≤ K := le_trans packingMinK_le_constLowerBoundMinK hK
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hn_pos : 0 < nMin := by omega
  have hn_real_pos : (0 : ℝ) < nMin := Nat.cast_pos.mpr hn_pos
  let eps' : ℝ := Real.sqrt (packingConst / (80 * (K : ℝ) * (nMin : ℝ)))
  have heps_pos : 0 < eps' :=
    Real.sqrt_pos.mpr (div_pos packingConst_pos (mul_pos (mul_pos (by norm_num) hK_real_pos)
      hn_real_pos))
  have heps1 : (K : ℝ) * eps' ≤ 1 := by
    have hK_le_n : (K : ℝ) ≤ (nMin : ℝ) := by
      exact_mod_cast le_trans (by nlinarith : K ≤ K ^ 2) hn
    have hsq : ((K : ℝ) * eps') ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg packingConst_pos.le (by positivity))]
      have hkn : (K : ℝ) ^ 2 * (packingConst / (80 * (K : ℝ) * (nMin : ℝ))) =
          ((K : ℝ) / (nMin : ℝ)) * (packingConst / 80) := by
        field_simp [hK_real_pos.ne', hn_real_pos.ne']
      rw [hkn]
      calc ((K : ℝ) / (nMin : ℝ)) * (packingConst / 80)
          ≤ 1 * ((1 / 4 : ℝ) / 80) :=
            mul_le_mul ((div_le_one hn_real_pos).mpr hK_le_n)
              (by linarith [packingConst_le_quarter])
              (div_nonneg packingConst_pos.le (by norm_num)) zero_le_one
        _ ≤ 1 ^ 2 := by norm_num
    nlinarith [mul_nonneg hK_real_pos.le heps_pos.le]
  obtain ⟨ℱ, hcard, hsub, hsep, _, hlog⟩ :=
    exists_sparse_packing (N := N) (K := K) hKpos (by omega)
  have hℱ_ne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
  let S_seq := hardDatasetAssortments N K nMin hKpos hN hn_pos
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (mul_pos hcLo (Real.log_pos (by norm_num))) hρ_lo
  have hbound_all : ∀ π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N),
      (∀ D, (π D).card ≤ K) →
      ∃ S_star ∈ ℱ,
        cLB cLo cHi * rMax * Real.sqrt (K : ℝ) / Real.sqrt (nMin : ℝ) ≤
          ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
            (datasetMeasure (hardUniAttr N K eps' S_star)
                (hardUniAttr_nonneg heps_pos.le S_star) S_seq {D}).toReal *
              subOpt
                (constRobustRevenue (hardUniRev N rMax)
                  (hardUniAttr N K eps' S_star) (hardUniAttr_nonneg heps_pos.le S_star) ρ)
                K (π D) := fun π hπ ↦
    thm_lower_bound_1_expected_core hn_pos ℱ S_seq (hardUniAttr N K eps')
      (hardUniAttr_nonneg heps_pos.le) (fun _ ↦ hardUniRev N rMax) ρ heps_pos hrMax hcLo hcHi
      π hπ (minimax_symmDiff_uniform_of_packing hK_pack hN hn_pos hsub hsep hlog rfl π)
      (fun S_star hS_mem S hS ↦ subOpt_hardUni_ge_symmDiff_of_card_le hKpos (by omega) hcLo hcHi
        hρ_lo hρ_hi hrMax heps_pos.le heps1 (hcard S_star hS_mem) (hsub S_star hS_mem) hS)
  refine ⟨S_seq, ℱ, eps', heps_pos,
    fun k ↦ card_hardDatasetAssortments N K nMin hKpos hN hn_pos k, hℱ_ne,
    fun i ↦ hardUniRev_def N rMax i, ?_, hbound_all, ?_⟩
  · intro S_star hS_mem
    refine ⟨hcard S_star hS_mem, hsub S_star hS_mem,
      fun i hi ↦
        obsCount_hardDatasetAssortments N K nMin hKpos hN hn_pos (hsub S_star hS_mem i hi),
      isOptAssortment_hardUni hrMax.le heps_pos.le hρ_pos.le (hcard S_star hS_mem)⟩
  · refine minimax_ciInf_ciSup_ge ℱ hℱ_ne (fun π ↦ ∀ D, (π D).card ≤ K)
      (fun _ ↦ by simp) _ ?_ hbound_all
    exact fun π hπ S_star _ ↦ Finset.sum_nonneg fun D _ ↦
      mul_nonneg ENNReal.toReal_nonneg (subOpt_nonneg _ (hπ D))

end LowerBoundsConstMain

end Papers.arxiv_2602_10696
