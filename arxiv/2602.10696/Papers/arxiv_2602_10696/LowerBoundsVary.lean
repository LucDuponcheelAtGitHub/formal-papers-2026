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

public import Papers.arxiv_2602_10696.LowerBoundsConst

/-!
# Minimax Suboptimality Lower Bounds for Varying Robust Set Size (Example 2)

This module formalizes the constant `v_tot` identities, `a†` bounds, optimal robust assortment
lemmas, `[4K]` reductions (`lem: aux 1`), Step-2.1 dual variable bounds, pointwise suboptimality
lower bounds, and Theorem 4 (`thm:_lower_bound_new_1`) for the varying robust set size model
(`varyingRobustRevenue`, Example 2) from Lu, Han, Zhong, Zhou, and Blanchet,
*Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`), proved under
standard Lean axioms (`tex/theory.tex` §5.2.2, `tex/appendix/proof_main_new.tex` App. C.3).
-/

public section

namespace Papers.arxiv_2602_10696

open scoped ENNReal BigOperators Topology
open MeasureTheory InformationTheory Filter

section VaryingVtotAndADagger

private lemma sum_filter_ite_const' {N : ℕ} (S : Finset (Fin N)) (p : Fin N → Prop)
    [DecidablePred p] (a b : ℝ) :
    ∑ i ∈ S, (if p i then a else b) =
      ((S.filter p).card : ℝ) * a + ((S.filter fun i ↦ ¬ p i).card : ℝ) * b := by
  rw [← Finset.sum_filter_add_sum_filter_not S p,
    Finset.sum_congr rfl fun i hi ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hi).2 h,
    Finset.sum_congr rfl fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hi).2,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

private lemma card_filter_lt_fourK_univ {N K : ℕ} (hN : 4 * K ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.1 < 4 * K).card = 4 * K := by
  let U : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < 4 * K
  have himg : U.image Fin.val = Finset.range (4 * K) := by
    ext m; simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm hN⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective U Fin.val_injective, himg, Finset.card_range]

private lemma card_filter_not_lt_fourK_univ {N K : ℕ} (hN : 4 * K ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card = N - 4 * K := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
    (fun i : Fin N ↦ i.1 < 4 * K) (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  rw [card_filter_lt_fourK_univ hN] at h; omega

private lemma hardDivAttr_split {N K : ℕ} {eps : ℝ} {S_star : Finset (Fin N)}
    (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K) (i : Fin N) :
    hardDivAttr N K eps S_star i =
      (if i.1 < 4 * K then 1 / (K : ℝ) else 1) + (if i ∈ S_star then eps else 0) := by
  rw [hardDivAttr_def]
  by_cases hi : i ∈ S_star
  · simp [hi, hS_sub i hi]
  · by_cases h4 : i.1 < 4 * K <;> simp [hi, h4]

private lemma hardUniAttr_split {N K : ℕ} {eps' : ℝ} (S_star : Finset (Fin N)) (i : Fin N) :
    hardUniAttr N K eps' S_star i = 1 / (K : ℝ) + (if i ∈ S_star then eps' else 0) := by
  rw [hardUniAttr_def]; by_cases hi : i ∈ S_star <;> simp [hi]

/-- Sum of attraction parameters on `S_star` for `hardDivAttr` (`1 + K * eps`). -/
lemma attrSum_hardDiv_star {N K : ℕ} (hK : 0 < K) (eps : ℝ) {S_star : Finset (Fin N)}
    (hS_card : S_star.card = K) :
    attrSum (hardDivAttr N K eps S_star) S_star = 1 + (K : ℝ) * eps := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [attrSum_def, Finset.sum_congr rfl fun i hi ↦ hardDivAttr_of_mem hi, Finset.sum_const,
    hS_card, nsmul_eq_mul]
  field_simp [hKpos.ne']

/-- Constant total attraction `vTot` across the non-uniform hard class (`theory.tex`, fn. 2). -/
lemma vTot_hardDiv {N K : ℕ} (hK : 0 < K) (hN : 4 * K ≤ N) (eps : ℝ)
    {S_star : Finset (Fin N)} (hS_card : S_star.card = K)
    (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K) :
    vTot (hardDivAttr N K eps S_star) = 4 + (K : ℝ) * eps + ((N - 4 * K : ℕ) : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [vTot_def, Finset.sum_congr rfl fun i _ ↦ hardDivAttr_split hS_sub i, Finset.sum_add_distrib,
    sum_filter_ite_const', card_filter_lt_fourK_univ hN, card_filter_not_lt_fourK_univ hN,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS_card, nsmul_eq_mul]
  push_cast; field_simp [hKpos.ne']; ring

/-- Sum of attraction parameters on `S_star` for `hardUniAttr` (`1 + K * eps'`). -/
lemma attrSum_hardUni_star {N K : ℕ} (hK : 0 < K) (eps' : ℝ) {S_star : Finset (Fin N)}
    (hS_card : S_star.card = K) :
    attrSum (hardUniAttr N K eps' S_star) S_star = 1 + (K : ℝ) * eps' := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [attrSum_def, Finset.sum_congr rfl fun i hi ↦ hardUniAttr_of_mem hi, Finset.sum_const,
    hS_card, nsmul_eq_mul]
  field_simp [hKpos.ne']

/-- Constant total attraction `vTot` across the uniform hard class (`theory.tex`, fn. 2). -/
lemma vTot_hardUni {N K : ℕ} (hK : 0 < K) (eps' : ℝ) {S_star : Finset (Fin N)}
    (hS_card : S_star.card = K) :
    vTot (hardUniAttr N K eps' S_star) = (K : ℝ) * eps' + (N : ℝ) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [vTot_def, Finset.sum_congr rfl fun i _ ↦ hardUniAttr_split S_star i, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, hS_card, nsmul_eq_mul]
  field_simp [hKpos.ne']; ring

/-- Bounds on `aDagger vTotVal ρ₀` and positivity of `ρ₀` implied by the logarithmic interval in
Theorem 4 (`theory.tex`, `eq: rho new`). -/
lemma aDagger_bounds_of_log_Icc {vTotVal ρ₀ cLo cHi : ℝ} (hvTot : 0 ≤ vTotVal)
    (hcLo : 0 < cLo) (hcLo_lt : cLo < 1 + vTotVal) (hcHi : 0 < cHi)
    (hρ_lo : Real.log ((1 + vTotVal) / (1 + vTotVal - cLo)) ≤ ρ₀)
    (hρ_hi : ρ₀ ≤ Real.log ((1 + vTotVal) / (cHi + vTotVal))) :
    cLo ≤ aDagger vTotVal ρ₀ ∧ aDagger vTotVal ρ₀ ≤ 1 - cHi ∧
      0 < ρ₀ ∧ aDagger vTotVal ρ₀ < 1 := by
  have h1v : 0 < 1 + vTotVal := by linarith
  have hden_lo : 0 < 1 + vTotVal - cLo := by linarith
  have hden_hi : 0 < cHi + vTotVal := by linarith
  have hρ₀_pos : 0 < ρ₀ :=
    lt_of_lt_of_le (Real.log_pos ((one_lt_div hden_lo).mpr (by linarith))) hρ_lo
  have hexp_le : Real.exp (-ρ₀) ≤ (1 + vTotVal - cLo) / (1 + vTotVal) := by
    calc Real.exp (-ρ₀) ≤ Real.exp (-Real.log ((1 + vTotVal) / (1 + vTotVal - cLo))) :=
          Real.exp_le_exp.mpr (neg_le_neg hρ_lo)
      _ = (1 + vTotVal - cLo) / (1 + vTotVal) := by
          rw [Real.exp_neg, Real.exp_log (div_pos h1v hden_lo), inv_div]
  have hexp_ge : (cHi + vTotVal) / (1 + vTotVal) ≤ Real.exp (-ρ₀) := by
    calc (cHi + vTotVal) / (1 + vTotVal)
        = Real.exp (-Real.log ((1 + vTotVal) / (cHi + vTotVal))) := by
          rw [Real.exp_neg, Real.exp_log (div_pos h1v hden_hi), inv_div]
      _ ≤ Real.exp (-ρ₀) := Real.exp_le_exp.mpr (neg_le_neg hρ_hi)
  have ha_lo : cLo ≤ aDagger vTotVal ρ₀ := by
    have h1 : cLo / (1 + vTotVal) ≤ 1 - Real.exp (-ρ₀) := by
      rw [show cLo / (1 + vTotVal) = 1 - (1 + vTotVal - cLo) / (1 + vTotVal) by
        field_simp [h1v.ne']; ring]; linarith
    have hmul := mul_le_mul_of_nonneg_right h1 h1v.le
    rwa [div_mul_cancel₀ cLo h1v.ne', ← aDagger_def] at hmul
  have ha_hi : aDagger vTotVal ρ₀ ≤ 1 - cHi := by
    have h1 : 1 - Real.exp (-ρ₀) ≤ (1 - cHi) / (1 + vTotVal) := by
      rw [show (1 - cHi) / (1 + vTotVal) = 1 - (cHi + vTotVal) / (1 + vTotVal) by
        field_simp [h1v.ne']; ring]; linarith
    have hmul := mul_le_mul_of_nonneg_right h1 h1v.le
    rwa [div_mul_cancel₀ (1 - cHi) h1v.ne', ← aDagger_def] at hmul
  exact ⟨ha_lo, ha_hi, hρ₀_pos, by linarith⟩

end VaryingVtotAndADagger

section VaryingHardInstanceReductions

private lemma totalAttr_hardDiv_split {N K : ℕ} {eps : ℝ}
    {S_star : Finset (Fin N)} (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K) (S : Finset (Fin N)) :
    totalAttr (hardDivAttr N K eps S_star) S =
      (1 + ((S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card : ℝ)) +
        (((S.filter fun i : Fin N ↦ i.1 < 4 * K).card : ℝ) / (K : ℝ) +
          ((S ∩ S_star).card : ℝ) * eps) := by
  rw [totalAttr_def, Finset.sum_congr rfl fun i _ ↦ hardDivAttr_split hS_sub i,
    Finset.sum_add_distrib, sum_filter_ite_const', Finset.sum_ite_mem, Finset.sum_const,
    nsmul_eq_mul]; ring

private lemma varyingDualObj_hardDiv_ratio_eq {N K : ℕ} {rMax eps vTotVal ρ₀ : ℝ}
    {S_star : Finset (Fin N)} (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    (hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i) (ha : aDagger vTotVal ρ₀ < 1)
    (S : Finset (Fin N)) (lam : ℝ) :
    let D : ℝ := 1 + ((S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card : ℝ)
    let W : ℝ := ((S.filter fun i : Fin N ↦ i.1 < 4 * K).card : ℝ) / (K : ℝ) +
      ((S ∩ S_star).card : ℝ) * eps
    varyingDualObj (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) vTotVal ρ₀ S lam =
      -lam * Real.log ((D + W * Real.exp (-rMax / lam)) / (D + W - aDagger vTotVal ρ₀)) := by
  intro D W
  have hsplit_ve : ∀ i : Fin N,
      hardDivAttr N K eps S_star i * Real.exp (-hardDivRev N K rMax S_star i / lam) =
        (if i.1 < 4 * K then (1 / (K : ℝ)) * Real.exp (-rMax / lam) else 1) +
          (if i ∈ S_star then eps * Real.exp (-rMax / lam) else 0) := fun i ↦ by
    rw [hardDivAttr_def, hardDivRev_def]
    by_cases hi : i ∈ S_star
    · simp [hi, hS_sub i hi]; ring
    · by_cases h4 : i.1 < 4 * K <;> simp [hi, h4]
  have hnum : 1 + ∑ i ∈ S, hardDivAttr N K eps S_star i *
      Real.exp (-hardDivRev N K rMax S_star i / lam) = D + W * Real.exp (-rMax / lam) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit_ve i, Finset.sum_add_distrib,
      sum_filter_ite_const', Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    dsimp only [D, W]; ring
  rw [varyingDualObj_eq_neg_mul_log hv ha S lam, totalAttr_hardDiv_split hS_sub S, hnum]

private lemma ratio_anti_of_W_le {D W W' e a : ℝ} (hD : 1 ≤ D) (hW : 0 ≤ W) (hWW' : W ≤ W')
    (he0 : 0 < e) (he1 : e ≤ 1) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (D + W' * e) / (D + W' - a) ≤ (D + W * e) / (D + W - a) := by
  have hden : 0 < D + W - a := by linarith
  have hden' : 0 < D + W' - a := by linarith
  have hnum_nn : 0 ≤ D * (1 - e) + a * e :=
    add_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr he1)) (mul_nonneg ha0 he0.le)
  have hid : ∀ w : ℝ, D + w - a ≠ 0 →
      (D + w * e) / (D + w - a) = e + (D * (1 - e) + a * e) / (D + w - a) := fun w hw ↦ by
    field_simp [hw]; ring
  rw [hid W hden.ne', hid W' hden'.ne']
  exact add_le_add_right (div_le_div_of_nonneg_left hnum_nn hden (by linarith)) e

private lemma filter_fourK_cards_of_sub {N K : ℕ} {T : Finset (Fin N)}
    (hT_card : T.card = K) (hT_sub : ∀ i ∈ T, i.1 < 4 * K) :
    (T.filter fun i : Fin N ↦ i.1 < 4 * K).card = K ∧
      (T.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card = 0 :=
  ⟨by rw [Finset.filter_true_of_mem hT_sub, hT_card],
   by rw [Finset.filter_false_of_mem fun i hi ↦ not_not.mpr (hT_sub i hi), Finset.card_empty]⟩

private lemma hardDiv_card_split_bounds {N K : ℕ} {S S_star : Finset (Fin N)}
    (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K) (hS : S.card ≤ K) :
    (S ∩ S_star).card ≤ (S.filter fun i : Fin N ↦ i.1 < 4 * K).card ∧
      ((S.filter fun i : Fin N ↦ i.1 < 4 * K).card : ℝ) ≤
        (K : ℝ) - ((S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card : ℝ) ∧
      ((S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card : ℝ) ≤ (K : ℝ) := by
  have hsplit : (S.filter fun i : Fin N ↦ i.1 < 4 * K).card +
      (S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card = S.card := by
    simpa using Finset.sum_filter_add_sum_filter_not S (fun i : Fin N ↦ i.1 < 4 * K)
      (fun _ ↦ (1 : ℕ))
  have hm : (S ∩ S_star).card ≤ (S.filter fun i : Fin N ↦ i.1 < 4 * K).card :=
    Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hi).1, hS_sub i (Finset.mem_inter.mp hi).2⟩
  have h1 : ((S.filter fun i : Fin N ↦ i.1 < 4 * K).card : ℝ) +
      ((S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast hsplit.symm ▸ hS
  exact ⟨hm, by linarith, by exact_mod_cast (by omega :
    (S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card ≤ K)⟩

private lemma affine_ratio_min_le {t N₀ N₁ D₀ D₁ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) :
    min (N₀ / D₀) (N₁ / D₁) ≤ ((1 - t) * N₀ + t * N₁) / ((1 - t) * D₀ + t * D₁) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hden : 0 < (1 - t) * D₀ + t * D₁ := by
    linarith [mul_le_mul_of_nonneg_left (min_le_left D₀ D₁) h1t,
      mul_le_mul_of_nonneg_left (min_le_right D₀ D₁) ht0, lt_min hD₀ hD₁]
  rw [le_div_iff₀ hden]
  linarith [
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hD₀).mp (min_le_left (N₀ / D₀) (N₁ / D₁))) h1t,
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hD₁).mp (min_le_right (N₀ / D₀) (N₁ / D₁))) ht0]

private lemma exists_tilde_subset_fourK' {N K : ℕ} (hN : 4 * K ≤ N)
    {S_star : Finset (Fin N)} (hS_card : S_star.card = K)
    (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K) {S : Finset (Fin N)} (hS : S.card ≤ K) :
    ∃ S_tilde : Finset (Fin N),
      S_tilde.card = K ∧ (∀ i ∈ S_tilde, i.1 < 4 * K) ∧ S_tilde ∩ S_star = S ∩ S_star := by
  classical
  let U : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < 4 * K
  have hdiff_card : (U \ S_star).card = 3 * K := by
    have h1 := Finset.card_sdiff_add_card_inter U S_star
    have hS_U : S_star ⊆ U := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS_sub i hi⟩
    rw [Finset.inter_eq_right.mpr hS_U, hS_card, card_filter_lt_fourK_univ hN] at h1; omega
  have hinter_le : (S ∩ S_star).card ≤ K :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) hS
  obtain ⟨B, hB_sub, hB_card⟩ :=
    Finset.exists_subset_card_eq (by omega : K - (S ∩ S_star).card ≤ (U \ S_star).card)
  refine ⟨(S ∩ S_star) ∪ B, ?_, ?_, ?_⟩
  · have hdisj : Disjoint (S ∩ S_star) B := Finset.disjoint_left.mpr fun i hi hiB ↦
      (Finset.mem_sdiff.mp (hB_sub hiB)).2 (Finset.mem_inter.mp hi).2
    rw [Finset.card_union_of_disjoint hdisj, hB_card]; omega
  · intro i hi; rcases Finset.mem_union.mp hi with hiA | hiB
    · exact hS_sub i (Finset.mem_inter.mp hiA).2
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hB_sub hiB)).1).2
  · ext i; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id (fun hB ↦ absurd h2 (Finset.mem_sdiff.mp (hB_sub hB)).2),
      fun hi ↦ ⟨Or.inl hi, hi.2⟩⟩

/-- Optimal robust assortment for the non-uniform hard instance class `𝒱` under Example 2
(`lem: optimal robust assortment new`): `S_star` maximizes `varyingRobustRevenue` over
`|S| ≤ K`. -/
theorem isOptAssortment_hardDiv_varying {N K : ℕ} (hK : 0 < K)
    {rMax eps ρ₀ : ℝ} (hrMax : 0 ≤ rMax) (heps : 0 ≤ eps) (hρ₀ : 0 ≤ ρ₀)
    {S_star : Finset (Fin N)} (hS_card : S_star.card = K)
    (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    {hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i}
    (ha : aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀ < 1) :
    IsOptAssortment
      (varyingRobustRevenue (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) hv ρ₀)
      K S_star := by
  let r := hardDivRev N K rMax S_star; let v := hardDivAttr N K eps S_star
  let a := aDagger (vTot v) ρ₀
  have hr : ∀ i, 0 ≤ r i := fun i ↦ hardDivRev_nonneg hrMax S_star i
  have ha0 : 0 ≤ a := aDagger_nonneg (vTot_nonneg hv) hρ₀
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hstar_nn : 0 ≤ varyingRobustRevenue r v hv ρ₀ S_star := by
    rw [varyingRobustRevenue_def]; exact robustRevenue_nonneg hr _ _
  rw [isOptAssortment_iff]
  refine ⟨hS_card.le, fun S hS ↦ ?_⟩
  rw [varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀ ha S, pr2bvObj_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simpa only [varyingDualObj_zero] using hstar_nn
  · rw [varyingDualObj_hardDiv_ratio_eq hS_sub hv ha S lam]
    let n_lt := (S.filter fun i : Fin N ↦ i.1 < 4 * K).card
    let n_ge := (S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card
    let D : ℝ := 1 + (n_ge : ℝ)
    let W : ℝ := (n_lt : ℝ) / (K : ℝ) + ((S ∩ S_star).card : ℝ) * eps
    let W₀ : ℝ := (1 / (K : ℝ) + eps) * ((K : ℝ) - (n_ge : ℝ))
    let e := Real.exp (-rMax / lam)
    have he_le : e ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrMax) hlam_pos.le)
    obtain ⟨hm_le_nlt, hn_lt_le, hn_ge_le⟩ := hardDiv_card_split_bounds hS_sub hS
    have hW_le : W ≤ W₀ := by
      have h1 := div_le_div_of_nonneg_right hn_lt_le hKpos.le
      have h2 := mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr hm_le_nlt) hn_lt_le) heps
      dsimp only [W, W₀]
      linarith [show ((K : ℝ) - (n_ge : ℝ)) / (K : ℝ) + ((K : ℝ) - (n_ge : ℝ)) * eps =
        (1 / (K : ℝ) + eps) * ((K : ℝ) - (n_ge : ℝ)) by ring]
    have hD_ge1 : (1 : ℝ) ≤ D := by dsimp only [D]; linarith [Nat.cast_nonneg (α := ℝ) n_ge]
    have hratio_W₀ := ratio_anti_of_W_le hD_ge1 (by dsimp only [W]; positivity) hW_le
      (Real.exp_pos _) he_le ha0 ha
    let t : ℝ := (n_ge : ℝ) / (K : ℝ)
    let N₀ : ℝ := 1 + (1 + (K : ℝ) * eps) * e; let D₀ : ℝ := 2 + (K : ℝ) * eps - a
    let N₁ : ℝ := 1 + (K : ℝ); let D₁ : ℝ := 1 + (K : ℝ) - a
    have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; linarith [mul_nonneg hKpos.le heps]
    have hD₁_pos : 0 < D₁ := by dsimp only [D₁]; linarith
    have hN_aff : D + W₀ * e = (1 - t) * N₀ + t * N₁ := by
      dsimp only [D, W₀, t, N₀, N₁]; field_simp [hKpos.ne']; ring
    have hD_aff : D + W₀ - a = (1 - t) * D₀ + t * D₁ := by
      dsimp only [D, W₀, t, D₀, D₁]; field_simp [hKpos.ne']; ring
    have haff := affine_ratio_min_le (t := t) (N₀ := N₀) (N₁ := N₁) (D₀ := D₀) (D₁ := D₁)
      (div_nonneg (Nat.cast_nonneg _) hKpos.le) ((div_le_one hKpos).mpr hn_ge_le) hD₀_pos hD₁_pos
    rw [← hN_aff, ← hD_aff] at haff
    rcases le_total (N₀ / D₀) (N₁ / D₁) with hmin | hmin
    · rw [min_eq_left hmin] at haff
      obtain ⟨hstar_lt, hstar_ge⟩ := filter_fourK_cards_of_sub hS_card hS_sub
      have hstar_eq : varyingDualObj r v (vTot v) ρ₀ S_star lam = -lam * Real.log (N₀ / D₀) := by
        rw [varyingDualObj_hardDiv_ratio_eq hS_sub hv ha S_star lam, hstar_lt, hstar_ge,
          Finset.inter_self, hS_card, Nat.cast_zero, add_zero, div_self hKpos.ne']
        congr 2; dsimp only [N₀, D₀, e, a]; ring
      have hlog := Real.log_le_log (div_pos (by positivity) hD₀_pos) (le_trans haff hratio_W₀)
      have hdual_le : -lam * Real.log ((D + W * e) / (D + W - a)) ≤
          varyingDualObj r v (vTot v) ρ₀ S_star lam := by
        rw [hstar_eq]; linarith [mul_le_mul_of_nonneg_left hlog hlam_pos.le]
      rw [varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀ ha S_star, pr2bvObj_def]
      exact le_trans hdual_le (le_csSup (bddAbove_varyingDualObj hrMax
        (fun i ↦ hardDivRev_le hrMax S_star i) hv (vTot_nonneg hv) hρ₀ ha S_star)
        ⟨lam, Set.mem_Ici.mpr hlam_pos.le, rfl⟩)
    · rw [min_eq_right hmin] at haff
      have hN₁D₁ : 1 ≤ N₁ / D₁ := (one_le_div hD₁_pos).mpr (by dsimp only [N₁, D₁]; linarith)
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Real.log_nonneg (le_trans hN₁D₁ (le_trans haff hratio_W₀)))) hstar_nn

/-- Reduction to `[4K]` for the non-uniform hard instance class under Example 2 (`lem: aux 1`):
every `S` with `|S| ≤ K` is dominated by a `K`-subset `S_tilde ⊆ [4K]` preserving `S ∩ S_star`. -/
theorem varyingRobustRevenue_hardDiv_le_tilde {N K : ℕ} (hK : 0 < K) (hN : 4 * K ≤ N)
    {rMax eps ρ₀ : ℝ} (hrMax : 0 ≤ rMax) (heps : 0 ≤ eps) (hρ₀ : 0 ≤ ρ₀)
    {S_star : Finset (Fin N)} (hS_card : S_star.card = K)
    (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    {hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i}
    (ha : aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀ < 1)
    {S : Finset (Fin N)} (hS : S.card ≤ K) :
    ∃ S_tilde : Finset (Fin N),
      S_tilde.card = K ∧ (∀ i ∈ S_tilde, i.1 < 4 * K) ∧ S_tilde ∩ S_star = S ∩ S_star ∧
      varyingRobustRevenue (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) hv ρ₀ S ≤
        varyingRobustRevenue (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) hv ρ₀
          S_tilde := by
  obtain ⟨S_tilde, hT_card, hT_sub, hT_inter⟩ := exists_tilde_subset_fourK' hN hS_card hS_sub hS
  refine ⟨S_tilde, hT_card, hT_sub, hT_inter, ?_⟩
  let r := hardDivRev N K rMax S_star; let v := hardDivAttr N K eps S_star
  let a := aDagger (vTot v) ρ₀
  have hr : ∀ i, 0 ≤ r i := fun i ↦ hardDivRev_nonneg hrMax S_star i
  have ha0 : 0 ≤ a := aDagger_nonneg (vTot_nonneg hv) hρ₀
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hT_nn : 0 ≤ varyingRobustRevenue r v hv ρ₀ S_tilde := by
    rw [varyingRobustRevenue_def]; exact robustRevenue_nonneg hr _ _
  rw [varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀ ha S, pr2bvObj_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  by_cases hdual_nn : varyingDualObj r v (vTot v) ρ₀ S lam ≤ 0
  · exact le_trans hdual_nn hT_nn
  · push Not at hdual_nn
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam fun h0 ↦ by
      rw [← h0, varyingDualObj_zero] at hdual_nn; exact lt_irrefl 0 hdual_nn
    rw [varyingDualObj_hardDiv_ratio_eq hS_sub hv ha S lam] at hdual_nn ⊢
    let n_lt := (S.filter fun i : Fin N ↦ i.1 < 4 * K).card
    let n_ge := (S.filter fun i : Fin N ↦ ¬ i.1 < 4 * K).card
    let m := (S ∩ S_star).card; let D : ℝ := 1 + (n_ge : ℝ)
    let W : ℝ := (n_lt : ℝ) / (K : ℝ) + (m : ℝ) * eps
    let W' : ℝ := ((K : ℝ) - (n_ge : ℝ)) / (K : ℝ) + (m : ℝ) * eps
    let e := Real.exp (-rMax / lam)
    have he_le : e ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrMax) hlam_pos.le)
    obtain ⟨_, hn_lt_le, _⟩ := hardDiv_card_split_bounds hS_sub hS
    have hW_le : W ≤ W' := by
      have h1 := div_le_div_of_nonneg_right hn_lt_le hKpos.le; dsimp only [W, W']; linarith
    have hD_ge1 : (1 : ℝ) ≤ D := by dsimp only [D]; linarith [Nat.cast_nonneg (α := ℝ) n_ge]
    have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
    have hden'_pos : 0 < D + W' - a := by linarith
    have hratio_W' := ratio_anti_of_W_le hD_ge1 hW_nn hW_le (Real.exp_pos _) he_le ha0 ha
    have hQ_lt1 : (D + W * e) / (D + W - a) < 1 := by
      have hlog_neg : Real.log ((D + W * e) / (D + W - a)) < 0 := by nlinarith
      by_contra hge1; push Not at hge1; linarith [Real.log_nonneg hge1]
    let a₀ : ℝ := 1 + (1 + (m : ℝ) * eps) * e; let b₀ : ℝ := 2 + (m : ℝ) * eps - a
    let x : ℝ := (1 - e / (K : ℝ)) * (n_ge : ℝ); let y : ℝ := (1 - 1 / (K : ℝ)) * (n_ge : ℝ)
    have hnum_eq : D + W' * e = a₀ + x := by
      dsimp only [D, W', a₀, x]; field_simp [hKpos.ne']; ring
    have hden_eq : D + W' - a = b₀ + y := by
      dsimp only [D, W', b₀, y]; field_simp [hKpos.ne']; ring
    have hy_nn : 0 ≤ y := mul_nonneg
      (sub_nonneg.mpr ((div_le_one hKpos).mpr (by exact_mod_cast hK))) (Nat.cast_nonneg _)
    have hy_le_x : y ≤ x := mul_le_mul_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_right he_le hKpos.le) 1) (Nat.cast_nonneg _)
    have ha₀_pos : 0 < a₀ := by dsimp only [a₀]; positivity
    have hb₀_pos : 0 < b₀ := by
      dsimp only [b₀]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) heps]
    have ha₀_le_b₀ : a₀ ≤ b₀ := by
      have hax : a₀ + x < b₀ + y := by
        rw [← hnum_eq, ← hden_eq]
        exact (div_lt_one hden'_pos).mp (lt_of_le_of_lt hratio_W' hQ_lt1)
      linarith
    have hratio_tilde : a₀ / b₀ ≤ (D + W' * e) / (D + W' - a) := by
      rw [hnum_eq, hden_eq, div_le_div_iff₀ hb₀_pos (by linarith : 0 < b₀ + y)]
      linarith [mul_nonneg (sub_nonneg.mpr ha₀_le_b₀) (le_trans hy_nn hy_le_x),
        mul_nonneg ha₀_pos.le (sub_nonneg.mpr hy_le_x)]
    obtain ⟨hT_lt, hT_ge⟩ := filter_fourK_cards_of_sub hT_card hT_sub
    have htilde_eq : varyingDualObj r v (vTot v) ρ₀ S_tilde lam = -lam * Real.log (a₀ / b₀) := by
      rw [varyingDualObj_hardDiv_ratio_eq hS_sub hv ha S_tilde lam, hT_lt, hT_ge, hT_inter,
        Nat.cast_zero, add_zero, div_self hKpos.ne']
      congr 2; dsimp only [a₀, b₀, m, e, a]; ring
    have hlog := Real.log_le_log (div_pos ha₀_pos hb₀_pos) (le_trans hratio_tilde hratio_W')
    have hdual_le : -lam * Real.log ((D + W * e) / (D + W - a)) ≤
        varyingDualObj r v (vTot v) ρ₀ S_tilde lam := by
      rw [htilde_eq]; linarith [mul_le_mul_of_nonneg_left hlog hlam_pos.le]
    rw [varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀ ha S_tilde, pr2bvObj_def]
    exact le_trans hdual_le (le_csSup (bddAbove_varyingDualObj hrMax
      (fun i ↦ hardDivRev_le hrMax S_star i) hv (vTot_nonneg hv) hρ₀ ha S_tilde)
      ⟨lam, Set.mem_Ici.mpr hlam_pos.le, rfl⟩)

/-- Optimal robust assortment for the uniform hard instance class `𝒱_uni` under Example 2
(`lem: optimal robust new uniform`): `S_star` maximizes `varyingRobustRevenue`. -/
theorem isOptAssortment_hardUni_varying {N K : ℕ}
    {rMax eps' ρ₀ : ℝ} (hrMax : 0 ≤ rMax) (heps : 0 ≤ eps') (hρ₀ : 0 ≤ ρ₀)
    {S_star : Finset (Fin N)} (hS_card : S_star.card = K)
    {hv : ∀ i, 0 ≤ hardUniAttr N K eps' S_star i}
    (ha : aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀ < 1) :
    IsOptAssortment
      (varyingRobustRevenue (hardUniRev N rMax) (hardUniAttr N K eps' S_star) hv ρ₀)
      K S_star := by
  have hKN : K ≤ N := by simpa [hS_card] using Finset.card_le_univ S_star
  refine isOptAssortment_varyingRobustRevenue_of_uniform hrMax (fun i ↦ hardUniRev_def N rMax i)
    hv hρ₀ ha (isOptAssortment_attrSum_of_top hv (by rw [hS_card, min_eq_left hKN])
      fun i hi j hj ↦ by rw [hardUniAttr_of_mem hi, hardUniAttr_of_notMem hj]; linarith)

private lemma attrSum_hardUni_eq' {N K : ℕ} (eps' : ℝ) (S_star S : Finset (Fin N)) :
    attrSum (hardUniAttr N K eps' S_star) S =
      (S.card : ℝ) / (K : ℝ) + ((S ∩ S_star).card : ℝ) * eps' := by
  rw [attrSum_def, Finset.sum_congr rfl fun i _ ↦ hardUniAttr_split S_star i,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem, Finset.sum_const,
    nsmul_eq_mul]; ring

private lemma varyingDualObj_hardUni_eq {N K : ℕ} {rMax eps' vTotVal ρ₀ : ℝ}
    {S_star : Finset (Fin N)} (hv : ∀ i, 0 ≤ hardUniAttr N K eps' S_star i)
    (ha : aDagger vTotVal ρ₀ < 1) (S : Finset (Fin N)) (lam : ℝ) :
    let W : ℝ := attrSum (hardUniAttr N K eps' S_star) S
    varyingDualObj (hardUniRev N rMax) (hardUniAttr N K eps' S_star) vTotVal ρ₀ S lam =
      -lam * Real.log ((1 + W * Real.exp (-rMax / lam)) / (1 + W - aDagger vTotVal ρ₀)) := by
  intro W
  have hsum : ∑ i ∈ S, hardUniAttr N K eps' S_star i *
      Real.exp (-hardUniRev N rMax i / lam) = W * Real.exp (-rMax / lam) := by
    simp only [hardUniRev_def, ← Finset.sum_mul, W, attrSum_def]
  rw [varyingDualObj_eq_neg_mul_log hv ha S lam, hsum, totalAttr_def, ← attrSum_def]

/-- Reduction to `[4K]` for the uniform hard instance class under Example 2
(`eq:_proof_lower_bound_new_uniform_1`). -/
theorem varyingRobustRevenue_hardUni_le_tilde {N K : ℕ} (hK : 0 < K) (hN : 4 * K ≤ N)
    {rMax eps' ρ₀ : ℝ} (hrMax : 0 ≤ rMax) (hρ₀ : 0 ≤ ρ₀)
    {S_star : Finset (Fin N)} (hS_card : S_star.card = K)
    (hS_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    {hv : ∀ i, 0 ≤ hardUniAttr N K eps' S_star i}
    (ha : aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀ < 1)
    {S : Finset (Fin N)} (hS : S.card ≤ K) :
    ∃ S_tilde : Finset (Fin N),
      S_tilde.card = K ∧ (∀ i ∈ S_tilde, i.1 < 4 * K) ∧ S_tilde ∩ S_star = S ∩ S_star ∧
      varyingRobustRevenue (hardUniRev N rMax) (hardUniAttr N K eps' S_star) hv ρ₀ S ≤
        varyingRobustRevenue (hardUniRev N rMax) (hardUniAttr N K eps' S_star) hv ρ₀
          S_tilde := by
  obtain ⟨S_tilde, hT_card, hT_sub, hT_inter⟩ := exists_tilde_subset_fourK' hN hS_card hS_sub hS
  refine ⟨S_tilde, hT_card, hT_sub, hT_inter, ?_⟩
  let r := hardUniRev N rMax; let v := hardUniAttr N K eps' S_star; let a := aDagger (vTot v) ρ₀
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by dsimp only [r]; rw [hardUniRev_def]; exact hrMax
  have hrm : ∀ i, r i ≤ rMax := fun i ↦ by dsimp only [r]; rw [hardUniRev_def]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hW_le : attrSum v S ≤ attrSum v S_tilde := by
    rw [attrSum_hardUni_eq', attrSum_hardUni_eq', hT_card, hT_inter]
    linarith [div_le_div_of_nonneg_right (Nat.cast_le.mpr hS) hKpos.le]
  rw [varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀ ha S,
    varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀ ha S_tilde, pr2bvObj_def, pr2bvObj_def]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  have hle : varyingDualObj r v (vTot v) ρ₀ S lam ≤
      varyingDualObj r v (vTot v) ρ₀ S_tilde lam := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · simp
    · rw [varyingDualObj_hardUni_eq hv ha S lam, varyingDualObj_hardUni_eq hv ha S_tilde lam]
      have hratio := ratio_anti_of_W_le (D := 1) le_rfl (attrSum_nonneg hv S) hW_le
        (Real.exp_pos _) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hrMax) hlam_pos.le)) (aDagger_nonneg (vTot_nonneg hv) hρ₀) ha
      have hpos₂ : 0 < (1 + attrSum v S_tilde * Real.exp (-rMax / lam)) /
          (1 + attrSum v S_tilde - a) :=
        div_pos (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (attrSum_nonneg hv S_tilde) (Real.exp_pos (-rMax / lam)).le))
          (by linarith [attrSum_nonneg hv S_tilde])
      linarith [mul_le_mul_of_nonneg_left (Real.log_le_log hpos₂ hratio) hlam_pos.le]
  exact le_trans hle (le_csSup
    (bddAbove_varyingDualObj hrMax hrm hv (vTot_nonneg hv) hρ₀ ha S_tilde) ⟨lam, hlam, rfl⟩)

end VaryingHardInstanceReductions

section Step21VaryingAndSubopt

private lemma varyingDualObj_hardDiv_eq_scalarLogDualObj {N K : ℕ} (hK : 0 < K)
    {rMax eps vTotVal ρ₀ : ℝ} {S_star S : Finset (Fin N)}
    (hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i) (ha : aDagger vTotVal ρ₀ < 1)
    (hS_star_sub : ∀ i ∈ S_star, i.1 < 4 * K) (hS_card : S.card = K)
    (hS_sub : ∀ i ∈ S, i.1 < 4 * K) (lam : ℝ) :
    varyingDualObj (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star) vTotVal ρ₀ S lam =
      scalarLogDualObj rMax (1 - aDagger vTotVal ρ₀ + (1 + ((S ∩ S_star).card : ℝ) * eps)) 0
        (1 + ((S ∩ S_star).card : ℝ) * eps) lam := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨hS_lt, hS_ge⟩ := filter_fourK_cards_of_sub hS_card hS_sub
  rw [varyingDualObj_hardDiv_ratio_eq hS_star_sub hv ha S lam, hS_lt, hS_ge, Nat.cast_zero,
    add_zero, div_self hKpos.ne', scalarLogDualObj_def]
  simp only [mul_zero, sub_zero]; congr 2; ring

private lemma varyingDualObj_hardUni_eq_scalarLogDualObj {N K : ℕ} (hK : 0 < K)
    {rMax eps' vTotVal ρ₀ : ℝ} {S_star S : Finset (Fin N)}
    (hv : ∀ i, 0 ≤ hardUniAttr N K eps' S_star i) (ha : aDagger vTotVal ρ₀ < 1)
    (hS_card : S.card = K) (lam : ℝ) :
    varyingDualObj (hardUniRev N rMax) (hardUniAttr N K eps' S_star) vTotVal ρ₀ S lam =
      scalarLogDualObj rMax (1 - aDagger vTotVal ρ₀ + (1 + ((S ∩ S_star).card : ℝ) * eps')) 0
        (1 + ((S ∩ S_star).card : ℝ) * eps') lam := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [varyingDualObj_hardUni_eq hv ha S lam, attrSum_hardUni_eq', hS_card, div_self hKpos.ne',
    scalarLogDualObj_def]
  simp only [mul_zero, sub_zero]; congr 2; ring

/-- Closed-form positive lower-bound factor for the optimal dual variable `λ★` in Example 2
(`eq: lambda lower bound new`): `rMax * lamLowerFactorVary cHi ≤ λ★`. -/
noncomputable def lamLowerFactorVary (cHi : ℝ) : ℝ :=
  let L_min := Real.log (1 + min cHi 1)
  let α := min (1 / (4 * Real.log 3)) (min (1 / 4) (L_min / 32))
  1 / Real.log (2 / (α * L_min))

lemma lamLowerFactorVary_def (cHi : ℝ) :
    lamLowerFactorVary cHi =
      let L_min := Real.log (1 + min cHi 1)
      let α := min (1 / (4 * Real.log 3)) (min (1 / 4) (L_min / 32))
      1 / Real.log (2 / (α * L_min)) := by rfl

lemma lamLowerFactorVary_pos {cHi : ℝ} (hcHi : 0 < cHi) : 0 < lamLowerFactorVary cHi := by
  have hc_pos : 0 < min cHi 1 := lt_min hcHi zero_lt_one
  have hc_le : min cHi 1 ≤ 1 := min_le_right cHi 1
  have hL_pos : 0 < Real.log (1 + min cHi 1) := Real.log_pos (by linarith)
  have hL_le : Real.log (1 + min cHi 1) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + min cHi 1)]
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let L_min := Real.log (1 + min cHi 1)
  let α := min (1 / (4 * Real.log 3)) (min (1 / 4) (L_min / 32))
  have hα_pos : 0 < α := lt_min (div_pos zero_lt_one (by linarith))
    (lt_min (by norm_num) (div_pos hL_pos (by norm_num)))
  have hprod_le : α * L_min ≤ 1 / 4 := by
    calc α * L_min ≤ (1 / 4) * 1 :=
          mul_le_mul (le_trans (min_le_right _ _) (min_le_left _ _)) hL_le hL_pos.le (by norm_num)
      _ = 1 / 4 := by ring
  rw [lamLowerFactorVary_def]
  exact div_pos zero_lt_one
    (Real.log_pos ((one_lt_div (mul_pos hα_pos hL_pos)).mpr (by linarith)))

private lemma scalarVaryDualObj_opt_bounds {rMax a cLo cHi x lamStar : ℝ}
    (hcLo : 0 < cLo) (hcHi : 0 < cHi) (ha_lo : cLo ≤ a) (ha_hi : a ≤ 1 - cHi)
    (hrMax : 0 < rMax) (hx1 : 1 ≤ x) (hx2 : x ≤ 2)
    (hlamStar : lamStar ∈ Set.Icc 0 (rMax / Real.log ((1 + x) / (1 - a + x))))
    (hmax : ∀ lam ∈ Set.Icc 0 (rMax / Real.log ((1 + x) / (1 - a + x))),
      scalarLogDualObj rMax (1 - a + x) 0 x lam ≤
        scalarLogDualObj rMax (1 - a + x) 0 x lamStar) :
    rMax * lamLowerFactorVary cHi ≤ lamStar ∧
      lamStar ≤ rMax / Real.log ((1 + x) / (1 - a + x)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le hcLo ha_lo
  have hdenom_pos : 0 < 1 - a + x := by linarith
  have hL_min_eq : Real.log (1 + min cHi 1) = Real.log (1 + cHi) := by
    rw [min_eq_left (by linarith : cHi ≤ 1)]
  let L_min := Real.log (1 + cHi); let L := Real.log (1 - a + x)
  let α := min (1 / (4 * Real.log 3)) (min (1 / 4) (L_min / 32))
  have hL_min_pos : 0 < L_min := Real.log_pos (by linarith)
  have hL_ge : L_min ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := lt_min (div_pos zero_lt_one (by linarith))
    (lt_min (by norm_num) (div_pos hL_min_pos (by norm_num)))
  have hu_lt : α * L < x := by
    have h1 : α * L ≤ (1 / (4 * Real.log 3)) * Real.log 3 := mul_le_mul (min_le_left _ _)
      (Real.log_le_log hdenom_pos (by linarith)) (lt_of_lt_of_le hL_min_pos hL_ge).le
      (by positivity)
    rw [show (1 / (4 * Real.log 3)) * Real.log 3 = 1 / 4 by field_simp [hlog3_pos.ne']] at h1
    linarith
  have hsqrt_c : α + 2 * Real.sqrt (2 * α / L_min) ≤ 1 := by
    have hα_qtr : α ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hα_Lmin : α ≤ L_min / 32 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsq : 2 * α / L_min ≤ (1 / 4 : ℝ) ^ 2 := by rw [div_le_iff₀ hL_min_pos]; linarith
    linarith [(Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))]
  obtain ⟨hlam₀_pos, hderiv⟩ := deriv_reparam_sufficient (denom := 1 - a + x) (ρ := 0) (c := 1)
    hrMax (by linarith) hx2 hL_min_pos hL_ge hα_pos hu_lt hsqrt_c (by dsimp only [L]; linarith)
  let u := α * L; let lam₀ := rMax / Real.log (x / u)
  let B := rMax / Real.log ((1 + x) / (1 - a + x))
  have hlog_ratio_pos : 0 < Real.log ((1 + x) / (1 - a + x)) :=
    Real.log_pos ((one_lt_div hdenom_pos).mpr (by linarith))
  have hlam₀_gt0 : 0 < scalarLogDualObj rMax (1 - a + x) 0 x lam₀ := by
    have hmono := strictMonoOn_scalarLogDualObj_of_deriv_nonneg hrMax hdenom_pos (by linarith)
      hlam₀_pos hderiv
    simpa only [scalarLogDualObj_zero] using hmono ⟨le_rfl, hlam₀_pos.le⟩ ⟨hlam₀_pos.le, le_rfl⟩
      hlam₀_pos
  have hlam₀_le_B : lam₀ ≤ B := by
    by_contra hgt; push Not at hgt
    have he_le : Real.exp (-rMax / lam₀) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrMax.le) hlam₀_pos.le)
    have harg_ge : ((1 + x) / (1 - a + x)) * Real.exp (-rMax / lam₀) ≤
        (1 + x * Real.exp (-rMax / lam₀)) / (1 - a + x) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hdenom_pos]; nlinarith
    have hlog_ge : Real.log ((1 + x) / (1 - a + x)) + (-rMax / lam₀) ≤
        Real.log ((1 + x * Real.exp (-rMax / lam₀)) / (1 - a + x)) := by
      rw [← Real.log_exp (-rMax / lam₀), ← Real.log_mul
        (div_pos (by positivity) hdenom_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
      exact Real.log_le_log
        (mul_pos (div_pos (by positivity) hdenom_pos) (Real.exp_pos _)) harg_ge
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hlam₀_pos.le
    rw [mul_add, mul_div_cancel₀ (-rMax) hlam₀_pos.ne'] at hmul
    rw [scalarLogDualObj_def, mul_zero, sub_zero] at hlam₀_gt0
    linarith [(div_lt_iff₀ hlog_ratio_pos).mp hgt]
  have hlam₀_le_star : lam₀ ≤ lamStar := le_isMaxOn_scalarLogDualObj hrMax hdenom_pos
    (by linarith) hlam₀_pos hlam₀_le_B hderiv hlamStar hmax
  have hu_pos : 0 < u := mul_pos hα_pos (lt_of_lt_of_le hL_min_pos hL_ge)
  have hlam₀_ge : rMax * lamLowerFactorVary cHi ≤ lam₀ := by
    rw [lamLowerFactorVary_def, hL_min_eq, mul_one_div]
    exact div_le_div_of_nonneg_left hrMax.le (Real.log_pos ((one_lt_div hu_pos).mpr hu_lt))
      (Real.log_le_log (div_pos (by linarith) hu_pos) (div_le_div₀ (by norm_num) hx2
        (mul_pos hα_pos hL_min_pos) (mul_le_mul_of_nonneg_left hL_ge hα_pos.le)))
  exact ⟨le_trans hlam₀_ge hlam₀_le_star, hlamStar.2⟩

private lemma varyingDualBound_le_star {N K : ℕ} {rMax : ℝ} {v : Fin N → ℝ}
    {vTotVal ρ₀ eps : ℝ} (hrMax : 0 < rMax) (ha_pos : 0 < aDagger vTotVal ρ₀)
    (ha_lt1 : aDagger vTotVal ρ₀ < 1) (heps0 : 0 ≤ eps)
    {S_star S : Finset (Fin N)} (hS_le : (S ∩ S_star).card ≤ K)
    (htot : totalAttr v S = 2 + ((S ∩ S_star).card : ℝ) * eps) :
    varyingDualBound rMax v vTotVal ρ₀ S ≤
      rMax / Real.log ((2 + (K : ℝ) * eps) / (2 + (K : ℝ) * eps - aDagger vTotVal ρ₀)) := by
  let a := aDagger vTotVal ρ₀; let m : ℝ := ((S ∩ S_star).card : ℝ)
  have hm_le : m ≤ (K : ℝ) := by dsimp only [m]; exact_mod_cast hS_le
  have hden_S : 0 < 2 + m * eps - a := by
    dsimp only [m]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (S ∩ S_star).card) heps0]
  have hden_K : 0 < 2 + (K : ℝ) * eps - a := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) heps0]
  have hratio_le :
      (2 + (K : ℝ) * eps) / (2 + (K : ℝ) * eps - a) ≤ (2 + m * eps) / (2 + m * eps - a) := by
    rw [div_le_div_iff₀ hden_K hden_S]; nlinarith [mul_le_mul_of_nonneg_right hm_le heps0]
  rw [varyingDualBound_def, htot]
  exact div_le_div_of_nonneg_left hrMax.le
    (Real.log_pos ((one_lt_div hden_K).mpr (by linarith)))
    (Real.log_le_log (div_pos (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) heps0])
      hden_K) hratio_le)

private lemma varyingDual_opt_bounds_core {N K : ℕ} {r v : Fin N → ℝ}
    {rMax eps vTotVal ρ₀ cLo cHi lamStar : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (ha_lo : cLo ≤ aDagger vTotVal ρ₀) (ha_hi : aDagger vTotVal ρ₀ ≤ 1 - cHi)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps) (heps1 : (K : ℝ) * eps ≤ 1)
    {S_star S : Finset (Fin N)} (hS_card : S.card = K)
    (htot : totalAttr v S = 2 + ((S ∩ S_star).card : ℝ) * eps)
    (heq : ∀ lam : ℝ, varyingDualObj r v vTotVal ρ₀ S lam =
      scalarLogDualObj rMax (1 - aDagger vTotVal ρ₀ + (1 + ((S ∩ S_star).card : ℝ) * eps)) 0
        (1 + ((S ∩ S_star).card : ℝ) * eps) lam)
    (hlamStar : lamStar ∈ Set.Icc 0 (varyingDualBound rMax v vTotVal ρ₀ S))
    (hmax : ∀ lam ∈ Set.Icc 0 (varyingDualBound rMax v vTotVal ρ₀ S),
      varyingDualObj r v vTotVal ρ₀ S lam ≤ varyingDualObj r v vTotVal ρ₀ S lamStar) :
    rMax * lamLowerFactorVary cHi ≤ lamStar ∧
      lamStar ≤ rMax / Real.log ((2 + (K : ℝ) * eps) /
        (2 + (K : ℝ) * eps - aDagger vTotVal ρ₀)) := by
  let x : ℝ := 1 + ((S ∩ S_star).card : ℝ) * eps
  have hinter_le : (S ∩ S_star).card ≤ K := hS_card ▸ Finset.card_le_card Finset.inter_subset_left
  have hx1 : 1 ≤ x := by
    dsimp only [x]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (S ∩ S_star).card) heps0]
  have hx2 : x ≤ 2 := by
    have : ((S ∩ S_star).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hinter_le
    dsimp only [x]; linarith [mul_le_mul_of_nonneg_right this heps0]
  have hB_eq : varyingDualBound rMax v vTotVal ρ₀ S =
      rMax / Real.log ((1 + x) / (1 - aDagger vTotVal ρ₀ + x)) := by
    rw [varyingDualBound_def, htot]; congr 2; dsimp only [x]; ring
  obtain ⟨hlo, hhi⟩ := scalarVaryDualObj_opt_bounds hcLo hcHi ha_lo ha_hi hrMax hx1 hx2
    (hB_eq ▸ hlamStar) fun lam hlam ↦ by
      dsimp only [x]; rw [← heq lam, ← heq lamStar]; exact hmax lam (hB_eq.symm ▸ hlam)
  rw [← hB_eq] at hhi
  exact ⟨hlo, le_trans hhi (varyingDualBound_le_star hrMax (lt_of_lt_of_le hcLo ha_lo)
    (by linarith) heps0 hinter_le htot)⟩

/-- Step-2.1 dual variable bounds for `hardDivParams` under Example 2: any dual maximizer
`lamStar ∈ [0, varyingDualBound ... S]` for a `K`-subset `S ⊆ [4K]` lies in
`[rMax * lamLowerFactorVary cHi, rMax / log((2 + K*eps) / (2 + K*eps - aDagger))]`. -/
theorem hardDiv_varyingDual_opt_bounds {N K : ℕ} (hK : 0 < K)
    {rMax eps vTotVal ρ₀ cLo cHi lamStar : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (ha_lo : cLo ≤ aDagger vTotVal ρ₀) (ha_hi : aDagger vTotVal ρ₀ ≤ 1 - cHi)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps) (heps1 : (K : ℝ) * eps ≤ 1)
    {S_star S : Finset (Fin N)} (hS_star_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    (hS_card : S.card = K) (hS_sub : ∀ i ∈ S, i.1 < 4 * K)
    (hlamStar : lamStar ∈ Set.Icc 0
      (varyingDualBound rMax (hardDivAttr N K eps S_star) vTotVal ρ₀ S))
    (hmax : ∀ lam ∈ Set.Icc 0
        (varyingDualBound rMax (hardDivAttr N K eps S_star) vTotVal ρ₀ S),
      varyingDualObj (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star)
        vTotVal ρ₀ S lam ≤
        varyingDualObj (hardDivRev N K rMax S_star) (hardDivAttr N K eps S_star)
          vTotVal ρ₀ S lamStar) :
    rMax * lamLowerFactorVary cHi ≤ lamStar ∧
      lamStar ≤ rMax / Real.log ((2 + (K : ℝ) * eps) /
        (2 + (K : ℝ) * eps - aDagger vTotVal ρ₀)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hv := hardDivAttr_nonneg (N := N) (K := K) heps0 S_star
  obtain ⟨hlt, hge⟩ := filter_fourK_cards_of_sub hS_card hS_sub
  have htot : totalAttr (hardDivAttr N K eps S_star) S = 2 + ((S ∩ S_star).card : ℝ) * eps := by
    rw [totalAttr_hardDiv_split hS_star_sub S, hlt, hge, Nat.cast_zero, add_zero,
      div_self hKpos.ne']; ring
  exact varyingDual_opt_bounds_core hcLo hcHi ha_lo ha_hi hrMax heps0 heps1 hS_card htot
    (varyingDualObj_hardDiv_eq_scalarLogDualObj hK hv (by linarith) hS_star_sub hS_card hS_sub)
    hlamStar hmax

/-- Step-2.1 dual variable bounds for `hardUniParams` under Example 2: any dual maximizer
`lamStar ∈ [0, varyingDualBound ... S]` for a `K`-subset `S` lies in
`[rMax * lamLowerFactorVary cHi, rMax / log((2 + K*eps') / (2 + K*eps' - aDagger))]`. -/
theorem hardUni_varyingDual_opt_bounds {N K : ℕ} (hK : 0 < K)
    {rMax eps' vTotVal ρ₀ cLo cHi lamStar : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (ha_lo : cLo ≤ aDagger vTotVal ρ₀) (ha_hi : aDagger vTotVal ρ₀ ≤ 1 - cHi)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps') (heps1 : (K : ℝ) * eps' ≤ 1)
    {S_star S : Finset (Fin N)} (hS_card : S.card = K)
    (hlamStar : lamStar ∈ Set.Icc 0
      (varyingDualBound rMax (hardUniAttr N K eps' S_star) vTotVal ρ₀ S))
    (hmax : ∀ lam ∈ Set.Icc 0
        (varyingDualBound rMax (hardUniAttr N K eps' S_star) vTotVal ρ₀ S),
      varyingDualObj (hardUniRev N rMax) (hardUniAttr N K eps' S_star) vTotVal ρ₀ S lam ≤
        varyingDualObj (hardUniRev N rMax) (hardUniAttr N K eps' S_star) vTotVal ρ₀ S lamStar) :
    rMax * lamLowerFactorVary cHi ≤ lamStar ∧
      lamStar ≤ rMax / Real.log ((2 + (K : ℝ) * eps') /
        (2 + (K : ℝ) * eps' - aDagger vTotVal ρ₀)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hv := hardUniAttr_nonneg (N := N) (K := K) heps0 S_star
  have htot : totalAttr (hardUniAttr N K eps' S_star) S =
      2 + ((S ∩ S_star).card : ℝ) * eps' := by
    rw [totalAttr_def, ← attrSum_def, attrSum_hardUni_eq', hS_card, div_self hKpos.ne']; ring
  exact varyingDual_opt_bounds_core hcLo hcHi ha_lo ha_hi hrMax heps0 heps1 hS_card htot
    (varyingDualObj_hardUni_eq_scalarLogDualObj hK hv (by linarith) hS_card) hlamStar hmax

private lemma scalar_subOpt_vary_ge_diff {rMax a cLo cHi x x_star lamStar : ℝ}
    (hcLo : 0 < cLo) (hcHi : 0 < cHi) (ha_lo : cLo ≤ a) (ha_hi : a ≤ 1 - cHi)
    (hrMax : 0 < rMax) (hx1 : 1 ≤ x) (hxx : x ≤ x_star) (hx2 : x_star ≤ 2)
    (hlam_lo : rMax * lamLowerFactorVary cHi ≤ lamStar)
    (hlam_hi : lamStar ≤ rMax / Real.log ((1 + x_star) / (1 - a + x_star))) :
    ((x_star - x) * cLo / (9 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
        Real.sqrt (1 + x_star / 2 - a) ≤
      scalarLogDualObj rMax (1 - a + x_star) 0 x_star lamStar -
        scalarLogDualObj rMax (1 - a + x) 0 x lamStar := by
  have hlam_pos : 0 < lamStar :=
    lt_of_lt_of_le (mul_pos hrMax (lamLowerFactorVary_pos hcHi)) hlam_lo
  set e : ℝ := Real.exp (-rMax / lamStar)
  have hxs_pos : 0 < x_star := by linarith
  have h1xs_pos : 0 < 1 + x_star := by linarith
  have hd_x_pos : 0 < 1 - a + x := by linarith
  have hd_xs_pos : 0 < 1 - a + x_star := by linarith
  have h1xe_pos : 0 < 1 + x * e := by positivity
  have h1xse_pos : 0 < 1 + x_star * e := by positivity
  have hlog_pos : 0 < Real.log ((1 + x_star) / (1 - a + x_star)) :=
    Real.log_pos ((one_lt_div hd_xs_pos).mpr (by linarith))
  have he_le_ratio : e ≤ (1 - a + x_star) / (1 + x_star) := by
    have h1 : Real.log ((1 + x_star) / (1 - a + x_star)) ≤ rMax / lamStar := by
      rw [le_div_iff₀ hlam_pos]
      have hmul := mul_le_mul_of_nonneg_right hlam_hi hlog_pos.le
      rw [div_mul_cancel₀ rMax hlog_pos.ne'] at hmul; linarith
    have h2 : -rMax / lamStar ≤ Real.log ((1 - a + x_star) / (1 + x_star)) := by
      rw [← inv_div (1 + x_star) (1 - a + x_star), Real.log_inv, neg_div]; linarith
    exact (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log (div_pos hd_xs_pos h1xs_pos))
  have h1e_lower : cLo * (1 - a + x_star) / 3 ≤ 1 - (1 - a) * e := by
    have hmul := mul_le_mul_of_nonneg_left he_le_ratio (by linarith : 0 ≤ 1 - a)
    have hid : 1 - (1 - a) * ((1 - a + x_star) / (1 + x_star)) =
        (a * (1 - a + x_star) + a) / (1 + x_star) := by field_simp [h1xs_pos.ne']; ring
    have hnum_ge : cLo * (1 - a + x_star) ≤ a * (1 - a + x_star) + a := by
      linarith [mul_le_mul_of_nonneg_right ha_lo hd_xs_pos.le]
    have hdiv_ge := le_trans (div_le_div_of_nonneg_right hnum_ge (by norm_num : (0 : ℝ) ≤ 3))
      (div_le_div_of_nonneg_left (by linarith [mul_pos hcLo hd_xs_pos]) h1xs_pos (by linarith))
    linarith
  have hdiff_eq : scalarLogDualObj rMax (1 - a + x_star) 0 x_star lamStar -
      scalarLogDualObj rMax (1 - a + x) 0 x lamStar =
      -lamStar * Real.log (((1 + x_star * e) * (1 - a + x)) /
        ((1 - a + x_star) * (1 + x * e))) := by
    rw [scalarLogDualObj_def, scalarLogDualObj_def]; simp only [mul_zero, sub_zero]
    have hlog_sub : Real.log ((1 + x_star * e) / (1 - a + x_star)) -
        Real.log ((1 + x * e) / (1 - a + x)) =
        Real.log (((1 + x_star * e) * (1 - a + x)) / ((1 - a + x_star) * (1 + x * e))) := by
      rw [← Real.log_div (div_pos h1xse_pos hd_xs_pos).ne' (div_pos h1xe_pos hd_x_pos).ne']
      congr 1; field_simp [hd_xs_pos.ne', h1xe_pos.ne', hd_x_pos.ne']
    rw [← hlog_sub]; ring
  have hstep1 : lamStar * (1 - ((1 + x_star * e) * (1 - a + x)) /
      ((1 - a + x_star) * (1 + x * e))) ≤
      scalarLogDualObj rMax (1 - a + x_star) 0 x_star lamStar -
        scalarLogDualObj rMax (1 - a + x) 0 x lamStar := by
    rw [hdiff_eq]
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (div_pos (mul_pos h1xse_pos hd_x_pos) (mul_pos hd_xs_pos h1xe_pos))) hlam_pos.le]
  have hfrac_id : 1 - ((1 + x_star * e) * (1 - a + x)) / ((1 - a + x_star) * (1 + x * e)) =
      (1 - (1 - a) * e) * (x_star - x) / ((1 - a + x_star) * (1 + x * e)) := by
    rw [one_sub_div (mul_pos hd_xs_pos h1xe_pos).ne']; congr 1; ring
  have h1xe_le3 : 1 + x * e ≤ 3 := by
    have he_le1 : e ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrMax.le) hlam_pos.le)
    nlinarith
  have hfrac_ge : (cLo * (x_star - x)) / 9 ≤
      (1 - (1 - a) * e) * (x_star - x) / ((1 - a + x_star) * (1 + x * e)) := by
    have hdiv1 := le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1e_lower
        (sub_nonneg.mpr hxx)) (by positivity : (0 : ℝ) ≤ (1 - a + x_star) * 3))
      (div_le_div_of_nonneg_left (mul_nonneg (by linarith [mul_pos hcLo hd_xs_pos])
        (sub_nonneg.mpr hxx)) (mul_pos hd_xs_pos h1xe_pos)
        (mul_le_mul_of_nonneg_left h1xe_le3 hd_xs_pos.le))
    have hcancel : ((cLo * (1 - a + x_star) / 3) * (x_star - x)) / ((1 - a + x_star) * 3) =
        (cLo * (x_star - x)) / 9 := by field_simp [hd_xs_pos.ne']; ring
    linarith
  have hstep2 : ((x_star - x) * cLo / 9) * (rMax * lamLowerFactorVary cHi) ≤
      scalarLogDualObj rMax (1 - a + x_star) 0 x_star lamStar -
        scalarLogDualObj rMax (1 - a + x) 0 x lamStar := by
    have h1 := mul_le_mul hlam_lo le_rfl (by positivity : 0 ≤ (cLo * (x_star - x)) / 9)
      hlam_pos.le
    have h2 := mul_le_mul_of_nonneg_left hfrac_ge hlam_pos.le
    rw [hfrac_id] at hstep1; linarith
  have hsqrt_ge : 1 ≤ Real.sqrt 2 * Real.sqrt (1 + x_star / 2 - a) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hdiv_le : ((x_star - x) * cLo / (9 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
      Real.sqrt (1 + x_star / 2 - a) ≤
      ((x_star - x) * cLo / 9) * (rMax * lamLowerFactorVary cHi) := by
    rw [show ((x_star - x) * cLo / (9 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
        Real.sqrt (1 + x_star / 2 - a) =
        (((x_star - x) * cLo / 9) * (rMax * lamLowerFactorVary cHi)) /
          (Real.sqrt 2 * Real.sqrt (1 + x_star / 2 - a)) by ring]
    exact div_le_self (mul_nonneg (by positivity)
      (mul_nonneg hrMax.le (lamLowerFactorVary_pos hcHi).le)) hsqrt_ge
  exact le_trans hdiv_le hstep2

private lemma inter_sub_symmDiff_eq' {N K : ℕ} {S_star S : Finset (Fin N)}
    (hS_star : S_star.card = K) (hS : S.card = K) :
    ((K : ℝ) - ((S ∩ S_star).card : ℝ)) = (symmDiffCard S_star S : ℝ) / 2 := by
  have hsymm := symmDiffCard_eq_add_sub_two_mul_inter S_star S
  rw [Finset.inter_comm, hS_star, hS] at hsymm
  have hreal : (symmDiffCard S_star S : ℝ) + 2 * ((S ∩ S_star).card : ℝ) =
      (K : ℝ) + (K : ℝ) := by exact_mod_cast hsymm
  linarith

private lemma symmDiffCard_le_of_inter_eq' {N K : ℕ} {S_star S S_tilde : Finset (Fin N)}
    (hS : S.card ≤ K) (hT : S_tilde.card = K) (hinter : S_tilde ∩ S_star = S ∩ S_star) :
    symmDiffCard S_star S ≤ symmDiffCard S_star S_tilde := by
  have h1 := symmDiffCard_eq_add_sub_two_mul_inter S_star S
  have h2 := symmDiffCard_eq_add_sub_two_mul_inter S_star S_tilde
  rw [Finset.inter_comm S_star S, ← hinter, Finset.inter_comm S_tilde S_star] at h1; omega

private lemma subOpt_vary_ge_symmDiff_core {N K : ℕ} {r v : Fin N → ℝ}
    {rMax eps ρ₀ cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hρ₀ : 0 < ρ₀) (ha_lo : cLo ≤ aDagger (vTot v) ρ₀) (ha_hi : aDagger (vTot v) ρ₀ ≤ 1 - cHi)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps) (heps1 : (K : ℝ) * eps ≤ 1)
    (hr : ∀ i, 0 ≤ r i) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {S_star S : Finset (Fin N)} (hS_star_card : S_star.card = K) (hS_card : S.card = K)
    (hopt : IsOptAssortment (varyingRobustRevenue r v hv ρ₀) K S_star)
    (hattr_star : attrSum v S_star = 1 + (K : ℝ) * eps)
    (heq_S : ∀ lam : ℝ, varyingDualObj r v (vTot v) ρ₀ S lam =
      scalarLogDualObj rMax (1 - aDagger (vTot v) ρ₀ + (1 + ((S ∩ S_star).card : ℝ) * eps)) 0
        (1 + ((S ∩ S_star).card : ℝ) * eps) lam)
    (heq_star : ∀ lam : ℝ, varyingDualObj r v (vTot v) ρ₀ S_star lam =
      scalarLogDualObj rMax (1 - aDagger (vTot v) ρ₀ + (1 + (K : ℝ) * eps)) 0
        (1 + (K : ℝ) * eps) lam)
    (hbounds : ∀ lamStar ∈ Set.Icc 0 (varyingDualBound rMax v (vTot v) ρ₀ S),
      (∀ lam ∈ Set.Icc 0 (varyingDualBound rMax v (vTot v) ρ₀ S),
        varyingDualObj r v (vTot v) ρ₀ S lam ≤ varyingDualObj r v (vTot v) ρ₀ S lamStar) →
      rMax * lamLowerFactorVary cHi ≤ lamStar ∧
        lamStar ≤ rMax / Real.log ((2 + (K : ℝ) * eps) /
          (2 + (K : ℝ) * eps - aDagger (vTot v) ρ₀))) :
    ((eps * cLo / (18 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
        Real.sqrt (1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀)) *
        (symmDiffCard S_star S : ℝ) ≤
      subOpt (varyingRobustRevenue r v hv ρ₀) K S := by
  have ha_lt1 : aDagger (vTot v) ρ₀ < 1 := by linarith
  rw [subOpt_eq_sub hopt]
  obtain ⟨lamStar, hlamStar, hlam_eq⟩ :=
    exists_mem_Icc_varyingDualObj_eq hr hrMax.le hrm hv hρ₀ ha_lt1 S
  obtain ⟨hlam_lo, hlam_hi⟩ := hbounds lamStar hlamStar fun lam hlam ↦ by
    rw [hlam_eq, varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀.le ha_lt1 S, pr2bvObj_def]
    exact le_csSup (bddAbove_varyingDualObj hrMax.le hrm hv (vTot_nonneg hv) hρ₀.le ha_lt1 S)
      ⟨lam, hlam.1, rfl⟩
  have hstar_ge : varyingDualObj r v (vTot v) ρ₀ S_star lamStar ≤
      varyingRobustRevenue r v hv ρ₀ S_star := by
    rw [varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀.le ha_lt1 S_star, pr2bvObj_def]
    exact le_csSup (bddAbove_varyingDualObj hrMax.le hrm hv (vTot_nonneg hv) hρ₀.le ha_lt1 S_star)
      ⟨lamStar, hlamStar.1, rfl⟩
  let x : ℝ := 1 + ((S ∩ S_star).card : ℝ) * eps; let x_star : ℝ := 1 + (K : ℝ) * eps
  have hinter_le : ((S ∩ S_star).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (hS_card ▸ Finset.card_le_card Finset.inter_subset_left)
  have hx1 : 1 ≤ x := by
    dsimp only [x]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (S ∩ S_star).card) heps0]
  have hxx : x ≤ x_star := by
    dsimp only [x, x_star]; linarith [mul_le_mul_of_nonneg_right hinter_le heps0]
  have hlam_hi' :
      lamStar ≤ rMax / Real.log ((1 + x_star) / (1 - aDagger (vTot v) ρ₀ + x_star)) := by
    convert hlam_hi using 3; dsimp only [x_star]; ring
  have hgap := scalar_subOpt_vary_ge_diff hcLo hcHi ha_lo ha_hi hrMax hx1 hxx
    (by dsimp only [x_star]; linarith) hlam_lo hlam_hi'
  have hx_diff : (x_star - x) * cLo / (9 * Real.sqrt 2) =
      (eps * cLo / (18 * Real.sqrt 2)) * (symmDiffCard S_star S : ℝ) := by
    have hdiff : x_star - x = ((K : ℝ) - ((S ∩ S_star).card : ℝ)) * eps := by
      dsimp only [x, x_star]; ring
    rw [hdiff, inter_sub_symmDiff_eq' hS_star_card hS_card]; ring
  have hRHS : scalarLogDualObj rMax (1 - aDagger (vTot v) ρ₀ + x_star) 0 x_star lamStar -
      scalarLogDualObj rMax (1 - aDagger (vTot v) ρ₀ + x) 0 x lamStar =
      varyingDualObj r v (vTot v) ρ₀ S_star lamStar - varyingRobustRevenue r v hv ρ₀ S := by
    dsimp only [x, x_star]; rw [← heq_star lamStar, ← heq_S lamStar, hlam_eq]
  have hdenom_eq : 1 + x_star / 2 - aDagger (vTot v) ρ₀ =
      1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀ := by dsimp only [x_star]; rw [hattr_star]
  rw [hx_diff, hRHS, hdenom_eq] at hgap
  calc ((eps * cLo / (18 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
        Real.sqrt (1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀)) *
        (symmDiffCard S_star S : ℝ)
      = ((eps * cLo / (18 * Real.sqrt 2)) * (symmDiffCard S_star S : ℝ)) *
          (rMax * lamLowerFactorVary cHi) /
          Real.sqrt (1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀) := by ring
    _ ≤ varyingRobustRevenue r v hv ρ₀ S_star - varyingRobustRevenue r v hv ρ₀ S := by linarith

private lemma subOpt_vary_ge_of_tilde {N K : ℕ} {obj : Finset (Fin N) → ℝ}
    {eps rMax cLo cHi denom : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hrMax : 0 < rMax)
    (heps0 : 0 ≤ eps) {S_star S S_tilde : Finset (Fin N)}
    (hS : S.card ≤ K) (hT : S_tilde.card = K) (hinter : S_tilde ∩ S_star = S ∩ S_star)
    (hrev_le : obj S ≤ obj S_tilde)
    (hsub_ge : ((eps * cLo / (18 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
        Real.sqrt denom) * (symmDiffCard S_star S_tilde : ℝ) ≤ subOpt obj K S_tilde) :
    ((eps * cLo / (18 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
        Real.sqrt denom) * (symmDiffCard S_star S : ℝ) ≤ subOpt obj K S := by
  have hcoeff_nn : 0 ≤ (eps * cLo / (18 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
      Real.sqrt denom :=
    div_nonneg (mul_nonneg (div_nonneg (mul_nonneg heps0 hcLo.le) (by positivity))
      (mul_nonneg hrMax.le (lamLowerFactorVary_pos hcHi).le)) (Real.sqrt_nonneg _)
  have hmono_symm := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (symmDiffCard_le_of_inter_eq' hS hT hinter) :
      (symmDiffCard S_star S : ℝ) ≤ (symmDiffCard S_star S_tilde : ℝ)) hcoeff_nn
  have hsub_le : subOpt obj K S_tilde ≤ subOpt obj K S := by rw [subOpt_def, subOpt_def]; linarith
  exact le_trans hmono_symm (le_trans hsub_ge hsub_le)

/-- Symmetric-difference suboptimality lower bound for `hardDivParams` under Example 2
(`eq:_proof_lower_bound_new_2`) on `K`-subsets `S ⊆ [4K]`. -/
theorem subOpt_hardDiv_varying_ge_symmDiff {N K : ℕ} (hK : 0 < K)
    {rMax eps ρ₀ cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hρ₀ : 0 < ρ₀)
    {S_star S : Finset (Fin N)}
    (ha_lo : cLo ≤ aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀)
    (ha_hi : aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀ ≤ 1 - cHi)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps) (heps1 : (K : ℝ) * eps ≤ 1)
    (hS_star_card : S_star.card = K) (hS_star_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    (hS_card : S.card = K) (hS_sub : ∀ i ∈ S, i.1 < 4 * K)
    {hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i} :
    ((eps * cLo / (18 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
        Real.sqrt (1 + attrSum (hardDivAttr N K eps S_star) S_star / 2 -
          aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀)) *
        (symmDiffCard S_star S : ℝ) ≤
      subOpt (varyingRobustRevenue (hardDivRev N K rMax S_star)
        (hardDivAttr N K eps S_star) hv ρ₀) K S := by
  have ha_lt1 : aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀ < 1 := by linarith
  refine subOpt_vary_ge_symmDiff_core hcLo hcHi hρ₀ ha_lo ha_hi hrMax heps0 heps1
    (fun i ↦ hardDivRev_nonneg hrMax.le S_star i) (fun i ↦ hardDivRev_le hrMax.le S_star i)
    hv hS_star_card hS_card
    (isOptAssortment_hardDiv_varying hK hrMax.le heps0 hρ₀.le hS_star_card hS_star_sub ha_lt1)
    (attrSum_hardDiv_star hK eps hS_star_card)
    (fun lam ↦ varyingDualObj_hardDiv_eq_scalarLogDualObj hK hv ha_lt1 hS_star_sub hS_card
      hS_sub lam)
    (fun lam ↦ by
      rw [varyingDualObj_hardDiv_eq_scalarLogDualObj hK hv ha_lt1 hS_star_sub hS_star_card
        hS_star_sub lam, Finset.inter_self, hS_star_card])
    (fun lamStar hlamStar hmax ↦ hardDiv_varyingDual_opt_bounds hK hcLo hcHi ha_lo ha_hi hrMax
      heps0 heps1 hS_star_sub hS_card hS_sub hlamStar hmax)

/-- Symmetric-difference suboptimality lower bound for `hardDivParams` under Example 2 extended
to any assortment `S` with `|S| ≤ K` via `S_tilde`. -/
theorem subOpt_hardDiv_varying_ge_symmDiff_of_card_le {N K : ℕ} (hK : 0 < K) (hN : 4 * K ≤ N)
    {rMax eps ρ₀ cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hρ₀ : 0 < ρ₀)
    {S_star S : Finset (Fin N)}
    (ha_lo : cLo ≤ aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀)
    (ha_hi : aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀ ≤ 1 - cHi)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps) (heps1 : (K : ℝ) * eps ≤ 1)
    (hS_star_card : S_star.card = K) (hS_star_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    (hS : S.card ≤ K) {hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i} :
    ((eps * cLo / (18 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
        Real.sqrt (1 + attrSum (hardDivAttr N K eps S_star) S_star / 2 -
          aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀)) *
        (symmDiffCard S_star S : ℝ) ≤
      subOpt (varyingRobustRevenue (hardDivRev N K rMax S_star)
        (hardDivAttr N K eps S_star) hv ρ₀) K S := by
  have ha_lt1 : aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀ < 1 := by linarith
  obtain ⟨S_tilde, hT_card, hT_sub, hT_inter, hrev_le⟩ :=
    varyingRobustRevenue_hardDiv_le_tilde hK hN hrMax.le heps0 hρ₀.le hS_star_card hS_star_sub
      ha_lt1 hS
  exact subOpt_vary_ge_of_tilde hcLo hcHi hrMax heps0 hS hT_card hT_inter hrev_le
    (subOpt_hardDiv_varying_ge_symmDiff hK hcLo hcHi hρ₀ ha_lo ha_hi hrMax heps0 heps1
      hS_star_card hS_star_sub hT_card hT_sub (hv := hv))

/-- Symmetric-difference suboptimality lower bound for `hardUniParams` under Example 2
(`eq:_proof_lower_bound_new_uniform_2`) on `K`-subsets `S`. -/
theorem subOpt_hardUni_varying_ge_symmDiff {N K : ℕ} (hK : 0 < K)
    {rMax eps' ρ₀ cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hρ₀ : 0 < ρ₀)
    {S_star S : Finset (Fin N)}
    (ha_lo : cLo ≤ aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀)
    (ha_hi : aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀ ≤ 1 - cHi)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps') (heps1 : (K : ℝ) * eps' ≤ 1)
    (hS_star_card : S_star.card = K) (hS_card : S.card = K)
    {hv : ∀ i, 0 ≤ hardUniAttr N K eps' S_star i} :
    ((eps' * cLo / (18 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
        Real.sqrt (1 + attrSum (hardUniAttr N K eps' S_star) S_star / 2 -
          aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀)) *
        (symmDiffCard S_star S : ℝ) ≤
      subOpt (varyingRobustRevenue (hardUniRev N rMax)
        (hardUniAttr N K eps' S_star) hv ρ₀) K S := by
  have ha_lt1 : aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀ < 1 := by linarith
  refine subOpt_vary_ge_symmDiff_core hcLo hcHi hρ₀ ha_lo ha_hi hrMax heps0 heps1
    (fun i ↦ by rw [hardUniRev_def]; exact hrMax.le) (fun i ↦ by rw [hardUniRev_def])
    hv hS_star_card hS_card
    (isOptAssortment_hardUni_varying hrMax.le heps0 hρ₀.le hS_star_card ha_lt1)
    (attrSum_hardUni_star hK eps' hS_star_card)
    (fun lam ↦ varyingDualObj_hardUni_eq_scalarLogDualObj hK hv ha_lt1 hS_card lam)
    (fun lam ↦ by
      rw [varyingDualObj_hardUni_eq_scalarLogDualObj hK hv ha_lt1 hS_star_card lam,
        Finset.inter_self, hS_star_card])
    (fun lamStar hlamStar hmax ↦ hardUni_varyingDual_opt_bounds hK hcLo hcHi ha_lo ha_hi hrMax
      heps0 heps1 hS_card hlamStar hmax)

/-- Symmetric-difference suboptimality lower bound for `hardUniParams` under Example 2 extended
to any assortment `S` with `|S| ≤ K` via `S_tilde`. -/
theorem subOpt_hardUni_varying_ge_symmDiff_of_card_le {N K : ℕ} (hK : 0 < K) (hN : 4 * K ≤ N)
    {rMax eps' ρ₀ cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hρ₀ : 0 < ρ₀)
    {S_star S : Finset (Fin N)}
    (ha_lo : cLo ≤ aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀)
    (ha_hi : aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀ ≤ 1 - cHi)
    (hrMax : 0 < rMax) (heps0 : 0 ≤ eps') (heps1 : (K : ℝ) * eps' ≤ 1)
    (hS_star_card : S_star.card = K) (hS_star_sub : ∀ i ∈ S_star, i.1 < 4 * K)
    (hS : S.card ≤ K) {hv : ∀ i, 0 ≤ hardUniAttr N K eps' S_star i} :
    ((eps' * cLo / (18 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
        Real.sqrt (1 + attrSum (hardUniAttr N K eps' S_star) S_star / 2 -
          aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀)) *
        (symmDiffCard S_star S : ℝ) ≤
      subOpt (varyingRobustRevenue (hardUniRev N rMax)
        (hardUniAttr N K eps' S_star) hv ρ₀) K S := by
  have ha_lt1 : aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀ < 1 := by linarith
  obtain ⟨S_tilde, hT_card, _, hT_inter, hrev_le⟩ :=
    varyingRobustRevenue_hardUni_le_tilde hK hN hrMax.le hρ₀.le hS_star_card hS_star_sub
      ha_lt1 hS
  exact subOpt_vary_ge_of_tilde hcLo hcHi hrMax heps0 hS hT_card hT_inter hrev_le
    (subOpt_hardUni_varying_ge_symmDiff hK hcLo hcHi hρ₀ ha_lo ha_hi hrMax heps0 heps1
      hS_star_card hT_card (hv := hv))

end Step21VaryingAndSubopt

section LowerBoundsVaryMain

/-- Universal positive lower-bound constant for Theorem 4 (`thm:_lower_bound_new_1`):
`cLBVary cLo cHi = (1 / 2304) * √(packingConst / 10) * cLo * lamLowerFactorVary cHi`. -/
noncomputable def cLBVary (cLo cHi : ℝ) : ℝ :=
  (1 / 2304 : ℝ) * Real.sqrt (packingConst / 10) * cLo * lamLowerFactorVary cHi

lemma cLBVary_def (cLo cHi : ℝ) :
    cLBVary cLo cHi =
      (1 / 2304 : ℝ) * Real.sqrt (packingConst / 10) * cLo * lamLowerFactorVary cHi := by rfl

lemma cLBVary_pos {cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi) : 0 < cLBVary cLo cHi := by
  rw [cLBVary_def]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos packingConst_pos
    (by norm_num)))) hcLo) (lamLowerFactorVary_pos hcHi)

private lemma mul_sqrt_packing_le_one {K nMin : ℕ} (hn_pos : 0 < nMin) (hn : K ^ 2 ≤ nMin) :
    (K : ℝ) * Real.sqrt (packingConst / (80 * (nMin : ℝ))) ≤ 1 := by
  have hn_real_pos : (0 : ℝ) < nMin := Nat.cast_pos.mpr hn_pos
  have hK2_le : (K : ℝ) ^ 2 ≤ (nMin : ℝ) := by exact_mod_cast hn
  have hsq : ((K : ℝ) * Real.sqrt (packingConst / (80 * (nMin : ℝ)))) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg packingConst_pos.le (by positivity))]
    calc (K : ℝ) ^ 2 * (packingConst / (80 * (nMin : ℝ)))
        ≤ (nMin : ℝ) * ((1 / 4 : ℝ) / (80 * (nMin : ℝ))) := mul_le_mul hK2_le
          (div_le_div_of_nonneg_right packingConst_le_quarter (by positivity))
          (div_nonneg packingConst_pos.le (by positivity)) (by positivity)
      _ = 1 / 320 := by field_simp [hn_real_pos.ne']; ring
      _ ≤ 1 ^ 2 := by norm_num
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K)
    (Real.sqrt_nonneg (packingConst / (80 * (nMin : ℝ))))]

private lemma minimax_ciInf_ciSup_ge' {N : ℕ} {X : Type*} (ℱ : Finset (Finset (Fin N)))
    (hℱ : ℱ.Nonempty) (feasible : (X → Finset (Fin N)) → Prop) (hempty : feasible fun _ ↦ ∅)
    (risk : (X → Finset (Fin N)) → Finset (Fin N) → ℝ)
    (hrisk_nn : ∀ π, feasible π → ∀ S_star ∈ ℱ, 0 ≤ risk π S_star)
    {B : ℝ} (hbound : ∀ π, feasible π → ∃ S_star ∈ ℱ, B ≤ risk π S_star) :
    B ≤ ⨅ π : {π : X → Finset (Fin N) // feasible π}, ⨆ S_star : ↥ℱ, risk π.1 S_star.1 := by
  let _ : Nonempty {π : X → Finset (Fin N) // feasible π} := ⟨⟨fun _ ↦ ∅, hempty⟩⟩
  have hbdd_below : BddBelow (Set.range fun π : {π : X → Finset (Fin N) // feasible π} ↦
      ⨆ S_star : ↥ℱ, risk π.1 S_star.1) := by
    refine ⟨0, ?_⟩; rintro _ ⟨π, rfl⟩; obtain ⟨S₀, hS₀⟩ := id hℱ
    exact le_trans (hrisk_nn π.1 π.2 S₀ hS₀)
      (le_ciSup (Set.finite_range fun S_star : ↥ℱ ↦ risk π.1 S_star.1).bddAbove ⟨S₀, hS₀⟩)
  refine le_ciInf fun π ↦ ?_
  obtain ⟨S_star, hS_mem, hS_ge⟩ := hbound π.1 π.2
  exact le_trans hS_ge
    (le_ciSup (Set.finite_range fun S_star : ↥ℱ ↦ risk π.1 S_star.1).bddAbove ⟨S_star, hS_mem⟩)

private lemma thm_lower_bound_new_1_family_core {N K nMin : ℕ}
    (hn_pos : 0 < nMin) (ℱ : Finset (Finset (Fin N))) (hℱ_ne : ℱ.Nonempty)
    (S_seq : Fin (4 * K * nMin) → Finset (Fin N))
    (attr : Finset (Fin N) → Fin N → ℝ) (hattr_nn : ∀ S_star i, 0 ≤ attr S_star i)
    (rev : Finset (Fin N) → Fin N → ℝ)
    {eps rMax cLo cHi vTotVal rate ρ₀ : ℝ} (heps_pos : 0 < eps) (hrMax : 0 < rMax)
    (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hvTot : ∀ S_star ∈ ℱ, vTot (attr S_star) = vTotVal)
    (hattr_star : ∀ S_star ∈ ℱ, attrSum (attr S_star) S_star = 1 + (K : ℝ) * eps)
    (hρ_range : ∀ S_star ∈ ℱ,
      cLo < 1 + vTot (attr S_star) ∧
      Real.log ((1 + vTot (attr S_star)) / (1 + vTot (attr S_star) - cLo)) ≤ ρ₀ ∧
      ρ₀ ≤ Real.log ((1 + vTot (attr S_star)) / (cHi + vTot (attr S_star))))
    (hopt : ∀ S_star ∈ ℱ, 0 < ρ₀ → aDagger (vTot (attr S_star)) ρ₀ < 1 →
      IsOptAssortment (varyingRobustRevenue (rev S_star) (attr S_star) (hattr_nn S_star) ρ₀)
        K S_star)
    (hminimax : ∀ π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N),
      (∀ D, (π D).card ≤ K) → ∃ S_star ∈ ℱ,
        (1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * rate / (eps * Real.sqrt (nMin : ℝ)) ≤
          ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
            (datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
              (symmDiffCard S_star (π D) : ℝ))
    (hsub_pt : ∀ S_star ∈ ℱ, cLo ≤ aDagger (vTot (attr S_star)) ρ₀ →
      aDagger (vTot (attr S_star)) ρ₀ ≤ 1 - cHi → 0 < ρ₀ → ∀ S : Finset (Fin N), S.card ≤ K →
      ((eps * cLo / (18 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) /
          Real.sqrt (1 + attrSum (attr S_star) S_star / 2 - aDagger (vTot (attr S_star)) ρ₀)) *
          (symmDiffCard S_star S : ℝ) ≤
        subOpt (varyingRobustRevenue (rev S_star) (attr S_star) (hattr_nn S_star) ρ₀) K S) :
    0 < ρ₀ ∧
    (∀ S_star ∈ ℱ, aDagger (vTot (attr S_star)) ρ₀ < 1 ∧
      IsOptAssortment (varyingRobustRevenue (rev S_star) (attr S_star) (hattr_nn S_star) ρ₀)
        K S_star) ∧
    (∀ π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N),
      (∀ D, (π D).card ≤ K) → ∃ S_star ∈ ℱ,
        cLBVary cLo cHi * rMax * rate /
            (Real.sqrt (1 + attrSum (attr S_star) S_star / 2 - aDagger (vTot (attr S_star)) ρ₀) *
              Real.sqrt (nMin : ℝ)) ≤
          ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
            (datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
              subOpt (varyingRobustRevenue (rev S_star) (attr S_star) (hattr_nn S_star) ρ₀)
                K (π D)) ∧
    cLBVary cLo cHi * rMax * rate /
        (Real.sqrt (1 + (1 + (K : ℝ) * eps) / 2 - aDagger vTotVal ρ₀) *
          Real.sqrt (nMin : ℝ)) ≤
      ⨅ π : {π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N) // ∀ D, (π D).card ≤ K},
        ⨆ S_star : ↥ℱ,
          ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
            (datasetMeasure (attr S_star.1) (hattr_nn S_star.1) S_seq {D}).toReal *
              subOpt (varyingRobustRevenue (rev S_star.1) (attr S_star.1) (hattr_nn S_star.1) ρ₀)
                K (π.1 D) := by
  obtain ⟨S₀, hS₀_mem⟩ := id hℱ_ne
  obtain ⟨hcLo_lt₀, hρ_lo₀, hρ_hi₀⟩ := hρ_range S₀ hS₀_mem
  obtain ⟨_, _, hρ₀_pos, _⟩ := aDagger_bounds_of_log_Icc
    (vTot_nonneg (hattr_nn S₀)) hcLo hcLo_lt₀ hcHi hρ_lo₀ hρ_hi₀
  have ha_star : ∀ S_star ∈ ℱ,
      cLo ≤ aDagger (vTot (attr S_star)) ρ₀ ∧
        aDagger (vTot (attr S_star)) ρ₀ ≤ 1 - cHi ∧
        aDagger (vTot (attr S_star)) ρ₀ < 1 := fun S_star hS_mem ↦ by
    obtain ⟨hcLo_lt, hρ_lo, hρ_hi⟩ := hρ_range S_star hS_mem
    obtain ⟨h1, h2, _, h4⟩ := aDagger_bounds_of_log_Icc
      (vTot_nonneg (hattr_nn S_star)) hcLo hcLo_lt hcHi hρ_lo hρ_hi
    exact ⟨h1, h2, h4⟩
  have hbound_all : ∀ π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N),
      (∀ D, (π D).card ≤ K) → ∃ S_star ∈ ℱ,
        cLBVary cLo cHi * rMax * rate /
            (Real.sqrt (1 + attrSum (attr S_star) S_star / 2 -
              aDagger (vTot (attr S_star)) ρ₀) * Real.sqrt (nMin : ℝ)) ≤
          ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
            (datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
              subOpt (varyingRobustRevenue (rev S_star) (attr S_star) (hattr_nn S_star) ρ₀)
                K (π D) := fun π hπ ↦ by
    obtain ⟨S_star, hS_mem, hS_symm⟩ := hminimax π hπ
    refine ⟨S_star, hS_mem, ?_⟩
    obtain ⟨ha_lo, ha_hi, _⟩ := ha_star S_star hS_mem
    let D_sq := Real.sqrt (1 + attrSum (attr S_star) S_star / 2 - aDagger (vTot (attr S_star)) ρ₀)
    let A := (eps * cLo / (18 * Real.sqrt 2)) * (rMax * lamLowerFactorVary cHi) / D_sq
    have hA_nn : 0 ≤ A := div_nonneg (mul_nonneg (div_nonneg (mul_nonneg heps_pos.le hcLo.le)
      (by positivity)) (mul_nonneg hrMax.le (lamLowerFactorVary_pos hcHi).le))
      (Real.sqrt_nonneg _)
    have hsum_le : A * ∑ D, (datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
          (symmDiffCard S_star (π D) : ℝ) ≤
        ∑ D, (datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
          subOpt (varyingRobustRevenue (rev S_star) (attr S_star) (hattr_nn S_star) ρ₀)
            K (π D) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun D _ ↦ ?_
      rw [← mul_assoc, mul_comm A _, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsub_pt S_star hS_mem ha_lo ha_hi hρ₀_pos (π D) (hπ D))
        ENNReal.toReal_nonneg
    have hsq_pos : 0 < Real.sqrt (nMin : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have hsqrt10 :
        Real.sqrt (packingConst / 5) / Real.sqrt 2 = Real.sqrt (packingConst / 10) := by
      rw [← Real.sqrt_div (div_nonneg packingConst_pos.le (by norm_num))]; congr 1; ring
    have hconst_eq : cLBVary cLo cHi * rMax * rate / (D_sq * Real.sqrt (nMin : ℝ)) =
        A * ((1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * rate /
          (eps * Real.sqrt (nMin : ℝ))) := by
      rw [cLBVary_def, ← hsqrt10]; dsimp only [A]
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      by_cases hD0 : D_sq = 0
      · simp [hD0]
      · field_simp [heps_pos.ne', hsq_pos.ne', hsqrt2_ne, hD0]; ring
    rw [hconst_eq]; exact le_trans (mul_le_mul_of_nonneg_left hS_symm hA_nn) hsum_le
  refine ⟨hρ₀_pos, fun S_star hS_mem ↦
      ⟨(ha_star S_star hS_mem).2.2, hopt S_star hS_mem hρ₀_pos (ha_star S_star hS_mem).2.2⟩,
    hbound_all, ?_⟩
  refine minimax_ciInf_ciSup_ge' ℱ hℱ_ne (fun π ↦ ∀ D, (π D).card ≤ K) (fun _ ↦ by simp)
    (fun π S_star ↦ ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
      (datasetMeasure (attr S_star) (hattr_nn S_star) S_seq {D}).toReal *
        subOpt (varyingRobustRevenue (rev S_star) (attr S_star) (hattr_nn S_star) ρ₀) K (π D))
    (fun π hπ S_star _ ↦ Finset.sum_nonneg fun D _ ↦
      mul_nonneg ENNReal.toReal_nonneg (subOpt_nonneg _ (hπ D)))
    fun π hπ ↦ ?_
  obtain ⟨S_star, hS_mem, hS_ge⟩ := hbound_all π hπ
  rw [hvTot S_star hS_mem, hattr_star S_star hS_mem] at hS_ge
  exact ⟨S_star, hS_mem, hS_ge⟩

/-- **Theorem 4 (Non-uniform revenue minimax lower bound for Example 2,
`thm:_lower_bound_new_1`)**:
for `K ≥ constLowerBoundMinK`, `5 * K ≤ N`, `K ^ 2 ≤ nMin`, `rMax > 0`, and `cLo, cHi > 0`, there
exist an offline dataset `S_seq` of `K`-sized assortments and a nonempty packing family `ℱ` of
`K`-subsets of `[4K]` (with constant `vTot` and `attrSum` across `ℱ`, and `obsCount = nMin`
for `i ∈ S_star`) such that for every `ρ₀` in the logarithmic interval
`[log((1 + vTot) / (1 + vTot - cLo)), log((1 + vTot) / (cHi + vTot))]`, `S_star` is optimal and
every cardinality-feasible estimator incurs expected suboptimality at least
`cLBVary cLo cHi * rMax * K / (√(1 + v(S_star)/2 - a†) * √nMin)` on some instance in `ℱ`. -/
theorem thm_lower_bound_new_1_nonuniform {N K nMin : ℕ}
    (hK : constLowerBoundMinK ≤ K) (hN : 5 * K ≤ N) (hn : K ^ 2 ≤ nMin)
    {rMax cLo cHi : ℝ} (hrMax : 0 < rMax) (hcLo : 0 < cLo) (hcHi : 0 < cHi) :
    ∃ (S_seq : Fin (4 * K * nMin) → Finset (Fin N))
      (ℱ : Finset (Finset (Fin N))) (eps : ℝ) (heps : 0 < eps),
      (∀ k, (S_seq k).card = K) ∧ ℱ.Nonempty ∧
      (∀ S_star ∈ ℱ, S_star.card = K ∧ (∀ i ∈ S_star, i.1 < 4 * K) ∧
        (∀ i ∈ S_star, obsCount S_seq i = nMin) ∧
        vTot (hardDivAttr N K eps S_star) = 4 + (K : ℝ) * eps + ((N - 4 * K : ℕ) : ℝ) ∧
        attrSum (hardDivAttr N K eps S_star) S_star = 1 + (K : ℝ) * eps) ∧
      ∀ ρ₀ : ℝ,
        (∀ S_star ∈ ℱ, cLo < 1 + vTot (hardDivAttr N K eps S_star) ∧
          Real.log ((1 + vTot (hardDivAttr N K eps S_star)) /
              (1 + vTot (hardDivAttr N K eps S_star) - cLo)) ≤ ρ₀ ∧
          ρ₀ ≤ Real.log ((1 + vTot (hardDivAttr N K eps S_star)) /
              (cHi + vTot (hardDivAttr N K eps S_star)))) →
        0 < ρ₀ ∧
        (∀ S_star ∈ ℱ, aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀ < 1 ∧
          IsOptAssortment (varyingRobustRevenue (hardDivRev N K rMax S_star)
            (hardDivAttr N K eps S_star) (hardDivAttr_nonneg heps.le S_star) ρ₀) K S_star) ∧
        (∀ π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N), (∀ D, (π D).card ≤ K) →
          ∃ S_star ∈ ℱ,
            cLBVary cLo cHi * rMax * (K : ℝ) /
                (Real.sqrt (1 + attrSum (hardDivAttr N K eps S_star) S_star / 2 -
                  aDagger (vTot (hardDivAttr N K eps S_star)) ρ₀) * Real.sqrt (nMin : ℝ)) ≤
              ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
                (datasetMeasure (hardDivAttr N K eps S_star)
                    (hardDivAttr_nonneg heps.le S_star) S_seq {D}).toReal *
                  subOpt (varyingRobustRevenue (hardDivRev N K rMax S_star)
                    (hardDivAttr N K eps S_star) (hardDivAttr_nonneg heps.le S_star) ρ₀)
                    K (π D)) ∧
        cLBVary cLo cHi * rMax * (K : ℝ) /
            (Real.sqrt (1 + (1 + (K : ℝ) * eps) / 2 -
              aDagger (4 + (K : ℝ) * eps + ((N - 4 * K : ℕ) : ℝ)) ρ₀) *
              Real.sqrt (nMin : ℝ)) ≤
          ⨅ π : {π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N) //
              ∀ D, (π D).card ≤ K},
            ⨆ S_star : ↥ℱ, ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
              (datasetMeasure (hardDivAttr N K eps S_star.1)
                  (hardDivAttr_nonneg heps.le S_star.1) S_seq {D}).toReal *
                subOpt (varyingRobustRevenue (hardDivRev N K rMax S_star.1)
                  (hardDivAttr N K eps S_star.1) (hardDivAttr_nonneg heps.le S_star.1) ρ₀)
                  K (π.1 D) := by
  have hKpos : 0 < K := le_trans one_le_constLowerBoundMinK hK
  have hK_pack : packingMinK ≤ K := le_trans packingMinK_le_constLowerBoundMinK hK
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hn_pos : 0 < nMin := by omega
  let eps := Real.sqrt (packingConst / (80 * (nMin : ℝ)))
  have heps_pos : 0 < eps := Real.sqrt_pos.mpr
    (div_pos packingConst_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn_pos)))
  have heps1 : (K : ℝ) * eps ≤ 1 := mul_sqrt_packing_le_one hn_pos hn
  obtain ⟨ℱ, hcard, hsub, hsep, _, hlog⟩ :=
    exists_sparse_packing (N := N) (K := K) hKpos (by omega)
  have hℱ_ne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
  let S_seq := hardDatasetAssortments N K nMin hKpos hN hn_pos
  refine ⟨S_seq, ℱ, eps, heps_pos,
    fun k ↦ card_hardDatasetAssortments N K nMin hKpos hN hn_pos k, hℱ_ne,
    fun S_star hS_mem ↦ ⟨hcard S_star hS_mem, hsub S_star hS_mem,
      fun i hi ↦ obsCount_hardDatasetAssortments N K nMin hKpos hN hn_pos
        (hsub S_star hS_mem i hi),
      vTot_hardDiv hKpos (by omega) eps (hcard S_star hS_mem) (hsub S_star hS_mem),
      attrSum_hardDiv_star hKpos eps (hcard S_star hS_mem)⟩,
    fun ρ₀ hρ_range ↦ thm_lower_bound_new_1_family_core hn_pos ℱ hℱ_ne S_seq
      (hardDivAttr N K eps) (hardDivAttr_nonneg heps_pos.le) (hardDivRev N K rMax)
      heps_pos hrMax hcLo hcHi
      (fun S_star hS_mem ↦ vTot_hardDiv hKpos (by omega) eps (hcard S_star hS_mem)
        (hsub S_star hS_mem))
      (fun S_star hS_mem ↦ attrSum_hardDiv_star hKpos eps (hcard S_star hS_mem)) hρ_range
      (fun S_star hS_mem hρ₀ ha ↦ isOptAssortment_hardDiv_varying hKpos hrMax.le heps_pos.le
        hρ₀.le (hcard S_star hS_mem) (hsub S_star hS_mem) ha)
      (fun π _ ↦ minimax_symmDiff_nonuniform_of_packing hK_pack hN hn_pos hsub hsep hlog rfl π)
      (fun S_star hS_mem ha_lo ha_hi hρ₀ S hS ↦
        subOpt_hardDiv_varying_ge_symmDiff_of_card_le hKpos (by omega) hcLo hcHi hρ₀
          ha_lo ha_hi hrMax heps_pos.le heps1 (hcard S_star hS_mem) (hsub S_star hS_mem) hS)⟩

/-- **Theorem 4 (Uniform revenue minimax lower bound for Example 2, `thm:_lower_bound_new_1`)**:
under the same parameter assumptions as `thm_lower_bound_new_1_nonuniform`, for uniform-revenue
hard instances `hardUniParams` (`∀ i, r i = rMax`), every cardinality-feasible estimator incurs
expected suboptimality at least
`cLBVary cLo cHi * rMax * √K / (√(1 + v(S_star)/2 - a†) * √nMin)` on some instance in `ℱ`. -/
theorem thm_lower_bound_new_1_uniform {N K nMin : ℕ}
    (hK : constLowerBoundMinK ≤ K) (hN : 5 * K ≤ N) (hn : K ^ 2 ≤ nMin)
    {rMax cLo cHi : ℝ} (hrMax : 0 < rMax) (hcLo : 0 < cLo) (hcHi : 0 < cHi) :
    ∃ (S_seq : Fin (4 * K * nMin) → Finset (Fin N))
      (ℱ : Finset (Finset (Fin N))) (eps' : ℝ) (heps : 0 < eps'),
      (∀ k, (S_seq k).card = K) ∧ ℱ.Nonempty ∧ (∀ i, hardUniRev N rMax i = rMax) ∧
      (∀ S_star ∈ ℱ, S_star.card = K ∧ (∀ i ∈ S_star, i.1 < 4 * K) ∧
        (∀ i ∈ S_star, obsCount S_seq i = nMin) ∧
        vTot (hardUniAttr N K eps' S_star) = (K : ℝ) * eps' + (N : ℝ) / (K : ℝ) ∧
        attrSum (hardUniAttr N K eps' S_star) S_star = 1 + (K : ℝ) * eps') ∧
      ∀ ρ₀ : ℝ,
        (∀ S_star ∈ ℱ, cLo < 1 + vTot (hardUniAttr N K eps' S_star) ∧
          Real.log ((1 + vTot (hardUniAttr N K eps' S_star)) /
              (1 + vTot (hardUniAttr N K eps' S_star) - cLo)) ≤ ρ₀ ∧
          ρ₀ ≤ Real.log ((1 + vTot (hardUniAttr N K eps' S_star)) /
              (cHi + vTot (hardUniAttr N K eps' S_star)))) →
        0 < ρ₀ ∧
        (∀ S_star ∈ ℱ, aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀ < 1 ∧
          IsOptAssortment (varyingRobustRevenue (hardUniRev N rMax)
            (hardUniAttr N K eps' S_star) (hardUniAttr_nonneg heps.le S_star) ρ₀) K S_star) ∧
        (∀ π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N), (∀ D, (π D).card ≤ K) →
          ∃ S_star ∈ ℱ,
            cLBVary cLo cHi * rMax * Real.sqrt (K : ℝ) /
                (Real.sqrt (1 + attrSum (hardUniAttr N K eps' S_star) S_star / 2 -
                  aDagger (vTot (hardUniAttr N K eps' S_star)) ρ₀) * Real.sqrt (nMin : ℝ)) ≤
              ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
                (datasetMeasure (hardUniAttr N K eps' S_star)
                    (hardUniAttr_nonneg heps.le S_star) S_seq {D}).toReal *
                  subOpt (varyingRobustRevenue (hardUniRev N rMax)
                    (hardUniAttr N K eps' S_star) (hardUniAttr_nonneg heps.le S_star) ρ₀)
                    K (π D)) ∧
        cLBVary cLo cHi * rMax * Real.sqrt (K : ℝ) /
            (Real.sqrt (1 + (1 + (K : ℝ) * eps') / 2 -
              aDagger ((K : ℝ) * eps' + (N : ℝ) / (K : ℝ)) ρ₀) *
              Real.sqrt (nMin : ℝ)) ≤
          ⨅ π : {π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N) //
              ∀ D, (π D).card ≤ K},
            ⨆ S_star : ↥ℱ, ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
              (datasetMeasure (hardUniAttr N K eps' S_star.1)
                  (hardUniAttr_nonneg heps.le S_star.1) S_seq {D}).toReal *
                subOpt (varyingRobustRevenue (hardUniRev N rMax)
                  (hardUniAttr N K eps' S_star.1) (hardUniAttr_nonneg heps.le S_star.1) ρ₀)
                  K (π.1 D) := by
  have hKpos : 0 < K := le_trans one_le_constLowerBoundMinK hK
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have hK_pack : packingMinK ≤ K := le_trans packingMinK_le_constLowerBoundMinK hK
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hn_pos : 0 < nMin := by omega
  have hn_real_pos : (0 : ℝ) < nMin := Nat.cast_pos.mpr hn_pos
  let eps' := Real.sqrt (packingConst / (80 * (K : ℝ) * (nMin : ℝ)))
  have heps_pos : 0 < eps' := Real.sqrt_pos.mpr
    (div_pos packingConst_pos (mul_pos (mul_pos (by norm_num) hK_real_pos) hn_real_pos))
  have heps1 : (K : ℝ) * eps' ≤ 1 := by
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos
    have hdiv : packingConst / (80 * (K : ℝ) * (nMin : ℝ)) ≤
        packingConst / (80 * (nMin : ℝ)) :=
      div_le_div_of_nonneg_left packingConst_pos.le (by positivity)
        (by nlinarith [mul_nonneg hK_real_pos.le hn_real_pos.le])
    exact le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) hK_real_pos.le)
      (mul_sqrt_packing_le_one hn_pos hn)
  obtain ⟨ℱ, hcard, hsub, hsep, _, hlog⟩ :=
    exists_sparse_packing (N := N) (K := K) hKpos (by omega)
  have hℱ_ne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
  let S_seq := hardDatasetAssortments N K nMin hKpos hN hn_pos
  refine ⟨S_seq, ℱ, eps', heps_pos,
    fun k ↦ card_hardDatasetAssortments N K nMin hKpos hN hn_pos k, hℱ_ne,
    fun i ↦ hardUniRev_def N rMax i,
    fun S_star hS_mem ↦ ⟨hcard S_star hS_mem, hsub S_star hS_mem,
      fun i hi ↦ obsCount_hardDatasetAssortments N K nMin hKpos hN hn_pos
        (hsub S_star hS_mem i hi),
      vTot_hardUni hKpos eps' (hcard S_star hS_mem),
      attrSum_hardUni_star hKpos eps' (hcard S_star hS_mem)⟩,
    fun ρ₀ hρ_range ↦ thm_lower_bound_new_1_family_core hn_pos ℱ hℱ_ne S_seq
      (hardUniAttr N K eps') (hardUniAttr_nonneg heps_pos.le) (fun _ ↦ hardUniRev N rMax)
      heps_pos hrMax hcLo hcHi
      (fun S_star hS_mem ↦ vTot_hardUni hKpos eps' (hcard S_star hS_mem))
      (fun S_star hS_mem ↦ attrSum_hardUni_star hKpos eps' (hcard S_star hS_mem)) hρ_range
      (fun S_star hS_mem hρ₀ ha ↦ isOptAssortment_hardUni_varying hrMax.le heps_pos.le
        hρ₀.le (hcard S_star hS_mem) ha)
      (fun π _ ↦ minimax_symmDiff_uniform_of_packing hK_pack hN hn_pos hsub hsep hlog rfl π)
      (fun S_star hS_mem ha_lo ha_hi hρ₀ S hS ↦
        subOpt_hardUni_varying_ge_symmDiff_of_card_le hKpos (by omega) hcLo hcHi hρ₀
          ha_lo ha_hi hrMax heps_pos.le heps1 (hcard S_star hS_mem) (hsub S_star hS_mem) hS)⟩

end LowerBoundsVaryMain

end Papers.arxiv_2602_10696
