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

public import Papers.arxiv_2602_10696.UpperBoundsCommon

/-!
# Sharp Effective-Weight Suboptimality Upper Bounds for PR²B-C and PR²B-V

This module establishes the sharp-constant versions of Theorems B.1 and C.1 for Algorithms 1
(PR²B-C) and 2 (PR²B-V) from Lu, Han, Zhong, Zhou, and Blanchet,
*Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10696.thm_algorithm_design_1_general_sharp`: sharp (`8, 16`) version of
  Theorem B.1 (`thm:_algorithm_design_1_general`).
* `Papers.arxiv_2602_10696.thm_algorithm_design_general_2_sharp`: sharp (`4, 8`) version of
  Theorem C.1 (`thm:_algorithm_design_general_2`).

## Source correspondence

* `tex/appendix/proof_main_jin.tex`: Theorem B.1 (`thm:_algorithm_design_1_general`).
* `tex/appendix/proof_main_new.tex`: Theorem C.1 (`thm:_algorithm_design_general_2`).
-/

public section

namespace Papers.arxiv_2602_10696

open scoped BigOperators

/-- **Sharp Theorem B.1 (`thm:_algorithm_design_1_general` with sharp constants `8, 16`)**:
general effective-weight suboptimality upper bound for PR²B-C (`Algorithm 1`). -/
theorem thm_algorithm_design_1_general_sharp {N n K : ℕ} {r v : Fin N → ℝ} {rMax vMax ρ δ : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i)
    (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) (hvMax : ∀ i, v i ≤ vMax)
    (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hcard : ∀ k, (S_seq k).card ≤ K)
    (hopt : IsOptAssortment (constRobustRevenue r v hv ρ) K S_star)
    (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star) :
    ∃ E : Set (Fin n → Fin (N + 1)),
      1 - 2 * δ ≤ (datasetMeasure v hv S_seq).real E ∧
      ∀ choices ∈ E,
        let η := Real.log (3 * (N : ℝ) / δ)
        ValidChoices S_seq choices ∧
        (∀ i : Fin N, 0 ≤ vLCB S_seq choices η i) ∧
        ∀ (hvLCB : ∀ i : Fin N, 0 ≤ vLCB S_seq choices η i) (S_hat : Finset (Fin N)),
          IsPR2BCOutput r K ρ η S_seq choices hvLCB S_hat →
          subOpt (constRobustRevenue r v hv ρ) K S_hat ≤
            cRho ρ * rMax / totalAttr v S_star *
              ∑ i ∈ S_star,
                (8 * Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) +
                  16 * (1 + v i) * η / effectiveWeight v S_seq i) := by
  by_cases hδ_half : 1 / 2 ≤ δ
  · exact ⟨∅, by rw [MeasureTheory.measureReal_empty]; linarith,
      fun _ h ↦ absurd h (Set.notMem_empty _)⟩
  push Not at hδ_half
  obtain ⟨E, hE_prob, hE⟩ := lem_concentration_2_sharp hv hvMax hδ S_seq hcard S_star hcov
  refine ⟨E, hE_prob, fun choices hc ↦ ?_⟩
  dsimp only
  set η := Real.log (3 * (N : ℝ) / δ)
  obtain ⟨hval, hlcb_le, hi_all⟩ := hE choices hc
  have hvlcb_nn : ∀ i : Fin N, 0 ≤ vLCB S_seq choices η i := fun i ↦ by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Fin.pos i)
    exact vLCB_nonneg S_seq choices (Real.log_pos ((one_lt_div hδ).mpr (by linarith))) hval i
  refine ⟨hval, hvlcb_nn, fun hvLCB S_hat hout ↦ ?_⟩
  have hmono := constRobustRevenue_mono_of_isPR2BCOutput hr hv hlcb_le hρ hout
  have hhat_opt : constRobustRevenue r (vLCB S_seq choices η) hvLCB ρ S_star ≤
      constRobustRevenue r (vLCB S_seq choices η) hvLCB ρ S_hat :=
    (isOptAssortment_iff.mp ((isPR2BCOutput_iff r K ρ η S_seq choices hvLCB S_hat).mp hout).1).2
      S_star (isOptAssortment_iff.mp hopt).1
  have hsub1 : subOpt (constRobustRevenue r v hv ρ) K S_hat ≤
      constRobustRevenue r v hv ρ S_star -
        constRobustRevenue r (vLCB S_seq choices η) hvLCB ρ S_star := by
    rw [subOpt_eq_sub hopt]; linarith
  have hsub2 := constRobustRevenue_sub_le (S_star := S_star) hr hrMax hrm hv hvLCB
    (fun i _ ↦ hlcb_le i) hρ
  have hdiff_eq : totalAttr v S_star - totalAttr (vLCB S_seq choices η) S_star =
      ∑ i ∈ S_star, (v i - vLCB S_seq choices η i) := by
    rw [totalAttr_def, totalAttr_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hden_le : totalAttr v S_star / 2 ≤ totalAttr (vLCB S_seq choices η) S_star := by
    rw [totalAttr_def, totalAttr_def]
    have hsum_le : ∑ i ∈ S_star, v i ≤ ∑ i ∈ S_star, 2 * vLCB S_seq choices η i :=
      Finset.sum_le_sum fun i hi ↦ (hi_all i hi).2.1
    rw [← Finset.mul_sum] at hsum_le; linarith
  have htot_pos : 0 < totalAttr v S_star := totalAttr_pos hv S_star
  have hinv_le : (totalAttr (vLCB S_seq choices η) S_star)⁻¹ ≤ 2 / totalAttr v S_star :=
    (inv_anti₀ (by linarith) hden_le).trans_eq (by field_simp [htot_pos.ne'])
  have hsum_err := Finset.sum_le_sum fun i hi ↦ (hi_all i hi).1
  have hdiff_nn : 0 ≤ totalAttr v S_star - totalAttr (vLCB S_seq choices η) S_star := by
    rw [hdiff_eq]; exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hlcb_le i)
  calc subOpt (constRobustRevenue r v hv ρ) K S_hat
      ≤ cRho ρ * rMax * ((totalAttr v S_star - totalAttr (vLCB S_seq choices η) S_star) *
          (totalAttr (vLCB S_seq choices η) S_star)⁻¹) := by
        rw [← div_eq_mul_inv]; exact hsub1.trans hsub2
    _ ≤ cRho ρ * rMax * ((totalAttr v S_star - totalAttr (vLCB S_seq choices η) S_star) *
          (2 / totalAttr v S_star)) := by gcongr; exact mul_nonneg (cRho_pos hρ).le hrMax
    _ = cRho ρ * rMax / totalAttr v S_star * (2 * ∑ i ∈ S_star, (v i - vLCB S_seq choices η i)) :=
        by rw [hdiff_eq]; ring
    _ ≤ cRho ρ * rMax / totalAttr v S_star *
          ∑ i ∈ S_star, (8 * Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) +
            16 * (1 + v i) * η / effectiveWeight v S_seq i) := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_err zero_le_two)
          (div_nonneg (mul_nonneg (cRho_pos hρ).le hrMax) htot_pos.le)).trans_eq ?_
        rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Sharp Theorem C.1 (`thm:_algorithm_design_general_2` with sharp constants `4, 8`)**:
general effective-weight suboptimality upper bound for PR²B-V (`Algorithm 2`). -/
theorem thm_algorithm_design_general_2_sharp {N n K : ℕ} {r v : Fin N → ℝ}
    {rMax vMax ρ₀ δ : ℝ} {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)}
    (hr : ∀ i, 0 ≤ r i) (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    (hvMax : ∀ i, v i ≤ vMax) (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v) ρ₀ < 1) (hδ : 0 < δ)
    (hcard : ∀ k, (S_seq k).card ≤ K)
    (hopt : IsOptAssortment (varyingRobustRevenue r v hv ρ₀) K S_star)
    (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star) :
    ∃ E : Set (Fin n → Fin (N + 1)),
      1 - 2 * δ ≤ (datasetMeasure v hv S_seq).real E ∧
      ∀ choices ∈ E,
        let η := Real.log (3 * (N : ℝ) / δ)
        ValidChoices S_seq choices ∧
        (∀ i : Fin N, 0 ≤ vLCB S_seq choices η i) ∧
        ∀ S_hat : Finset (Fin N),
          IsPR2BVOutput r K (vTot v) ρ₀ η S_seq choices S_hat →
          subOpt (varyingRobustRevenue r v hv ρ₀) K S_hat ≤
            3 * rMax / (1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀) *
              ∑ i ∈ S_star,
                (4 * Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) +
                  8 * (1 + v i) * η / effectiveWeight v S_seq i) := by
  by_cases hδ_half : 1 / 2 ≤ δ
  · exact ⟨∅, by rw [MeasureTheory.measureReal_empty]; linarith,
      fun _ h ↦ absurd h (Set.notMem_empty _)⟩
  push Not at hδ_half
  obtain ⟨E, hE_prob, hE⟩ := lem_concentration_2_sharp hv hvMax hδ S_seq hcard S_star hcov
  refine ⟨E, hE_prob, fun choices hc ↦ ?_⟩
  dsimp only
  set η := Real.log (3 * (N : ℝ) / δ)
  obtain ⟨hval, hlcb_le, hi_all⟩ := hE choices hc
  have hvlcb_nn : ∀ i : Fin N, 0 ≤ vLCB S_seq choices η i := fun i ↦ by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Fin.pos i)
    exact vLCB_nonneg S_seq choices (Real.log_pos ((one_lt_div hδ).mpr (by linarith))) hval i
  refine ⟨hval, hvlcb_nn, fun S_hat hout ↦ ?_⟩
  have hmono :=
    pr2bvObj_le_varyingRobustRevenue_of_isPR2BVOutput hr hvlcb_nn hv hlcb_le hρ₀ ha hout
  have hhat_opt : pr2bvObj r (vLCB S_seq choices η) (vTot v) ρ₀ S_star ≤
      pr2bvObj r (vLCB S_seq choices η) (vTot v) ρ₀ S_hat :=
    (isOptAssortment_iff.mp
      ((isPR2BVOutput_iff r K (vTot v) ρ₀ η S_seq choices S_hat).mp hout).1).2
      S_star (isOptAssortment_iff.mp hopt).1
  have hsub1 : subOpt (varyingRobustRevenue r v hv ρ₀) K S_hat ≤
      pr2bvObj r v (vTot v) ρ₀ S_star - pr2bvObj r (vLCB S_seq choices η) (vTot v) ρ₀ S_star := by
    rw [subOpt_eq_sub hopt, varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀ ha S_star]; linarith
  have hsub2 := pr2bvObj_sub_le (S_star := S_star) hr hrMax hrm hv hvlcb_nn
    (fun i _ ↦ hlcb_le i) hρ₀ ha
  have hdiff_eq : totalAttr v S_star - totalAttr (vLCB S_seq choices η) S_star =
      ∑ i ∈ S_star, (v i - vLCB S_seq choices η i) := by
    rw [totalAttr_def, totalAttr_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hden_le : 1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀ ≤
      totalAttr (vLCB S_seq choices η) S_star - aDagger (vTot v) ρ₀ := by
    rw [totalAttr_def, attrSum_def]
    have hsum_le : ∑ i ∈ S_star, v i ≤ ∑ i ∈ S_star, 2 * vLCB S_seq choices η i :=
      Finset.sum_le_sum fun i hi ↦ (hi_all i hi).2.1
    rw [← Finset.mul_sum] at hsum_le; linarith
  have hD_pos : 0 < 1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀ := by
    linarith [attrSum_nonneg hv S_star]
  have hsum_err := Finset.sum_le_sum fun i hi ↦ (hi_all i hi).1
  have hdiff_nn : 0 ≤ totalAttr v S_star - totalAttr (vLCB S_seq choices η) S_star := by
    rw [hdiff_eq]; exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hlcb_le i)
  calc subOpt (varyingRobustRevenue r v hv ρ₀) K S_hat
      ≤ 3 * rMax * ((totalAttr v S_star - totalAttr (vLCB S_seq choices η) S_star) /
          (totalAttr (vLCB S_seq choices η) S_star - aDagger (vTot v) ρ₀)) := hsub1.trans hsub2
    _ ≤ 3 * rMax * ((totalAttr v S_star - totalAttr (vLCB S_seq choices η) S_star) /
          (1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀)) := by gcongr
    _ = 3 * rMax / (1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀) *
          ∑ i ∈ S_star, (v i - vLCB S_seq choices η i) := by rw [hdiff_eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_err
          (div_nonneg (mul_nonneg (by norm_num) hrMax) hD_pos.le)

end Papers.arxiv_2602_10696
