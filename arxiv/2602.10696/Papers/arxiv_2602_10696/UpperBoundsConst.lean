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

public import Papers.arxiv_2602_10696.UpperBoundsSharp

/-!
# Suboptimality Upper Bounds for PR²B-C (Constant Robust Set Size)

This module establishes Theorems B.1 and 1 (general effective-weight, non-uniform `O(K)`, and
uniform `O(√K)` suboptimality upper bounds) for Algorithm 1 (PR²B-C) from Lu, Han, Zhong, Zhou,
and Blanchet, *Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10696.thm_algorithm_design_1_general`: Theorem B.1
  (`thm:_algorithm_design_1_general`) with paper constants `16` and `88`.
* `Papers.arxiv_2602_10696.thm_algorithm_design_1_nonuniform`: Theorem 1
  (`thm:_algorithm_design_1`), non-uniform revenue `O(K)` rate.
* `Papers.arxiv_2602_10696.isOptAssortment_constRobustRevenue_uniform_totalAttr_le`:
  total-attraction optimality for uniform revenues.
* `Papers.arxiv_2602_10696.thm_algorithm_design_1_uniform`: Theorem 1
  (`thm:_algorithm_design_1`), uniform revenue `O(√K)` rate.

## Source correspondence

* `tex/theory.tex`: Theorem 1 (`thm:_algorithm_design_1`).
* `tex/appendix/proof_main_jin.tex`: Theorem B.1 (`thm:_algorithm_design_1_general`) and
  Appendix B.2.
-/

public section

namespace Papers.arxiv_2602_10696

open scoped BigOperators

section ConstUpperBounds

private def ConstSubOptEvent {N n : ℕ} (K : ℕ) (r v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (ρ δ : ℝ) (S_seq : Fin n → Finset (Fin N)) (B : ℝ) : Prop :=
  ∃ E : Set (Fin n → Fin (N + 1)),
    1 - 2 * δ ≤ (datasetMeasure v hv S_seq).real E ∧
    ∀ choices ∈ E,
      let η := Real.log (3 * (N : ℝ) / δ)
      ValidChoices S_seq choices ∧ (∀ i : Fin N, 0 ≤ vLCB S_seq choices η i) ∧
      ∀ (hvLCB : ∀ i : Fin N, 0 ≤ vLCB S_seq choices η i) (S_hat : Finset (Fin N)),
        IsPR2BCOutput r K ρ η S_seq choices hvLCB S_hat →
        subOpt (constRobustRevenue r v hv ρ) K S_hat ≤ B

private lemma constRobustRevenue_bound_of_sharp {N n K : ℕ} {r v : Fin N → ℝ}
    {rMax vMax ρ δ B : ℝ} {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)}
    (hr : ∀ i, 0 ≤ r i) (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    (hvMax : ∀ i, v i ≤ vMax) (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hcard : ∀ k, (S_seq k).card ≤ K)
    (hopt : IsOptAssortment (constRobustRevenue r v hv ρ) K S_star)
    (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star)
    (hempty : δ < 1 / 2 → S_star = ∅ → 0 ≤ B)
    (hstep : δ < 1 / 2 → S_star.Nonempty →
      (constRobustRevenue r v hv ρ S_star = 0 ∧ 0 ≤ B) ∨
        cRho ρ * rMax / totalAttr v S_star *
          ∑ i ∈ S_star,
            (8 * Real.sqrt (v i * (1 + v i) * Real.log (3 * (N : ℝ) / δ) /
                effectiveWeight v S_seq i) +
              16 * (1 + v i) * Real.log (3 * (N : ℝ) / δ) / effectiveWeight v S_seq i) ≤ B) :
    ConstSubOptEvent K r v hv ρ δ S_seq B := by
  dsimp only [ConstSubOptEvent]
  by_cases hδ_half : 1 / 2 ≤ δ
  · exact ⟨∅, by rw [MeasureTheory.measureReal_empty]; linarith,
      fun _ h ↦ absurd h (Set.notMem_empty _)⟩
  push Not at hδ_half
  obtain ⟨E, hE_prob, hE⟩ :=
    thm_algorithm_design_1_general_sharp hr hrMax hrm hv hvMax hρ hδ hcard hopt hcov
  refine ⟨E, hE_prob, fun choices hc ↦ ?_⟩
  obtain ⟨hval, hnn, hbound⟩ := hE choices hc
  refine ⟨hval, hnn, fun hvLCB S_hat hout ↦ ?_⟩
  have hsub0 : constRobustRevenue r v hv ρ S_star = 0 →
      subOpt (constRobustRevenue r v hv ρ) K S_hat = 0 := fun h0 ↦
    subOpt_eq_zero_of_obj_star_zero _ hopt
      (isOptAssortment_iff.mp ((isPR2BCOutput_iff r K ρ _ S_seq choices hvLCB S_hat).mp hout).1).1
      (by rw [constRobustRevenue_def]; exact robustRevenue_nonneg hr _ _) h0
  rcases S_star.eq_empty_or_nonempty with rfl | hne
  · rw [hsub0 (constRobustRevenue_empty' hr hv ρ)]; exact hempty hδ_half rfl
  · rcases hstep hδ_half hne with ⟨h0, hB0⟩ | hle
    · rw [hsub0 h0]; exact hB0
    · exact (hbound hvLCB S_hat hout).trans hle

/-- **Theorem B.1 (`thm:_algorithm_design_1_general`)**: general effective-weight suboptimality
upper bound for PR²B-C (`Algorithm 1`) with paper constants `16` and `88`. -/
theorem thm_algorithm_design_1_general {N n K : ℕ} {r v : Fin N → ℝ} {rMax vMax ρ δ : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i)
    (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) (hvMax : ∀ i, v i ≤ vMax)
    (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hcard : ∀ k, (S_seq k).card ≤ K)
    (hopt : IsOptAssortment (constRobustRevenue r v hv ρ) K S_star)
    (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star) :
    ∃ E : Set (Fin n → Fin (N + 1)), 1 - 2 * δ ≤ (datasetMeasure v hv S_seq).real E ∧
      ∀ choices ∈ E, let η := Real.log (3 * (N : ℝ) / δ)
        ValidChoices S_seq choices ∧ (∀ i : Fin N, 0 ≤ vLCB S_seq choices η i) ∧
        ∀ hvLCB S_hat, IsPR2BCOutput r K ρ η S_seq choices hvLCB S_hat →
          subOpt (constRobustRevenue r v hv ρ) K S_hat ≤
            cRho ρ * rMax / totalAttr v S_star *
              ∑ i ∈ S_star,
                (16 * Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) +
                  88 * (1 + v i) * η / effectiveWeight v S_seq i) :=
  constRobustRevenue_bound_of_sharp hr hrMax hrm hv hvMax hρ hδ hcard hopt hcov
    (fun _ hS ↦ by simp [hS])
    (fun hδ_half _ ↦ Or.inr (mul_le_mul_of_nonneg_left
      (widen_effective_sum hv S_seq S_star (eta_nonneg N hδ hδ_half) (by norm_num) (by norm_num))
      (div_nonneg (mul_nonneg (cRho_pos hρ).le hrMax) (totalAttr_pos hv S_star).le)))

private lemma const_sharp_le_of_bounds {N n : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) (S_star : Finset (Fin N)) {rMax ρ η T₁ T₂ A B : ℝ}
    (hrMax : 0 ≤ rMax) (hρ : 0 ≤ ρ) (hη : 0 ≤ η)
    (h1 : ∑ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) ≤ T₁)
    (h2 : ∑ i ∈ S_star, (1 + v i) * η / effectiveWeight v S_seq i ≤ T₂)
    (hA : 2 * rMax / totalAttr v S_star * (8 * T₁) ≤ A)
    (hB : 2 * rMax / totalAttr v S_star * (16 * T₂) ≤ B) :
    cRho ρ * rMax / totalAttr v S_star *
      ∑ i ∈ S_star, (8 * Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) +
        16 * (1 + v i) * η / effectiveWeight v S_seq i) ≤ A + B := by
  have hc_le : cRho ρ * rMax / totalAttr v S_star ≤ 2 * rMax / totalAttr v S_star :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (cRho_le_two hρ) hrMax)
      (totalAttr_pos hv S_star).le
  rw [split_effective_sum]
  calc _ ≤ 2 * rMax / totalAttr v S_star * (8 * T₁ + 16 * T₂) :=
        mul_le_mul hc_le (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_left h2 (by norm_num)))
          (sharp_sum_nonneg hv S_seq S_star hη (by norm_num) (by norm_num))
          (div_nonneg (mul_nonneg zero_le_two hrMax) (totalAttr_pos hv S_star).le)
    _ ≤ A + B := by rw [mul_add]; exact add_le_add hA hB

/-- **Theorem 1 (`thm:_algorithm_design_1`, non-uniform revenue)**: with probability at least
`1 - 2 δ`, PR²B-C achieves `O(rMax (1 + vMax) K √(log(N/δ) / min_{i ∈ S⋆} n_i))`
suboptimality. -/
theorem thm_algorithm_design_1_nonuniform {N n K : ℕ} {r v : Fin N → ℝ} {rMax vMax ρ δ : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i)
    (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) (hvMax : ∀ i, v i ≤ vMax)
    (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hcard : ∀ k, (S_seq k).card ≤ K)
    (hopt : IsOptAssortment (constRobustRevenue r v hv ρ) K S_star)
    (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star) :
    ∃ E : Set (Fin n → Fin (N + 1)), 1 - 2 * δ ≤ (datasetMeasure v hv S_seq).real E ∧
      ∀ choices ∈ E, let η := Real.log (3 * (N : ℝ) / δ)
        ValidChoices S_seq choices ∧ (∀ i : Fin N, 0 ≤ vLCB S_seq choices η i) ∧
        ∀ hvLCB S_hat, IsPR2BCOutput r K ρ η S_seq choices hvLCB S_hat →
          subOpt (constRobustRevenue r v hv ρ) K S_hat ≤
            rMax * (1 + vMax) * (K : ℝ) *
              (32 * Real.sqrt (Real.log ((N : ℝ) / δ) / minObsCount S_seq S_star) +
                200 * (1 + vMax) * (K : ℝ) * Real.log ((N : ℝ) / δ) /
                  minObsCount S_seq S_star) := by
  refine constRobustRevenue_bound_of_sharp hr hrMax hrm hv hvMax hρ hδ hcard hopt hcov
    (fun _ hS ↦ by simp [hS, minObsCount_def]) fun hδ_half hne ↦ Or.inr ?_
  have hpos := obsCount_pos_of_cov hvMax hδ hδ_half hcov
  have ⟨hη₀_pos, hη_pos, hη_le⟩ := log_eta_props hne hδ hδ_half
  have ⟨hterm1_b, hterm2_b⟩ := nonuniform_effective_bounds hv hvMax hcard hne
    (isOptAssortment_iff.mp hopt).1 hpos hδ hδ_half
  have h1vMax : 0 ≤ 1 + vMax := by have ⟨i₀, _⟩ := hne; linarith [hv i₀, hvMax i₀]
  have htot_pos : 0 < totalAttr v S_star := totalAttr_pos hv S_star
  have hnMin_pos : 0 < minObsCount S_seq S_star := minObsCount_pos S_seq hne hpos
  let η := Real.log (3 * (N : ℝ) / δ)
  let η₀ := Real.log ((N : ℝ) / δ)
  let nMin := minObsCount S_seq S_star
  have hattr_le : Real.sqrt (attrSum v S_star) ≤ Real.sqrt (totalAttr v S_star) :=
    Real.sqrt_le_sqrt (by rw [totalAttr_def, attrSum_def]; linarith)
  have hsqrt_tot : Real.sqrt (totalAttr v S_star) / totalAttr v S_star ≤ 1 :=
    (div_le_one htot_pos).mpr
      (Real.sqrt_le_iff.mpr ⟨htot_pos.le, by nlinarith [one_le_totalAttr hv S_star]⟩)
  have h26 := sqrt_two_six_div_le η₀ nMin
  have h1_inv : (totalAttr v S_star)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_totalAttr hv S_star)
  have hT1 : ∑ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) ≤
      Real.sqrt (totalAttr v S_star) * (1 + vMax) * (K : ℝ) * Real.sqrt (2.6 * η₀ / nMin) :=
    hterm1_b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hattr_le h1vMax) (Nat.cast_nonneg K)) (Real.sqrt_nonneg _))
  have hT2 : ∑ i ∈ S_star, (1 + v i) * η / effectiveWeight v S_seq i ≤
      (1 + vMax) ^ 2 * (K : ℝ) ^ 2 * (2.6 * η₀) / nMin :=
    hterm2_b.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hη_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hnMin_pos.le)
  refine (const_sharp_le_of_bounds
    (A := rMax * (1 + vMax) * (K : ℝ) * (32 * Real.sqrt (η₀ / nMin)))
    (B := rMax * (1 + vMax) * (K : ℝ) * (200 * (1 + vMax) * (K : ℝ) * η₀ / nMin))
    hv S_seq S_star hrMax hρ hη_pos.le hT1 hT2 ?_ ?_).trans_eq
    (by dsimp only [η₀, nMin]; ring)
  · calc _ = rMax * (1 + vMax) * (K : ℝ) *
          (Real.sqrt (totalAttr v S_star) / totalAttr v S_star) *
          (16 * Real.sqrt (2.6 * η₀ / nMin)) := by ring
      _ ≤ rMax * (1 + vMax) * (K : ℝ) * 1 * (16 * (2 * Real.sqrt (η₀ / nMin))) := by gcongr
      _ = _ := by ring
  · calc _ = (totalAttr v S_star)⁻¹ *
          (83.2 * (rMax * (1 + vMax) ^ 2 * (K : ℝ) ^ 2 * η₀ / nMin)) := by ring
      _ ≤ 1 * (200 * (rMax * (1 + vMax) ^ 2 * (K : ℝ) ^ 2 * η₀ / nMin)) := by gcongr; norm_num
      _ = _ := by ring

/-- **Uniform-revenue total attraction optimality (`constRobustRevenue`)**: under uniform
revenues `r i = rMax`, either `constRobustRevenue r v hv ρ S_star = 0` or `S_star` maximizes
`totalAttr v` over all feasible assortments `|S'| ≤ K`. -/
theorem isOptAssortment_constRobustRevenue_uniform_totalAttr_le {N K : ℕ} {r v : Fin N → ℝ}
    {rMax ρ : ℝ} {S_star : Finset (Fin N)} (hrMax : 0 ≤ rMax) (huni : ∀ i, r i = rMax)
    (hv : ∀ i, 0 ≤ v i) (hρ : 0 ≤ ρ)
    (hopt : IsOptAssortment (constRobustRevenue r v hv ρ) K S_star) :
    constRobustRevenue r v hv ρ S_star = 0 ∨
      ∀ S' : Finset (Fin N), S'.card ≤ K → totalAttr v S' ≤ totalAttr v S_star := by
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by rw [huni i]; exact hrMax
  have hnn : 0 ≤ constRobustRevenue r v hv ρ S_star := by
    rw [constRobustRevenue_def]; exact robustRevenue_nonneg hr _ _
  rcases hnn.eq_or_lt with h0 | hpos
  · exact Or.inl h0.symm
  · right
    have hrMax_pos : 0 < rMax := by
      have hle : constRobustRevenue r v hv ρ S_star ≤ rMax := by
        rw [constRobustRevenue_def]; exact robustRevenue_le hr hrMax (fun i ↦ (huni i).le) _ _
      linarith
    intro S' hS'
    by_contra hlt; push Not at hlt
    have hattr_lt : attrSum v S_star < attrSum v S' := by
      rw [totalAttr_def, totalAttr_def, ← attrSum_def, ← attrSum_def] at hlt; linarith
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · have hzero : ∀ S,
          constRobustRevenue r v hv 0 S = rMax * (1 - (totalAttr v S)⁻¹) := fun S ↦ by
        rw [constRobustRevenue_def, robustRevenue_zero hr, expectedRevenue_def,
          ← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
            rw [toReal_mnlPMF_apply, mnlWeight_succ_of_notMem v hi, zero_mul]]
        have hsum : ∑ i ∈ S, (mnlPMF v hv S i.succ).toReal * r i =
            rMax * (attrSum v S / totalAttr v S) := by
          rw [attrSum_def, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [toReal_mnlPMF_apply, mnlWeight_succ_of_mem v hi, huni i]; ring
        rw [hsum, totalAttr_def, ← attrSum_def]
        have hSpos := (totalAttr_pos hv S).ne'; rw [totalAttr_def, ← attrSum_def] at hSpos
        field_simp [hSpos]; ring
      have hlt_rev : constRobustRevenue r v hv 0 S_star < constRobustRevenue r v hv 0 S' := by
        rw [hzero S_star, hzero S']; nlinarith [inv_strictAnti₀ (totalAttr_pos hv S_star) hlt]
      exact absurd ((isOptAssortment_iff.mp hopt).2 S' hS') (not_le.mpr hlt_rev)
    · obtain ⟨lam, hlam, heq⟩ := exists_mem_Icc_constDualObj_eq hr hrMax
        (fun i ↦ (huni i).le) hv hρ_pos S_star
      have hlam_pos : 0 < lam := lt_of_le_of_ne hlam.1 fun h0 ↦ by
        rw [← h0, constDualObj_zero] at heq; linarith
      have hdual_lt : constDualObj r v ρ S_star lam < constDualObj r v ρ S' lam := by
        rw [constDualObj_def, constDualObj_def]
        have hlt' := uniform_dual_lt hrMax_pos huni hv le_rfl zero_lt_one hlam_pos hattr_lt
        simp only [sub_zero] at hlt'; linarith
      have hle_rev := constDualObj_le_constRobustRevenue hr hv hρ_pos.le hlam.1 S'
      have hopt_le := (isOptAssortment_iff.mp hopt).2 S' hS'
      linarith

/-- **Theorem 1 (`thm:_algorithm_design_1`, uniform revenue)**: when `∀ i, r i = rMax`, with
probability at least `1 - 2 δ`, PR²B-C achieves the tighter
`O(rMax (1 + vMax) √(K log(N/δ) / min_{i ∈ S⋆} n_i))` suboptimality bound. -/
theorem thm_algorithm_design_1_uniform {N n K : ℕ} {r v : Fin N → ℝ} {rMax vMax ρ δ : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)} (hrMax : 0 ≤ rMax)
    (huni : ∀ i, r i = rMax) (hv : ∀ i, 0 ≤ v i) (hvMax : ∀ i, v i ≤ vMax)
    (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hcard : ∀ k, (S_seq k).card ≤ K)
    (hopt : IsOptAssortment (constRobustRevenue r v hv ρ) K S_star)
    (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star) :
    ∃ E : Set (Fin n → Fin (N + 1)), 1 - 2 * δ ≤ (datasetMeasure v hv S_seq).real E ∧
      ∀ choices ∈ E, let η := Real.log (3 * (N : ℝ) / δ)
        ValidChoices S_seq choices ∧ (∀ i : Fin N, 0 ≤ vLCB S_seq choices η i) ∧
        ∀ hvLCB S_hat, IsPR2BCOutput r K ρ η S_seq choices hvLCB S_hat →
          subOpt (constRobustRevenue r v hv ρ) K S_hat ≤
            rMax * (1 + vMax) * Real.sqrt (K : ℝ) *
              (32 * Real.sqrt (Real.log ((N : ℝ) / δ) / minObsCount S_seq S_star) +
                200 * Real.sqrt (K : ℝ) * Real.log ((N : ℝ) / δ) /
                  minObsCount S_seq S_star) := by
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by rw [huni i]; exact hrMax
  refine constRobustRevenue_bound_of_sharp hr hrMax (fun i ↦ by rw [huni i]) hv hvMax hρ hδ
    hcard hopt hcov (fun _ hS ↦ by simp [hS, minObsCount_def]) fun hδ_half hne ↦ ?_
  have hpos := obsCount_pos_of_cov hvMax hδ hδ_half hcov
  have ⟨hη₀_pos, hη_pos, hη_le⟩ := log_eta_props hne hδ hδ_half
  have h1vMax : 0 ≤ 1 + vMax := by have ⟨i₀, _⟩ := hne; linarith [hv i₀, hvMax i₀]
  have hnMin_pos : 0 < minObsCount S_seq S_star := minObsCount_pos S_seq hne hpos
  rcases isOptAssortment_constRobustRevenue_uniform_totalAttr_le hrMax huni hv hρ hopt with
      hstar0 | htot_le
  · refine Or.inl ⟨hstar0, ?_⟩; have hnMin_nn := minObsCount_nonneg S_seq S_star; positivity
  · right
    let η := Real.log (3 * (N : ℝ) / δ)
    let η₀ := Real.log ((N : ℝ) / δ)
    let nMin := minObsCount S_seq S_star
    have htot_pos : 0 < totalAttr v S_star := totalAttr_pos hv S_star
    have ⟨hterm1_b, hterm2_b⟩ := uniform_effective_bounds hv hvMax hne
      (isOptAssortment_iff.mp hopt).1 hpos (fun k ↦ htot_le _ (hcard k)) hη_pos.le
    have hattr_le : Real.sqrt (attrSum v S_star) ≤ Real.sqrt (totalAttr v S_star) :=
      Real.sqrt_le_sqrt (by rw [totalAttr_def, attrSum_def]; linarith)
    have hη_div : Real.sqrt (η / nMin) ≤ 2 * Real.sqrt (η₀ / nMin) :=
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hη_le hnMin_pos.le)).trans
        (sqrt_two_six_div_le η₀ nMin)
    have hterm1 : ∑ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) ≤
        totalAttr v S_star * (1 + vMax) * Real.sqrt (K : ℝ) * (2 * Real.sqrt (η₀ / nMin)) :=
      hterm1_b.trans ((by gcongr : _ ≤ Real.sqrt (totalAttr v S_star) *
        Real.sqrt (totalAttr v S_star) * (1 + vMax) * Real.sqrt (K : ℝ) *
        (2 * Real.sqrt (η₀ / nMin))).trans_eq (by rw [Real.mul_self_sqrt htot_pos.le]))
    have hT2 : ∑ i ∈ S_star, (1 + v i) * η / effectiveWeight v S_seq i ≤
        totalAttr v S_star * (1 + vMax) * (K : ℝ) * (2.6 * η₀) / nMin :=
      hterm2_b.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le
        (mul_nonneg (mul_nonneg htot_pos.le h1vMax) (Nat.cast_nonneg K))) hnMin_pos.le)
    have hsqK : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg K)
    refine (const_sharp_le_of_bounds
      (A := rMax * (1 + vMax) * Real.sqrt (K : ℝ) * (32 * Real.sqrt (η₀ / nMin)))
      (B := rMax * (1 + vMax) * Real.sqrt (K : ℝ) * (200 * Real.sqrt (K : ℝ) * η₀ / nMin))
      hv S_seq S_star hrMax hρ hη_pos.le hterm1 hT2 ?_ ?_).trans_eq
      (by dsimp only [η₀, nMin]; ring)
    · exact le_of_eq (by field_simp [htot_pos.ne']; ring)
    · calc _ = 83.2 * (rMax * (1 + vMax) * (K : ℝ) * η₀ / nMin) := by
            field_simp [htot_pos.ne']; ring
        _ ≤ 200 * (rMax * (1 + vMax) * (K : ℝ) * η₀ / nMin) := by gcongr; norm_num
        _ = 200 * (rMax * (1 + vMax) * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) *
              η₀ / nMin) := by rw [hsqK]
        _ = _ := by ring

end ConstUpperBounds

end Papers.arxiv_2602_10696
