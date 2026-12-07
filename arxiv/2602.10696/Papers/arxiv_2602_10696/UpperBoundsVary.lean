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
public import Papers.arxiv_2602_10696.UpperBoundsConst

/-!
# Suboptimality Upper Bounds for PR²B-V (Varying Robust Set Size)

This module establishes Theorems C.1 and 3 (general effective-weight, non-uniform `O(K)`, and
uniform `O(√K)` suboptimality upper bounds) for Algorithm 2 (PR²B-V) from Lu, Han, Zhong, Zhou,
and Blanchet, *Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10696.thm_algorithm_design_general_2`: Theorem C.1
  (`thm:_algorithm_design_general_2`) with paper constants `16` and `88`.
* `Papers.arxiv_2602_10696.thm_algorithm_design_2_nonuniform`: Theorem 3
  (`thm:_algorithm_design_2`), non-uniform revenue rate.
* `Papers.arxiv_2602_10696.isOptAssortment_varyingRobustRevenue_uniform_attrSum_le`:
  attraction-sum optimality for uniform revenues under `aDagger < 1`.
* `Papers.arxiv_2602_10696.thm_algorithm_design_2_uniform`: Theorem 3
  (`thm:_algorithm_design_2`), uniform revenue `√(1 + v(S⋆)) · √K` rate.

## Source correspondence

* `tex/theory.tex`: Theorem 3 (`thm:_algorithm_design_2`).
* `tex/appendix/proof_main_new.tex`: Theorem C.1 (`thm:_algorithm_design_general_2`) and
  Appendix C.2.
-/

public section

namespace Papers.arxiv_2602_10696

open scoped BigOperators

section VaryingUpperBounds

private def VaryingSubOptEvent {N n : ℕ} (K : ℕ) (r v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (ρ₀ δ : ℝ) (S_seq : Fin n → Finset (Fin N)) (B : ℝ) : Prop :=
  ∃ E : Set (Fin n → Fin (N + 1)),
    1 - 2 * δ ≤ (datasetMeasure v hv S_seq).real E ∧
    ∀ choices ∈ E,
      let η := Real.log (3 * (N : ℝ) / δ)
      ValidChoices S_seq choices ∧ (∀ i : Fin N, 0 ≤ vLCB S_seq choices η i) ∧
      ∀ S_hat : Finset (Fin N),
        IsPR2BVOutput r K (vTot v) ρ₀ η S_seq choices S_hat →
        subOpt (varyingRobustRevenue r v hv ρ₀) K S_hat ≤ B

private lemma varyingRobustRevenue_bound_of_sharp {N n K : ℕ} {r v : Fin N → ℝ}
    {rMax vMax ρ₀ δ B : ℝ} {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)}
    (hr : ∀ i, 0 ≤ r i) (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    (hvMax : ∀ i, v i ≤ vMax) (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v) ρ₀ < 1) (hδ : 0 < δ)
    (hcard : ∀ k, (S_seq k).card ≤ K)
    (hopt : IsOptAssortment (varyingRobustRevenue r v hv ρ₀) K S_star)
    (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star)
    (hempty : δ < 1 / 2 → S_star = ∅ → 0 ≤ B)
    (hstep : δ < 1 / 2 → S_star.Nonempty →
      (varyingRobustRevenue r v hv ρ₀ S_star = 0 ∧ 0 ≤ B) ∨
        3 * rMax / (1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀) *
          ∑ i ∈ S_star,
            (4 * Real.sqrt (v i * (1 + v i) * Real.log (3 * (N : ℝ) / δ) /
                effectiveWeight v S_seq i) +
              8 * (1 + v i) * Real.log (3 * (N : ℝ) / δ) / effectiveWeight v S_seq i) ≤ B) :
    VaryingSubOptEvent K r v hv ρ₀ δ S_seq B := by
  dsimp only [VaryingSubOptEvent]
  by_cases hδ_half : 1 / 2 ≤ δ
  · exact ⟨∅, by rw [MeasureTheory.measureReal_empty]; linarith,
      fun _ h ↦ absurd h (Set.notMem_empty _)⟩
  push Not at hδ_half
  obtain ⟨E, hE_prob, hE⟩ :=
    thm_algorithm_design_general_2_sharp hr hrMax hrm hv hvMax hρ₀ ha hδ hcard hopt hcov
  refine ⟨E, hE_prob, fun choices hc ↦ ?_⟩
  obtain ⟨hval, hnn, hbound⟩ := hE choices hc
  refine ⟨hval, hnn, fun S_hat hout ↦ ?_⟩
  have hsub0 : varyingRobustRevenue r v hv ρ₀ S_star = 0 →
      subOpt (varyingRobustRevenue r v hv ρ₀) K S_hat = 0 := fun h0 ↦
    subOpt_eq_zero_of_obj_star_zero _ hopt
      (isOptAssortment_iff.mp ((isPR2BVOutput_iff r K (vTot v) ρ₀ _ S_seq choices S_hat).mp
        hout).1).1
      (by rw [varyingRobustRevenue_def]; exact robustRevenue_nonneg hr _ _) h0
  rcases S_star.eq_empty_or_nonempty with rfl | hne
  · rw [hsub0 (varyingRobustRevenue_empty' hr hv ρ₀)]; exact hempty hδ_half rfl
  · rcases hstep hδ_half hne with ⟨h0, hB0⟩ | hle
    · rw [hsub0 h0]; exact hB0
    · exact (hbound S_hat hout).trans hle

/-- **Theorem C.1 (`thm:_algorithm_design_general_2`)**: general effective-weight suboptimality
upper bound for PR²B-V (`Algorithm 2`) with paper constants `16` and `88`. -/
theorem thm_algorithm_design_general_2 {N n K : ℕ} {r v : Fin N → ℝ} {rMax vMax ρ₀ δ : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i)
    (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) (hvMax : ∀ i, v i ≤ vMax)
    (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v) ρ₀ < 1) (hδ : 0 < δ)
    (hcard : ∀ k, (S_seq k).card ≤ K)
    (hopt : IsOptAssortment (varyingRobustRevenue r v hv ρ₀) K S_star)
    (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star) :
    ∃ E : Set (Fin n → Fin (N + 1)), 1 - 2 * δ ≤ (datasetMeasure v hv S_seq).real E ∧
      ∀ choices ∈ E, let η := Real.log (3 * (N : ℝ) / δ)
        ValidChoices S_seq choices ∧ (∀ i : Fin N, 0 ≤ vLCB S_seq choices η i) ∧
        ∀ S_hat : Finset (Fin N), IsPR2BVOutput r K (vTot v) ρ₀ η S_seq choices S_hat →
          subOpt (varyingRobustRevenue r v hv ρ₀) K S_hat ≤
            3 * rMax / (1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀) *
              ∑ i ∈ S_star,
                (16 * Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) +
                  88 * (1 + v i) * η / effectiveWeight v S_seq i) :=
  varyingRobustRevenue_bound_of_sharp hr hrMax hrm hv hvMax hρ₀ ha hδ hcard hopt hcov
    (fun _ hS ↦ by simp [hS])
    (fun hδ_half _ ↦ Or.inr (mul_le_mul_of_nonneg_left
      (widen_effective_sum hv S_seq S_star (eta_nonneg N hδ hδ_half) (by norm_num) (by norm_num))
      (div_nonneg (mul_nonneg (by norm_num) hrMax) (by linarith [attrSum_nonneg hv S_star]))))

private lemma varying_sharp_le_of_bounds {N n : ℕ} {v : Fin N → ℝ}
    (S_seq : Fin n → Finset (Fin N)) (S_star : Finset (Fin N)) {rMax D η T₁ T₂ A B : ℝ}
    (hrMax : 0 ≤ rMax) (hD : 0 < D)
    (h1 : ∑ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) ≤ T₁)
    (h2 : ∑ i ∈ S_star, (1 + v i) * η / effectiveWeight v S_seq i ≤ T₂)
    (hA : 3 * rMax / D * (4 * T₁) ≤ A) (hB : 3 * rMax / D * (8 * T₂) ≤ B) :
    3 * rMax / D *
      ∑ i ∈ S_star, (4 * Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) +
        8 * (1 + v i) * η / effectiveWeight v S_seq i) ≤ A + B := by
  rw [split_effective_sum]
  calc _ ≤ 3 * rMax / D * (4 * T₁ + 8 * T₂) := by gcongr
    _ ≤ A + B := by rw [mul_add]; exact add_le_add hA hB

/-- **Theorem 3 (`thm:_algorithm_design_2`, non-uniform revenue)**: under Assumption 1, with
probability at least `1 - 2 δ`, PR²B-V achieves
`O(rMax (1 + vMax) K / √(1 + v(S⋆)/2 - a†(ρ₀)) · √(log(N/δ) / min_{i ∈ S⋆} n_i))`
suboptimality. -/
theorem thm_algorithm_design_2_nonuniform {N n K : ℕ} {r v : Fin N → ℝ} {rMax vMax ρ₀ δ : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i)
    (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) (hvMax : ∀ i, v i ≤ vMax)
    (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v) ρ₀ < 1) (hδ : 0 < δ)
    (hcard : ∀ k, (S_seq k).card ≤ K)
    (hopt : IsOptAssortment (varyingRobustRevenue r v hv ρ₀) K S_star)
    (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star) :
    ∃ E : Set (Fin n → Fin (N + 1)), 1 - 2 * δ ≤ (datasetMeasure v hv S_seq).real E ∧
      ∀ choices ∈ E, let η := Real.log (3 * (N : ℝ) / δ)
        ValidChoices S_seq choices ∧ (∀ i : Fin N, 0 ≤ vLCB S_seq choices η i) ∧
        ∀ S_hat : Finset (Fin N), IsPR2BVOutput r K (vTot v) ρ₀ η S_seq choices S_hat →
          subOpt (varyingRobustRevenue r v hv ρ₀) K S_hat ≤
            rMax * (1 + vMax) * (K : ℝ) /
                Real.sqrt (1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀) *
                32 * Real.sqrt (2 * Real.log ((N : ℝ) / δ) / minObsCount S_seq S_star) +
              264 * rMax * (1 + vMax) ^ 2 * (K : ℝ) ^ 2 * Real.log (3 * (N : ℝ) / δ) /
                ((1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀) *
                  minObsCount S_seq S_star) := by
  refine varyingRobustRevenue_bound_of_sharp hr hrMax hrm hv hvMax hρ₀ ha hδ hcard hopt hcov
    (fun _ hS ↦ by simp [hS, minObsCount_def]) fun hδ_half hne ↦ Or.inr ?_
  have hpos := obsCount_pos_of_cov hvMax hδ hδ_half hcov
  have ⟨hη₀_pos, hη_pos, _⟩ := log_eta_props hne hδ hδ_half
  have ⟨hterm1_b, hterm2_b⟩ := nonuniform_effective_bounds hv hvMax hcard hne
    (isOptAssortment_iff.mp hopt).1 hpos hδ hδ_half
  have h1vMax : 0 ≤ 1 + vMax := by have ⟨i₀, _⟩ := hne; linarith [hv i₀, hvMax i₀]
  have hnMin_pos : 0 < minObsCount S_seq S_star := minObsCount_pos S_seq hne hpos
  let η := Real.log (3 * (N : ℝ) / δ)
  let η₀ := Real.log ((N : ℝ) / δ)
  let nMin := minObsCount S_seq S_star
  let D := 1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀
  have hD_pos : 0 < D := by dsimp only [D]; linarith [attrSum_nonneg hv S_star]
  have hsqrt_attr : Real.sqrt (attrSum v S_star) ≤ Real.sqrt 2 * Real.sqrt D :=
    (Real.sqrt_le_sqrt (by dsimp only [D]; linarith)).trans_eq (Real.sqrt_mul two_pos.le D)
  have h26_le := sqrt_two_six_div_le η₀ nMin
  have hsqrt2_eta :
      Real.sqrt 2 * (2 * Real.sqrt (η₀ / nMin)) = 2 * Real.sqrt (2 * η₀ / nMin) := by
    rw [show 2 * η₀ / nMin = 2 * (η₀ / nMin) by ring, Real.sqrt_mul two_pos.le]; ring
  have hD_sq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD_pos.le
  have hT1 : ∑ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) ≤
      (Real.sqrt 2 * Real.sqrt D) * (1 + vMax) * (K : ℝ) * (2 * Real.sqrt (η₀ / nMin)) :=
    hterm1_b.trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hsqrt_attr h1vMax) (Nat.cast_nonneg K)) h26_le (Real.sqrt_nonneg _) (by positivity))
  refine (varying_sharp_le_of_bounds (D := D)
    (A := rMax * (1 + vMax) * (K : ℝ) / Real.sqrt D * 32 * Real.sqrt (2 * η₀ / nMin))
    (B := 264 * rMax * (1 + vMax) ^ 2 * (K : ℝ) ^ 2 * η / (D * nMin))
    S_seq S_star hrMax hD_pos hT1 hterm2_b ?_ ?_).trans_eq (by dsimp only [D, η, η₀, nMin])
  · calc _ = 3 * rMax / (Real.sqrt D * Real.sqrt D) * (4 * (Real.sqrt D * (1 + vMax) * (K : ℝ) *
          (Real.sqrt 2 * (2 * Real.sqrt (η₀ / nMin))))) := by rw [hD_sq]; ring
      _ = rMax * (1 + vMax) * (K : ℝ) / Real.sqrt D * 24 * Real.sqrt (2 * η₀ / nMin) := by
          rw [hsqrt2_eta]; field_simp [(Real.sqrt_pos.mpr hD_pos).ne']; ring
      _ ≤ _ := by gcongr; norm_num
  · calc _ = 24 * rMax * (1 + vMax) ^ 2 * (K : ℝ) ^ 2 * η / (D * nMin) := by
          dsimp only [η, nMin]; ring
      _ ≤ _ := by gcongr; norm_num

/-- **Uniform-revenue attraction-sum optimality (`varyingRobustRevenue`)**: under uniform
revenues `r i = rMax` and `aDagger (vTot v) ρ₀ < 1`, either
`varyingRobustRevenue r v hv ρ₀ S_star = 0` or `S_star` maximizes `attrSum v` over all feasible
assortments `|S'| ≤ K`. -/
theorem isOptAssortment_varyingRobustRevenue_uniform_attrSum_le {N K : ℕ} {r v : Fin N → ℝ}
    {rMax ρ₀ : ℝ} {S_star : Finset (Fin N)} (hrMax : 0 ≤ rMax) (huni : ∀ i, r i = rMax)
    (hv : ∀ i, 0 ≤ v i) (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v) ρ₀ < 1)
    (hopt : IsOptAssortment (varyingRobustRevenue r v hv ρ₀) K S_star) :
    varyingRobustRevenue r v hv ρ₀ S_star = 0 ∨
      ∀ S' : Finset (Fin N), S'.card ≤ K → attrSum v S' ≤ attrSum v S_star := by
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by rw [huni i]; exact hrMax
  have hnn : 0 ≤ varyingRobustRevenue r v hv ρ₀ S_star := by
    rw [varyingRobustRevenue_def]; exact robustRevenue_nonneg hr _ _
  rcases hnn.eq_or_lt with h0 | hpos
  · exact Or.inl h0.symm
  · right
    have hrMax_pos : 0 < rMax := by
      have hle : varyingRobustRevenue r v hv ρ₀ S_star ≤ rMax := by
        rw [varyingRobustRevenue_def]; exact robustRevenue_le hr hrMax (fun i ↦ (huni i).le) _ _
      linarith
    rcases eq_or_lt_of_le hρ₀ with rfl | hρ₀_pos
    · have hEq : ∀ S,
          varyingRobustRevenue r v hv 0 S = constRobustRevenue r v hv 0 S := fun S ↦ by
        rw [varyingRobustRevenue_eq_pr2bvObj hr hv le_rfl ha S,
          pr2bvObj_eq_constRobustRevenue hr hv (vTot_nonneg hv) le_rfl ha S]
        simp [aDagger_def]
      have hopt0 : IsOptAssortment (constRobustRevenue r v hv 0) K S_star :=
        isOptAssortment_iff.mpr ⟨(isOptAssortment_iff.mp hopt).1, fun S' hS' ↦ by
          rw [← hEq S', ← hEq S_star]; exact (isOptAssortment_iff.mp hopt).2 S' hS'⟩
      rcases isOptAssortment_constRobustRevenue_uniform_totalAttr_le hrMax huni hv le_rfl hopt0
          with h0 | htot
      · exfalso; rw [hEq] at hpos; linarith
      · intro S' hS'; have h := htot S' hS'; rw [totalAttr_def, totalAttr_def, ← attrSum_def,
          ← attrSum_def] at h; linarith
    · intro S' hS'
      by_contra hlt
      push Not at hlt
      obtain ⟨lam, hlam, heq⟩ := exists_mem_Icc_varyingDualObj_eq hr hrMax
        (fun i ↦ (huni i).le) hv hρ₀_pos ha S_star
      have hlam_pos : 0 < lam := lt_of_le_of_ne hlam.1 fun h0 ↦ by
        rw [← h0, varyingDualObj_zero] at heq; linarith
      have hdual_lt : varyingDualObj r v (vTot v) ρ₀ S_star lam <
          varyingDualObj r v (vTot v) ρ₀ S' lam := by
        rw [varyingDualObj_eq_neg_mul_log hv ha S_star lam,
          varyingDualObj_eq_neg_mul_log hv ha S' lam]
        exact uniform_dual_lt hrMax_pos huni hv (aDagger_nonneg (vTot_nonneg hv) hρ₀) ha
          hlam_pos hlt
      have hle_rev : varyingDualObj r v (vTot v) ρ₀ S' lam ≤
          varyingRobustRevenue r v hv ρ₀ S' := by
        rw [varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀ ha S']
        exact varyingDualObj_le_pr2bvObj hr hv (vTot_nonneg hv) hρ₀ ha S' hlam.1
      have hopt_le := (isOptAssortment_iff.mp hopt).2 S' hS'
      linarith

/-- **Theorem 3 (`thm:_algorithm_design_2`, uniform revenue)**: under Assumption 1, when
`∀ i, r i = rMax`, with probability at least `1 - 2 δ`, PR²B-V achieves the tighter
`√(1 + v(S⋆)) · √K` suboptimality bound. -/
theorem thm_algorithm_design_2_uniform {N n K : ℕ} {r v : Fin N → ℝ} {rMax vMax ρ₀ δ : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)} (hrMax : 0 ≤ rMax)
    (huni : ∀ i, r i = rMax) (hv : ∀ i, 0 ≤ v i) (hvMax : ∀ i, v i ≤ vMax)
    (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v) ρ₀ < 1) (hδ : 0 < δ)
    (hcard : ∀ k, (S_seq k).card ≤ K)
    (hopt : IsOptAssortment (varyingRobustRevenue r v hv ρ₀) K S_star)
    (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star) :
    ∃ E : Set (Fin n → Fin (N + 1)), 1 - 2 * δ ≤ (datasetMeasure v hv S_seq).real E ∧
      ∀ choices ∈ E, let η := Real.log (3 * (N : ℝ) / δ)
        ValidChoices S_seq choices ∧ (∀ i : Fin N, 0 ≤ vLCB S_seq choices η i) ∧
        ∀ S_hat : Finset (Fin N), IsPR2BVOutput r K (vTot v) ρ₀ η S_seq choices S_hat →
          subOpt (varyingRobustRevenue r v hv ρ₀) K S_hat ≤
            Real.sqrt (1 + attrSum v S_star) * rMax * (1 + vMax) * Real.sqrt (K : ℝ) /
                Real.sqrt (1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀) *
                32 * Real.sqrt (2 * Real.log (3 * (N : ℝ) / δ) / minObsCount S_seq S_star) +
              264 * (1 + attrSum v S_star) * rMax * (1 + vMax) * (K : ℝ) *
                Real.log (3 * (N : ℝ) / δ) /
                ((1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀) *
                  minObsCount S_seq S_star) := by
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by rw [huni i]; exact hrMax
  refine varyingRobustRevenue_bound_of_sharp hr hrMax (fun i ↦ by rw [huni i]) hv hvMax hρ₀ ha hδ
    hcard hopt hcov (fun _ hS ↦ by simp [hS, minObsCount_def]) fun hδ_half hne ↦ ?_
  have hpos := obsCount_pos_of_cov hvMax hδ hδ_half hcov
  have ⟨_, hη_pos, _⟩ := log_eta_props hne hδ hδ_half
  have h1vMax : 0 ≤ 1 + vMax := by have ⟨i₀, _⟩ := hne; linarith [hv i₀, hvMax i₀]
  have hD_pos : 0 < 1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀ := by
    linarith [attrSum_nonneg hv S_star]
  rcases isOptAssortment_varyingRobustRevenue_uniform_attrSum_le hrMax huni hv hρ₀ ha hopt with
      hstar0 | hattr_le
  · refine Or.inl ⟨hstar0, ?_⟩
    have hnMin_nn := minObsCount_nonneg S_seq S_star
    have hattr_nn := attrSum_nonneg hv S_star
    positivity
  · right
    let η := Real.log (3 * (N : ℝ) / δ)
    let nMin := minObsCount S_seq S_star
    let D := 1 + attrSum v S_star / 2 - aDagger (vTot v) ρ₀
    have htot_le : ∀ k, totalAttr v (S_seq k) ≤ totalAttr v S_star := fun k ↦ by
      rw [totalAttr_def, totalAttr_def, ← attrSum_def, ← attrSum_def]
      linarith [hattr_le _ (hcard k)]
    have ⟨hterm1_b, hterm2_b⟩ := uniform_effective_bounds hv hvMax hne
      (isOptAssortment_iff.mp hopt).1 hpos htot_le hη_pos.le
    have htot_eq : totalAttr v S_star = 1 + attrSum v S_star := by rw [totalAttr_def, attrSum_def]
    have hsqrt_attr : Real.sqrt (attrSum v S_star) ≤ Real.sqrt 2 * Real.sqrt D :=
      (Real.sqrt_le_sqrt (by dsimp only [D]; linarith)).trans_eq (Real.sqrt_mul two_pos.le D)
    have hsqrt2_eta : Real.sqrt 2 * Real.sqrt (η / nMin) = Real.sqrt (2 * η / nMin) := by
      rw [show 2 * η / nMin = 2 * (η / nMin) by ring, Real.sqrt_mul two_pos.le]
    have hD_sq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD_pos.le
    have hnMin_nn := minObsCount_nonneg S_seq S_star
    have hattr_nn := attrSum_nonneg hv S_star
    have hT1 : ∑ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) ≤
        Real.sqrt (1 + attrSum v S_star) * (Real.sqrt 2 * Real.sqrt D) * (1 + vMax) *
          Real.sqrt (K : ℝ) * Real.sqrt (η / nMin) := by
      rw [← htot_eq]
      exact hterm1_b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_attr (Real.sqrt_nonneg _))
          h1vMax) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have hT2 : ∑ i ∈ S_star, (1 + v i) * η / effectiveWeight v S_seq i ≤
        (1 + attrSum v S_star) * (1 + vMax) * (K : ℝ) * η / nMin := by
      rw [← htot_eq]; exact hterm2_b
    refine (varying_sharp_le_of_bounds (D := D)
      (A := Real.sqrt (1 + attrSum v S_star) * rMax * (1 + vMax) * Real.sqrt (K : ℝ) /
        Real.sqrt D * 32 * Real.sqrt (2 * η / nMin))
      (B := 264 * (1 + attrSum v S_star) * rMax * (1 + vMax) * (K : ℝ) * η / (D * nMin))
      S_seq S_star hrMax hD_pos hT1 hT2 ?_ ?_).trans_eq (by dsimp only [D, η, nMin])
    · calc _ = 3 * rMax / (Real.sqrt D * Real.sqrt D) * (4 * (Real.sqrt (1 + attrSum v S_star) *
            Real.sqrt D * (1 + vMax) * Real.sqrt (K : ℝ) *
            (Real.sqrt 2 * Real.sqrt (η / nMin)))) := by rw [hD_sq]; ring
        _ = Real.sqrt (1 + attrSum v S_star) * rMax * (1 + vMax) * Real.sqrt (K : ℝ) /
              Real.sqrt D * 12 * Real.sqrt (2 * η / nMin) := by
            rw [hsqrt2_eta]; field_simp [(Real.sqrt_pos.mpr hD_pos).ne']; ring
        _ ≤ _ := by gcongr; norm_num
    · calc _ = 24 * (1 + attrSum v S_star) * rMax * (1 + vMax) * (K : ℝ) * η / (D * nMin) := by
            dsimp only [η, nMin]; ring
        _ ≤ _ := by gcongr; norm_num

end VaryingUpperBounds

end Papers.arxiv_2602_10696
