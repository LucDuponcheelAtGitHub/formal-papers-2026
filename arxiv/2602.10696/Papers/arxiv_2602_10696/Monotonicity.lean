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
public import Papers.arxiv_2602_10696.AlgorithmDefs

/-!
# Monotonicity and Optimal Item Conditions for Robust Assortments

This module establishes the optimal-item threshold conditions and optimal-assortment monotonicity
lemmas for both the constant and varying robust set size MNL models from Lu, Han, Zhong, Zhou,
and Blanchet, *Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10696.const_opt_dual_item_ge_of_eq`,
  `Papers.arxiv_2602_10696.const_opt_dual_item_ge`,
  `Papers.arxiv_2602_10696.const_opt_zero_item_ge`: optimal-item revenue lower bounds for the
  constant robust set size model (`lem: optimal condition jin`, covering `0 < ρ` and `ρ = 0`).
* `Papers.arxiv_2602_10696.constRobustRevenue_mono_of_opt_mem`,
  `Papers.arxiv_2602_10696.constRobustRevenue_mono_of_opt`,
  `Papers.arxiv_2602_10696.constRobustRevenue_mono_of_isPR2BCOutput`: monotonicity of
  `constRobustRevenue` at an optimal assortment (`lem:_monotonicity_1`,
  `lem:_monotonicity_1_main`) and specialization to `IsPR2BCOutput`.
* `Papers.arxiv_2602_10696.varying_opt_dual_item_ge_of_eq`,
  `Papers.arxiv_2602_10696.varying_opt_dual_item_ge`,
  `Papers.arxiv_2602_10696.varying_opt_dual_item_ge_exp`,
  `Papers.arxiv_2602_10696.varying_opt_zero_item_ge`: optimal-item revenue lower bounds for the
  varying robust set size dual problem (`lem: optimal condition new`, in both simplified and
  exponential forms, covering `0 < ρ₀` and `ρ₀ = 0`).
* `Papers.arxiv_2602_10696.pr2bvObj_mono_of_opt_mem`,
  `Papers.arxiv_2602_10696.pr2bvObj_mono_of_opt`,
  `Papers.arxiv_2602_10696.pr2bvObj_le_varyingRobustRevenue_of_opt`,
  `Papers.arxiv_2602_10696.pr2bvObj_mono_of_isPR2BVOutput`,
  `Papers.arxiv_2602_10696.pr2bvObj_le_varyingRobustRevenue_of_isPR2BVOutput`: monotonicity of
  `pr2bvObj` at an optimal assortment (`lem:_monotonicity_2`) and specialization to
  `IsPR2BVOutput`.

## Source correspondence

* `tex/sketches.tex`: Section `sec: sketch` (`lem:_monotonicity_1_main`).
* `tex/appendix/lemmas.tex`: Appendix D (`lem:_monotonicity_1`, `lem: optimal condition jin`,
  `lem:_monotonicity_2`, `lem: optimal condition new`).

## Formalization Notes

See `README.md#formalization-notes` regarding the strict positivity requirement `0 < v j` for
items `j ∈ S_star` in the optimal-item and monotonicity lemmas, which holds for `IsPR2BCOutput`
and `IsPR2BVOutput` by tie-breaking against zero-attraction items.
-/

public section

namespace Papers.arxiv_2602_10696

open scoped BigOperators

section SharedHelpers

variable {N : ℕ}

private lemma exists_rMax {r : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) :
    ∃ rMax : ℝ, 0 ≤ rMax ∧ ∀ i, r i ≤ rMax := by
  by_cases hN : (Finset.univ : Finset (Fin N)).Nonempty
  · have ⟨i₀, hi₀⟩ := hN
    exact ⟨Finset.univ.sup' hN r, le_trans (hr i₀) (Finset.le_sup' r hi₀),
      fun i ↦ Finset.le_sup' r (Finset.mem_univ i)⟩
  · exact ⟨0, le_rfl, fun i ↦ absurd ⟨i, Finset.mem_univ i⟩ hN⟩

private lemma constRobustRevenue_zero_eq {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    constRobustRevenue r v hv 0 S = (∑ i ∈ S, v i * r i) / totalAttr v S := by
  rw [constRobustRevenue_def, robustRevenue_zero hr, expectedRevenue_def,
    ← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
      rw [toReal_mnlPMF_apply, mnlWeight_succ_of_notMem v hi, zero_mul], Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [toReal_mnlPMF_apply, mnlWeight_succ_of_mem v hi, div_mul_eq_mul_div]

private lemma pr2bvObj_zero_eq_constRobustRevenue {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) (vTotVal : ℝ) (S : Finset (Fin N)) :
    pr2bvObj r v vTotVal 0 S = constRobustRevenue r v hv 0 S := by
  rw [constRobustRevenue_eq_sSup_constDualObj_ici hr hv le_rfl S, pr2bvObj_def]
  congr 1
  ext y
  simp [varyingDualObj_def, constDualObj_def]

private lemma dualExpr_lt_erase_of_lt {r v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {a lam : ℝ} {S : Finset (Fin N)} {j : Fin N}
    (ha : a < 1) (hlam : 0 < lam) (hj : j ∈ S) (hvj : 0 < v j)
    (hlt : r j < -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) /
      (totalAttr v S - a))) :
    -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - a)) <
      -lam * Real.log ((1 + ∑ i ∈ S.erase j, v i * Real.exp (-r i / lam)) /
        (totalAttr v (S.erase j) - a)) := by
  let S' := S.erase j
  let A : ℝ := 1 + ∑ i ∈ S', v i * Real.exp (-r i / lam)
  let B : ℝ := totalAttr v S' - a
  let c : ℝ := Real.exp (-r j / lam)
  have hA_split : 1 + ∑ i ∈ S, v i * Real.exp (-r i / lam) = A + v j * c := by
    dsimp only [A, c, S']
    rw [← Finset.add_sum_erase S (fun i ↦ v i * Real.exp (-r i / lam)) hj]
    ring
  have hB_split : totalAttr v S - a = B + v j := by
    dsimp only [B, S']
    rw [totalAttr_def, totalAttr_def, ← Finset.add_sum_erase S v hj]
    ring
  have hA_pos : 0 < A := by
    have h0 : 0 ≤ ∑ i ∈ S', v i * Real.exp (-r i / lam) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (Real.exp_pos _).le
    dsimp only [A]
    linarith
  have hB_pos : 0 < B := by
    dsimp only [B]
    linarith [one_le_totalAttr hv S']
  have hc_pos : 0 < c := Real.exp_pos _
  have hnum_pos : 0 < A + v j * c := by positivity
  have hden_pos : 0 < B + v j := by positivity
  rw [hA_split, hB_split] at hlt ⊢
  have hlog_lt : Real.log ((A + v j * c) / (B + v j)) < -r j / lam := by
    rw [lt_div_iff₀ hlam]
    linarith
  have hfrac_lt_c : (A + v j * c) / (B + v j) < c :=
    (Real.log_lt_iff_lt_exp (div_pos hnum_pos hden_pos)).mp hlog_lt
  have hA_lt_cB : A < c * B := by
    have hmul := (div_lt_iff₀ hden_pos).mp hfrac_lt_c
    linarith
  have hcross : A * (B + v j) < (A + v j * c) * B := by
    have hv_lt : A * v j < c * B * v j := mul_lt_mul_of_pos_right hA_lt_cB hvj
    linarith
  have hfrac_lt : A / B < (A + v j * c) / (B + v j) :=
    (div_lt_div_iff₀ hB_pos hden_pos).mpr hcross
  have hlog_mono : Real.log (A / B) < Real.log ((A + v j * c) / (B + v j)) :=
    Real.log_lt_log (div_pos hA_pos hB_pos) hfrac_lt
  nlinarith

private lemma dualExpr_le_of_item_ge {r v v' : Fin N → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 ≤ v' i) {a lam : ℝ} {S : Finset (Fin N)}
    (ha : a < 1) (hlam : 0 < lam) (hle : ∀ i ∈ S, v i ≤ v' i)
    (hitem : ∀ j ∈ S, -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) /
      (totalAttr v S - a)) ≤ r j) :
    -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - a)) ≤
      -lam * Real.log ((1 + ∑ i ∈ S, v' i * Real.exp (-r i / lam)) / (totalAttr v' S - a)) := by
  let A : ℝ := 1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)
  let B : ℝ := totalAttr v S - a
  let X : ℝ := A / B
  let A' : ℝ := 1 + ∑ i ∈ S, v' i * Real.exp (-r i / lam)
  let B' : ℝ := totalAttr v' S - a
  let Y : ℝ := A' / B'
  let C : ℝ := ∑ i ∈ S, (v' i - v i) * Real.exp (-r i / lam)
  let D : ℝ := ∑ i ∈ S, (v' i - v i)
  have hA_pos : 0 < A := by
    have h0 : 0 ≤ ∑ i ∈ S, v i * Real.exp (-r i / lam) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (Real.exp_pos _).le
    dsimp only [A]
    linarith
  have hB_pos : 0 < B := by
    dsimp only [B]
    linarith [one_le_totalAttr hv S]
  have hA'_pos : 0 < A' := by
    have h0 : 0 ≤ ∑ i ∈ S, v' i * Real.exp (-r i / lam) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv' i) (Real.exp_pos _).le
    dsimp only [A']
    linarith
  have hB'_pos : 0 < B' := by
    dsimp only [B']
    linarith [one_le_totalAttr hv' S]
  have hX_pos : 0 < X := div_pos hA_pos hB_pos
  have hY_pos : 0 < Y := div_pos hA'_pos hB'_pos
  have hA'_eq : A' = A + C := by
    dsimp only [A', A, C]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hB'_eq : B' = B + D := by
    dsimp only [B', B, D]
    rw [totalAttr_def, totalAttr_def]
    have hsum : ∑ i ∈ S, v' i = ∑ i ∈ S, v i + ∑ i ∈ S, (v' i - v i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hC_le : C ≤ D * X := by
    calc C = ∑ i ∈ S, (v' i - v i) * Real.exp (-r i / lam) := rfl
      _ ≤ ∑ i ∈ S, (v' i - v i) * X := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hri : -lam * Real.log X ≤ r i := hitem i hi
        have hlog_ge : -r i / lam ≤ Real.log X := by
          rw [div_le_iff₀ hlam]
          linarith
        have hexp_le : Real.exp (-r i / lam) ≤ X :=
          (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log hX_pos)
        exact mul_le_mul_of_nonneg_left hexp_le (sub_nonneg.mpr (hle i hi))
      _ = D * X := by rw [← Finset.sum_mul]
  have hAX : A = X * B := by
    dsimp only [X]
    field_simp [hB_pos.ne']
  have hA'_le : A' ≤ X * B' := by
    rw [hA'_eq, hB'_eq]
    linarith
  have hY_le_X : Y ≤ X := (div_le_iff₀ hB'_pos).mpr hA'_le
  have hlog_le : Real.log Y ≤ Real.log X := Real.log_le_log hY_pos hY_le_X
  change -lam * Real.log X ≤ -lam * Real.log Y
  nlinarith

private lemma exp_ratio_eq_aDagger_ratio {r v : Fin N → ℝ} (vTotVal ρ₀ : ℝ)
    (S : Finset (Fin N)) (lam : ℝ) :
    (Real.exp ρ₀ * (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam))) /
      (Real.exp ρ₀ * totalAttr v S - (Real.exp ρ₀ - 1) * (1 + vTotVal)) =
      (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - aDagger vTotVal ρ₀) := by
  have he : Real.exp ρ₀ ≠ 0 := (Real.exp_pos ρ₀).ne'
  have hden2 : Real.exp ρ₀ * totalAttr v S - (Real.exp ρ₀ - 1) * (1 + vTotVal) =
      Real.exp ρ₀ * (totalAttr v S - aDagger vTotVal ρ₀) := by
    rw [aDagger_def, Real.exp_neg]
    field_simp [he]
  rw [hden2, mul_div_mul_left _ _ he]

end SharedHelpers

section ConstantModel

variable {N : ℕ}

/-- **Lemma D.2 (`lem: optimal condition jin`, dual-multiplier form)**: if `S_star` is an optimal
assortment for `constRobustRevenue r v hv ρ` with `0 ≤ ρ` and `0 ≤ lamStar` attains the dual
supremum at `S_star`, then every positive-attraction item `j ∈ S_star` satisfies
`constRobustRevenue r v hv ρ S_star + lamStar * ρ ≤ r j`. -/
theorem const_opt_dual_item_ge_of_eq {K : ℕ} {r v : Fin N → ℝ} {ρ lamStar : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i) (hρ : 0 ≤ ρ)
    (hlam : 0 ≤ lamStar) (hopt : IsOptAssortment (constRobustRevenue r v hv ρ) K S_star)
    (heq : constDualObj r v ρ S_star lamStar = constRobustRevenue r v hv ρ S_star) :
    ∀ j ∈ S_star, 0 < v j → constRobustRevenue r v hv ρ S_star + lamStar * ρ ≤ r j := by
  intro j hj hvj
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [← heq, constDualObj_zero, zero_mul, add_zero]
    exact hr j
  · by_contra hlt
    push Not at hlt
    have hlt' : r j < -lamStar * Real.log ((1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lamStar)) /
        (totalAttr v S_star - 0)) := by
      rw [← heq, constDualObj_def] at hlt
      simpa only [sub_zero] using by linarith
    have hdual_lt := dualExpr_lt_erase_of_lt hv zero_lt_one hlam_pos hj hvj hlt'
    have hdrop : constDualObj r v ρ S_star lamStar <
        constDualObj r v ρ (S_star.erase j) lamStar := by
      rw [constDualObj_def, constDualObj_def]
      simp only [sub_zero] at hdual_lt
      linarith
    rw [isOptAssortment_iff] at hopt
    have hcard : (S_star.erase j).card ≤ K := le_trans Finset.card_erase_le hopt.1
    have hle1 : constRobustRevenue r v hv ρ (S_star.erase j) ≤
        constRobustRevenue r v hv ρ S_star := hopt.2 _ hcard
    have hle2 : constDualObj r v ρ (S_star.erase j) lamStar ≤
        constRobustRevenue r v hv ρ (S_star.erase j) :=
      constDualObj_le_constRobustRevenue hr hv hρ hlam_pos.le _
    linarith

/-- **Lemma D.2 (`lem: optimal condition jin`, `0 < ρ`)**: for `0 < ρ` and an optimal assortment
`S_star` for `constRobustRevenue r v hv ρ`, there exists an optimal dual multiplier
`lamStar ∈ Set.Icc 0 (rMax / ρ)` attaining `constRobustRevenue r v hv ρ S_star` such that
`constRobustRevenue r v hv ρ S_star + lamStar * ρ ≤ r j` for every `j ∈ S_star` with `0 < v j`. -/
theorem const_opt_dual_item_ge {K : ℕ} {r v : Fin N → ℝ} {rMax ρ : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hrMax : 0 ≤ rMax)
    (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) (hρ : 0 < ρ)
    (hopt : IsOptAssortment (constRobustRevenue r v hv ρ) K S_star) :
    ∃ lamStar ∈ Set.Icc 0 (rMax / ρ),
      constDualObj r v ρ S_star lamStar = constRobustRevenue r v hv ρ S_star ∧
      ∀ j ∈ S_star, 0 < v j → constRobustRevenue r v hv ρ S_star + lamStar * ρ ≤ r j := by
  obtain ⟨lamStar, hlam, heq⟩ :=
    exists_mem_Icc_constDualObj_eq hr hrMax hrm hv hρ S_star
  exact ⟨lamStar, hlam, heq,
    const_opt_dual_item_ge_of_eq hr hv hρ.le hlam.1 hopt heq⟩

/-- **Lemma D.2 (`lem: optimal condition jin`, `ρ = 0`)**: if `S_star` is an optimal assortment
for `constRobustRevenue r v hv 0`, then every positive-attraction item `j ∈ S_star` satisfies
`constRobustRevenue r v hv 0 S_star ≤ r j`. -/
theorem const_opt_zero_item_ge {K : ℕ} {r v : Fin N → ℝ} {S_star : Finset (Fin N)}
    (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i)
    (hopt : IsOptAssortment (constRobustRevenue r v hv 0) K S_star) :
    ∀ j ∈ S_star, 0 < v j → constRobustRevenue r v hv 0 S_star ≤ r j := by
  intro j hj hvj
  by_contra hlt
  push Not at hlt
  let S' := S_star.erase j
  let A : ℝ := ∑ i ∈ S', v i * r i
  let B : ℝ := totalAttr v S'
  have hB_pos : 0 < B := totalAttr_pos hv S'
  have hBv_pos : 0 < B + v j := add_pos hB_pos hvj
  have hnum_split : ∑ i ∈ S_star, v i * r i = A + v j * r j := by
    dsimp only [A, S']
    rw [← Finset.add_sum_erase S_star (fun i ↦ v i * r i) hj]
    ring
  have hden_split : totalAttr v S_star = B + v j := by
    dsimp only [B, S']
    rw [totalAttr_def, totalAttr_def, ← Finset.add_sum_erase S_star v hj]
    ring
  have hS : constRobustRevenue r v hv 0 S_star = (A + v j * r j) / (B + v j) := by
    rw [constRobustRevenue_zero_eq hr hv S_star, hnum_split, hden_split]
  have hS' : constRobustRevenue r v hv 0 S' = A / B :=
    constRobustRevenue_zero_eq hr hv S'
  rw [hS] at hlt
  have hmul : r j * (B + v j) < A + v j * r j := (lt_div_iff₀ hBv_pos).mp hlt
  have hAB : r j * B < A := by linarith
  have hv_lt : r j * B * v j < A * v j := mul_lt_mul_of_pos_right hAB hvj
  have hcross : (A + v j * r j) * B < A * (B + v j) := by linarith
  have hbetter : constRobustRevenue r v hv 0 S_star < constRobustRevenue r v hv 0 S' := by
    rw [hS, hS']
    exact (div_lt_div_iff₀ hBv_pos hB_pos).mpr hcross
  rw [isOptAssortment_iff] at hopt
  have hopt_le : constRobustRevenue r v hv 0 S' ≤ constRobustRevenue r v hv 0 S_star :=
    hopt.2 S' (le_trans Finset.card_erase_le hopt.1)
  linarith

/-- **Lemma D.1 (`lem:_monotonicity_1`, localized parameter inequality)**: for any `0 ≤ ρ`, if
`S_star` is optimal for `constRobustRevenue r v hv ρ`, all items in `S_star` have `0 < v j`, and
`v i ≤ v' i` holds for every `i ∈ S_star`, then
`constRobustRevenue r v hv ρ S_star ≤ constRobustRevenue r v' hv' ρ S_star`. -/
theorem constRobustRevenue_mono_of_opt_mem {K : ℕ} {r v v' : Fin N → ℝ} {ρ : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 ≤ v' i)
    (hle : ∀ i ∈ S_star, v i ≤ v' i) (hρ : 0 ≤ ρ)
    (hopt : IsOptAssortment (constRobustRevenue r v hv ρ) K S_star)
    (hv_pos : ∀ j ∈ S_star, 0 < v j) :
    constRobustRevenue r v hv ρ S_star ≤ constRobustRevenue r v' hv' ρ S_star := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · let R_star : ℝ := constRobustRevenue r v hv 0 S_star
    let A : ℝ := ∑ i ∈ S_star, v i * r i
    let B : ℝ := totalAttr v S_star
    let C : ℝ := ∑ i ∈ S_star, (v' i - v i) * r i
    let D : ℝ := ∑ i ∈ S_star, (v' i - v i)
    have hB_pos : 0 < B := totalAttr_pos hv S_star
    have hB'_pos : 0 < totalAttr v' S_star := totalAttr_pos hv' S_star
    have hR_eq : R_star = A / B := constRobustRevenue_zero_eq hr hv S_star
    have hA_eq : A = R_star * B := by
      rw [hR_eq]
      field_simp [hB_pos.ne']
    have hnum_eq : ∑ i ∈ S_star, v' i * r i = A + C := by
      dsimp only [A, C]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hden_eq : totalAttr v' S_star = B + D := by
      dsimp only [B, D]
      rw [totalAttr_def, totalAttr_def]
      have hsum : ∑ i ∈ S_star, v' i = ∑ i ∈ S_star, v i + ∑ i ∈ S_star, (v' i - v i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hitem : ∀ i ∈ S_star, R_star ≤ r i := fun i hi ↦
      const_opt_zero_item_ge hr hv hopt i hi (hv_pos i hi)
    have hDR_le_C : D * R_star ≤ C := by
      calc D * R_star = ∑ i ∈ S_star, (v' i - v i) * R_star := by rw [Finset.sum_mul]
        _ ≤ ∑ i ∈ S_star, (v' i - v i) * r i := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hitem i hi) (sub_nonneg.mpr (hle i hi))
        _ = C := rfl
    have hmul_le : R_star * totalAttr v' S_star ≤ ∑ i ∈ S_star, v' i * r i := by
      rw [hnum_eq, hden_eq]
      linarith
    rw [constRobustRevenue_zero_eq hr hv' S_star]
    exact (le_div_iff₀ hB'_pos).mpr hmul_le
  · obtain ⟨rMax, hrMax, hrm⟩ := exists_rMax hr
    obtain ⟨lamStar, hlam, heq, hitem⟩ :=
      const_opt_dual_item_ge hr hrMax hrm hv hρ_pos hopt
    rcases hlam.1.eq_or_lt with h0 | hlam_pos
    · rw [← heq, ← h0, constDualObj_zero, constRobustRevenue_def]
      exact robustRevenue_nonneg hr _ _
    · have hitem' : ∀ j ∈ S_star, -lamStar * Real.log
          ((1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lamStar)) / (totalAttr v S_star - 0)) ≤
            r j := fun j hj ↦ by
        have hj_bound := hitem j hj (hv_pos j hj)
        rw [← heq, constDualObj_def] at hj_bound
        simpa only [sub_zero] using by linarith
      have hmono := dualExpr_le_of_item_ge hv hv' zero_lt_one hlam_pos hle hitem'
      have hdual_le : constDualObj r v ρ S_star lamStar ≤
          constDualObj r v' ρ S_star lamStar := by
        rw [constDualObj_def, constDualObj_def]
        simp only [sub_zero] at hmono
        linarith
      calc constRobustRevenue r v hv ρ S_star
          = constDualObj r v ρ S_star lamStar := heq.symm
        _ ≤ constDualObj r v' ρ S_star lamStar := hdual_le
        _ ≤ constRobustRevenue r v' hv' ρ S_star :=
          constDualObj_le_constRobustRevenue hr hv' hρ_pos.le hlam.1 S_star

/-- **Lemma D.1 (`lem:_monotonicity_1`, `lem:_monotonicity_1_main`)**: for any `0 ≤ ρ`, if
`S_star` is optimal for `constRobustRevenue r v hv ρ`, all items in `S_star` have `0 < v j`, and
`v i ≤ v' i` holds for all items `i`, then
`constRobustRevenue r v hv ρ S_star ≤ constRobustRevenue r v' hv' ρ S_star`. -/
theorem constRobustRevenue_mono_of_opt {K : ℕ} {r v v' : Fin N → ℝ} {ρ : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 ≤ v' i)
    (hle : ∀ i, v i ≤ v' i) (hρ : 0 ≤ ρ)
    (hopt : IsOptAssortment (constRobustRevenue r v hv ρ) K S_star)
    (hv_pos : ∀ j ∈ S_star, 0 < v j) :
    constRobustRevenue r v hv ρ S_star ≤ constRobustRevenue r v' hv' ρ S_star :=
  constRobustRevenue_mono_of_opt_mem hr hv hv' (fun i _ ↦ hle i) hρ hopt hv_pos

/-- **Lemma D.1 for Algorithm 1 (`PR²B-C`)**: any output `S_hat` satisfying `IsPR2BCOutput` under
pessimistic attraction estimates `vLCB S_seq choices η ≤ v'` satisfies
`constRobustRevenue r (vLCB S_seq choices η) hv ρ S_hat ≤ constRobustRevenue r v' hv' ρ S_hat`. -/
theorem constRobustRevenue_mono_of_isPR2BCOutput {K n : ℕ} {r v' : Fin N → ℝ} {ρ η : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {choices : Fin n → Fin (N + 1)}
    {hv : ∀ i, 0 ≤ vLCB S_seq choices η i} {S_hat : Finset (Fin N)}
    (hr : ∀ i, 0 ≤ r i) (hv' : ∀ i, 0 ≤ v' i) (hle : ∀ i, vLCB S_seq choices η i ≤ v' i)
    (hρ : 0 ≤ ρ) (hout : IsPR2BCOutput r K ρ η S_seq choices hv S_hat) :
    constRobustRevenue r (vLCB S_seq choices η) hv ρ S_hat ≤
      constRobustRevenue r v' hv' ρ S_hat := by
  rw [isPR2BCOutput_iff] at hout
  exact constRobustRevenue_mono_of_opt hr hv hv' hle hρ hout.1 hout.2

end ConstantModel

section VaryingModel

variable {N : ℕ}

/-- Every `varyingDualObj` value at `lam ≥ 0` lower-bounds `pr2bvObj`. -/
theorem varyingDualObj_le_pr2bvObj {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ lam : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 ≤ ρ₀)
    (ha : aDagger vTotVal ρ₀ < 1) (S : Finset (Fin N)) (hlam : 0 ≤ lam) :
    varyingDualObj r v vTotVal ρ₀ S lam ≤ pr2bvObj r v vTotVal ρ₀ S := by
  obtain ⟨rMax, hrMax, hrm⟩ := exists_rMax hr
  rw [pr2bvObj_def]
  exact le_csSup (bddAbove_varyingDualObj hrMax hrm hv hvTot hρ₀ ha S)
    ⟨lam, Set.mem_Ici.mpr hlam, rfl⟩

/-- Algebraic equivalence between the `Real.exp ρ₀` ratio form in `lem: optimal condition new`
and the single-logarithm `aDagger` form. -/
theorem neg_mul_log_exp_div_eq {r v : Fin N → ℝ} (vTotVal ρ₀ : ℝ) (S : Finset (Fin N))
    (lam : ℝ) :
    -lam * Real.log ((Real.exp ρ₀ * (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam))) /
      (Real.exp ρ₀ * totalAttr v S - (Real.exp ρ₀ - 1) * (1 + vTotVal))) =
      -lam * Real.log ((1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) /
        (totalAttr v S - aDagger vTotVal ρ₀)) := by
  rw [exp_ratio_eq_aDagger_ratio vTotVal ρ₀ S lam]

/-- **Lemma D.4 (`lem: optimal condition new`, dual-multiplier form)**: if `S_star` is an optimal
assortment for `pr2bvObj r v vTotVal ρ₀` with `0 ≤ ρ₀`, `aDagger vTotVal ρ₀ < 1`, and
`0 ≤ lamStar` attains `pr2bvObj r v vTotVal ρ₀ S_star`, then every positive-attraction item
`j ∈ S_star` satisfies
`-lamStar * Real.log ((1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lamStar)) /`
`(totalAttr v S_star - aDagger vTotVal ρ₀)) ≤ r j`. -/
theorem varying_opt_dual_item_ge_of_eq {K : ℕ} {r v : Fin N → ℝ} {vTotVal ρ₀ lamStar : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i) (hvTot : 0 ≤ vTotVal)
    (hρ₀ : 0 ≤ ρ₀) (ha : aDagger vTotVal ρ₀ < 1) (hlam : 0 ≤ lamStar)
    (hopt : IsOptAssortment (pr2bvObj r v vTotVal ρ₀) K S_star)
    (heq : varyingDualObj r v vTotVal ρ₀ S_star lamStar = pr2bvObj r v vTotVal ρ₀ S_star) :
    ∀ j ∈ S_star, 0 < v j →
      -lamStar * Real.log ((1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lamStar)) /
        (totalAttr v S_star - aDagger vTotVal ρ₀)) ≤ r j := by
  intro j hj hvj
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simpa only [neg_zero, zero_mul] using hr j
  · by_contra hlt
    push Not at hlt
    have hdual_lt := dualExpr_lt_erase_of_lt hv ha hlam_pos hj hvj hlt
    have hdrop : varyingDualObj r v vTotVal ρ₀ S_star lamStar <
        varyingDualObj r v vTotVal ρ₀ (S_star.erase j) lamStar := by
      rw [varyingDualObj_eq_neg_mul_log hv ha S_star lamStar,
        varyingDualObj_eq_neg_mul_log hv ha (S_star.erase j) lamStar]
      exact hdual_lt
    rw [isOptAssortment_iff] at hopt
    have hcard : (S_star.erase j).card ≤ K := le_trans Finset.card_erase_le hopt.1
    have hle1 : pr2bvObj r v vTotVal ρ₀ (S_star.erase j) ≤ pr2bvObj r v vTotVal ρ₀ S_star :=
      hopt.2 _ hcard
    have hle2 : varyingDualObj r v vTotVal ρ₀ (S_star.erase j) lamStar ≤
        pr2bvObj r v vTotVal ρ₀ (S_star.erase j) :=
      varyingDualObj_le_pr2bvObj hr hv hvTot hρ₀ ha (S_star.erase j) hlam_pos.le
    linarith

/-- **Lemma D.4 (`lem: optimal condition new`, `0 < ρ₀`)**: for `0 < ρ₀`,
`aDagger vTotVal ρ₀ < 1`, and an optimal assortment `S_star` for `pr2bvObj r v vTotVal ρ₀`, there
exists `lamStar ∈ Set.Icc 0 (varyingDualBound rMax v vTotVal ρ₀ S_star)` attaining
`pr2bvObj r v vTotVal ρ₀ S_star` such that every `j ∈ S_star` with `0 < v j` satisfies
`-lamStar * Real.log ((1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lamStar)) /`
`(totalAttr v S_star - aDagger vTotVal ρ₀)) ≤ r j`. -/
theorem varying_opt_dual_item_ge {K : ℕ} {r v : Fin N → ℝ} {rMax vTotVal ρ₀ : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hrMax : 0 ≤ rMax)
    (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀)
    (ha : aDagger vTotVal ρ₀ < 1)
    (hopt : IsOptAssortment (pr2bvObj r v vTotVal ρ₀) K S_star) :
    ∃ lamStar ∈ Set.Icc 0 (varyingDualBound rMax v vTotVal ρ₀ S_star),
      varyingDualObj r v vTotVal ρ₀ S_star lamStar = pr2bvObj r v vTotVal ρ₀ S_star ∧
      ∀ j ∈ S_star, 0 < v j →
        -lamStar * Real.log ((1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lamStar)) /
          (totalAttr v S_star - aDagger vTotVal ρ₀)) ≤ r j := by
  obtain ⟨lamStar, hlam, heq⟩ :=
    exists_mem_Icc_varyingDualObj_eq_pr2bvObj hr hrMax hrm hv hvTot hρ₀ ha S_star
  exact ⟨lamStar, hlam, heq,
    varying_opt_dual_item_ge_of_eq hr hv hvTot hρ₀.le ha hlam.1 hopt heq⟩

/-- **Lemma D.4 (`lem: optimal condition new`, explicit `exp ρ₀` ratio form)**: under the
hypotheses of `varying_opt_dual_item_ge`, the attained dual multiplier `lamStar` satisfies the
explicit `Real.exp ρ₀` ratio inequality (which holds trivially as `0 ≤ r j` at `lamStar = 0`). -/
theorem varying_opt_dual_item_ge_exp {K : ℕ} {r v : Fin N → ℝ} {rMax vTotVal ρ₀ : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hrMax : 0 ≤ rMax)
    (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀)
    (ha : aDagger vTotVal ρ₀ < 1)
    (hopt : IsOptAssortment (pr2bvObj r v vTotVal ρ₀) K S_star) :
    ∃ lamStar ∈ Set.Icc 0 (varyingDualBound rMax v vTotVal ρ₀ S_star),
      varyingDualObj r v vTotVal ρ₀ S_star lamStar = pr2bvObj r v vTotVal ρ₀ S_star ∧
      ∀ j ∈ S_star, 0 < v j →
        -lamStar * Real.log ((Real.exp ρ₀ * (1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lamStar))) /
          (Real.exp ρ₀ * totalAttr v S_star - (Real.exp ρ₀ - 1) * (1 + vTotVal))) ≤ r j := by
  obtain ⟨lamStar, hlam, heq, hitem⟩ :=
    varying_opt_dual_item_ge hr hrMax hrm hv hvTot hρ₀ ha hopt
  refine ⟨lamStar, hlam, heq, fun j hj hvj ↦ ?_⟩
  rw [neg_mul_log_exp_div_eq vTotVal ρ₀ S_star lamStar]
  exact hitem j hj hvj

/-- **Lemma D.4 (`lem: optimal condition new`, `ρ₀ = 0`)**: if `S_star` is optimal for
`pr2bvObj r v vTotVal 0`, then every positive-attraction item `j ∈ S_star` satisfies
`pr2bvObj r v vTotVal 0 S_star ≤ r j`. -/
theorem varying_opt_zero_item_ge {K : ℕ} {r v : Fin N → ℝ} {vTotVal : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i)
    (hopt : IsOptAssortment (pr2bvObj r v vTotVal 0) K S_star) :
    ∀ j ∈ S_star, 0 < v j → pr2bvObj r v vTotVal 0 S_star ≤ r j := by
  have hopt0 : IsOptAssortment (constRobustRevenue r v hv 0) K S_star := by
    rw [isOptAssortment_iff] at hopt ⊢
    refine ⟨hopt.1, fun S' hS' ↦ ?_⟩
    rw [← pr2bvObj_zero_eq_constRobustRevenue hr hv vTotVal S',
      ← pr2bvObj_zero_eq_constRobustRevenue hr hv vTotVal S_star]
    exact hopt.2 S' hS'
  intro j hj hvj
  rw [pr2bvObj_zero_eq_constRobustRevenue hr hv vTotVal S_star]
  exact const_opt_zero_item_ge hr hv hopt0 j hj hvj

/-- **Lemma D.3 (`lem:_monotonicity_2`, localized parameter inequality)**: for `0 ≤ ρ₀` with
`aDagger vTotVal ρ₀ < 1`, if `S_star` is optimal for `pr2bvObj r v vTotVal ρ₀`, all items in
`S_star` have `0 < v j`, and `v i ≤ v' i` holds for every `i ∈ S_star`, then
`pr2bvObj r v vTotVal ρ₀ S_star ≤ pr2bvObj r v' vTotVal ρ₀ S_star`. -/
theorem pr2bvObj_mono_of_opt_mem {K : ℕ} {r v v' : Fin N → ℝ} {vTotVal ρ₀ : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 ≤ v' i)
    (hle : ∀ i ∈ S_star, v i ≤ v' i) (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 ≤ ρ₀)
    (ha : aDagger vTotVal ρ₀ < 1) (hopt : IsOptAssortment (pr2bvObj r v vTotVal ρ₀) K S_star)
    (hv_pos : ∀ j ∈ S_star, 0 < v j) :
    pr2bvObj r v vTotVal ρ₀ S_star ≤ pr2bvObj r v' vTotVal ρ₀ S_star := by
  rcases hρ₀.eq_or_lt with rfl | hρ₀_pos
  · have hopt0 : IsOptAssortment (constRobustRevenue r v hv 0) K S_star := by
      rw [isOptAssortment_iff] at hopt ⊢
      refine ⟨hopt.1, fun S' hS' ↦ ?_⟩
      rw [← pr2bvObj_zero_eq_constRobustRevenue hr hv vTotVal S',
        ← pr2bvObj_zero_eq_constRobustRevenue hr hv vTotVal S_star]
      exact hopt.2 S' hS'
    rw [pr2bvObj_zero_eq_constRobustRevenue hr hv vTotVal S_star,
      pr2bvObj_zero_eq_constRobustRevenue hr hv' vTotVal S_star]
    exact constRobustRevenue_mono_of_opt_mem hr hv hv' hle le_rfl hopt0 hv_pos
  · obtain ⟨rMax, hrMax, hrm⟩ := exists_rMax hr
    obtain ⟨lamStar, hlam, heq, hitem⟩ :=
      varying_opt_dual_item_ge hr hrMax hrm hv hvTot hρ₀_pos ha hopt
    rcases hlam.1.eq_or_lt with h0 | hlam_pos
    · rw [← heq, ← h0, varyingDualObj_zero]
      simpa only [varyingDualObj_zero] using
        varyingDualObj_le_pr2bvObj hr hv' hvTot hρ₀_pos.le ha S_star le_rfl
    · have hitem' : ∀ j ∈ S_star, -lamStar * Real.log
          ((1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lamStar)) /
            (totalAttr v S_star - aDagger vTotVal ρ₀)) ≤ r j :=
        fun j hj ↦ hitem j hj (hv_pos j hj)
      have hmono := dualExpr_le_of_item_ge hv hv' ha hlam_pos hle hitem'
      have hdual_le : varyingDualObj r v vTotVal ρ₀ S_star lamStar ≤
          varyingDualObj r v' vTotVal ρ₀ S_star lamStar := by
        rw [varyingDualObj_eq_neg_mul_log hv ha S_star lamStar,
          varyingDualObj_eq_neg_mul_log hv' ha S_star lamStar]
        exact hmono
      calc pr2bvObj r v vTotVal ρ₀ S_star
          = varyingDualObj r v vTotVal ρ₀ S_star lamStar := heq.symm
        _ ≤ varyingDualObj r v' vTotVal ρ₀ S_star lamStar := hdual_le
        _ ≤ pr2bvObj r v' vTotVal ρ₀ S_star :=
          varyingDualObj_le_pr2bvObj hr hv' hvTot hρ₀_pos.le ha S_star hlam.1

/-- **Lemma D.3 (`lem:_monotonicity_2`)**: for `0 ≤ ρ₀` with `aDagger vTotVal ρ₀ < 1`, if
`S_star` is optimal for `pr2bvObj r v vTotVal ρ₀`, all items in `S_star` have `0 < v j`, and
`v i ≤ v' i` holds for all items `i`, then
`pr2bvObj r v vTotVal ρ₀ S_star ≤ pr2bvObj r v' vTotVal ρ₀ S_star`. -/
theorem pr2bvObj_mono_of_opt {K : ℕ} {r v v' : Fin N → ℝ} {vTotVal ρ₀ : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 ≤ v' i)
    (hle : ∀ i, v i ≤ v' i) (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 ≤ ρ₀)
    (ha : aDagger vTotVal ρ₀ < 1) (hopt : IsOptAssortment (pr2bvObj r v vTotVal ρ₀) K S_star)
    (hv_pos : ∀ j ∈ S_star, 0 < v j) :
    pr2bvObj r v vTotVal ρ₀ S_star ≤ pr2bvObj r v' vTotVal ρ₀ S_star :=
  pr2bvObj_mono_of_opt_mem hr hv hv' (fun i _ ↦ hle i) hvTot hρ₀ ha hopt hv_pos

/-- **Lemma D.3 (`lem:_monotonicity_2`, ground-truth `varyingRobustRevenue` comparison)**: when
`vTotVal = vTot v'`, `pr2bvObj r v (vTot v') ρ₀ S_star ≤ varyingRobustRevenue r v' hv' ρ₀ S_star`
under the hypotheses of `pr2bvObj_mono_of_opt`. -/
theorem pr2bvObj_le_varyingRobustRevenue_of_opt {K : ℕ} {r v v' : Fin N → ℝ} {ρ₀ : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 ≤ v' i)
    (hle : ∀ i, v i ≤ v' i) (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v') ρ₀ < 1)
    (hopt : IsOptAssortment (pr2bvObj r v (vTot v') ρ₀) K S_star)
    (hv_pos : ∀ j ∈ S_star, 0 < v j) :
    pr2bvObj r v (vTot v') ρ₀ S_star ≤ varyingRobustRevenue r v' hv' ρ₀ S_star := by
  rw [varyingRobustRevenue_eq_pr2bvObj hr hv' hρ₀ ha S_star]
  exact pr2bvObj_mono_of_opt hr hv hv' hle (vTot_nonneg hv') hρ₀ ha hopt hv_pos

/-- **Lemma D.3 for Algorithm 2 (`PR²B-V`)**: any output `S_hat` satisfying `IsPR2BVOutput` under
pessimistic attraction estimates `vLCB S_seq choices η ≤ v'` satisfies
`pr2bvObj r (vLCB S_seq choices η) vTotVal ρ₀ S_hat ≤ pr2bvObj r v' vTotVal ρ₀ S_hat`. -/
theorem pr2bvObj_mono_of_isPR2BVOutput {K n : ℕ} {r v' : Fin N → ℝ} {vTotVal ρ₀ η : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {choices : Fin n → Fin (N + 1)}
    {S_hat : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ vLCB S_seq choices η i)
    (hv' : ∀ i, 0 ≤ v' i) (hle : ∀ i, vLCB S_seq choices η i ≤ v' i)
    (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 ≤ ρ₀) (ha : aDagger vTotVal ρ₀ < 1)
    (hout : IsPR2BVOutput r K vTotVal ρ₀ η S_seq choices S_hat) :
    pr2bvObj r (vLCB S_seq choices η) vTotVal ρ₀ S_hat ≤ pr2bvObj r v' vTotVal ρ₀ S_hat := by
  rw [isPR2BVOutput_iff] at hout
  exact pr2bvObj_mono_of_opt hr hv hv' hle hvTot hρ₀ ha hout.1 hout.2

/-- **Lemma D.3 for Algorithm 2 (`PR²B-V`, ground-truth `varyingRobustRevenue` comparison)**: when
`vTotVal = vTot v'`, any output `S_hat` satisfying `IsPR2BVOutput` satisfies
`pr2bvObj r (vLCB S_seq choices η) (vTot v') ρ₀ S_hat ≤`
`varyingRobustRevenue r v' hv' ρ₀ S_hat`. -/
theorem pr2bvObj_le_varyingRobustRevenue_of_isPR2BVOutput {K n : ℕ} {r v' : Fin N → ℝ}
    {ρ₀ η : ℝ} {S_seq : Fin n → Finset (Fin N)} {choices : Fin n → Fin (N + 1)}
    {S_hat : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ vLCB S_seq choices η i)
    (hv' : ∀ i, 0 ≤ v' i) (hle : ∀ i, vLCB S_seq choices η i ≤ v' i) (hρ₀ : 0 ≤ ρ₀)
    (ha : aDagger (vTot v') ρ₀ < 1)
    (hout : IsPR2BVOutput r K (vTot v') ρ₀ η S_seq choices S_hat) :
    pr2bvObj r (vLCB S_seq choices η) (vTot v') ρ₀ S_hat ≤
      varyingRobustRevenue r v' hv' ρ₀ S_hat := by
  rw [isPR2BVOutput_iff] at hout
  exact pr2bvObj_le_varyingRobustRevenue_of_opt hr hv hv' hle hρ₀ ha hout.1 hout.2

end VaryingModel

end Papers.arxiv_2602_10696
