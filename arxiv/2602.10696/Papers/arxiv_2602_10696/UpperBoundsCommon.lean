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
public import Papers.arxiv_2602_10696.Concentration
public import Papers.arxiv_2602_10696.Monotonicity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shared Perturbation, Dual Coefficient, and Effective-Weight Upper-Bound Lemmas

This module defines `minObsCount` and `cRho` and establishes the shared perturbation, logarithmic,
and effective-weight summation bounds used across the suboptimality upper bounds for Algorithms 1
(PR²B-C) and 2 (PR²B-V) in Lu, Han, Zhong, Zhou, and Blanchet,
*Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10696.minObsCount`: minimum item observation count `min_{i ∈ S⋆} n_i`.
* `Papers.arxiv_2602_10696.cRho`: constant-radius dual perturbation factor `C(ρ) ∈ [1, 2]`.
* `Papers.arxiv_2602_10696.constRobustRevenue_sub_le`,
  `Papers.arxiv_2602_10696.pr2bvObj_sub_le`: attraction-perturbation bounds for Example 1 and
  Example 2 dual objectives.
* `Papers.arxiv_2602_10696.nonuniform_effective_bounds`,
  `Papers.arxiv_2602_10696.uniform_effective_bounds`: non-uniform (`K`) and uniform (`√K`)
  reductions of effective-weight sums.

## Source correspondence

* `tex/appendix/proof_main_jin.tex`: Appendix B.1–B.2 (`thm:_algorithm_design_1_general`,
  `thm:_algorithm_design_1`).
* `tex/appendix/proof_main_new.tex`: Appendix C.1–C.2 (`thm:_algorithm_design_general_2`,
  `thm:_algorithm_design_2`).
-/

public section

namespace Papers.arxiv_2602_10696

open scoped BigOperators

section Helpers

/-- Minimum observation count `min_{i ∈ S_star} n_i` over items in `S_star` (`0` when `S_star`
is empty). -/
noncomputable def minObsCount {N n : ℕ} (S_seq : Fin n → Finset (Fin N))
    (S_star : Finset (Fin N)) : ℝ :=
  sInf ((fun i ↦ (obsCount S_seq i : ℝ)) '' (S_star : Set (Fin N)))

lemma minObsCount_def {N n : ℕ} (S_seq : Fin n → Finset (Fin N)) (S_star : Finset (Fin N)) :
    minObsCount S_seq S_star =
      sInf ((fun i ↦ (obsCount S_seq i : ℝ)) '' (S_star : Set (Fin N))) := by rfl

lemma minObsCount_nonneg {N n : ℕ} (S_seq : Fin n → Finset (Fin N))
    (S_star : Finset (Fin N)) : 0 ≤ minObsCount S_seq S_star := by
  rw [minObsCount_def]
  rcases S_star.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine le_csInf ?_ ?_
    · obtain ⟨i₀, hi₀⟩ := hne
      exact ⟨_, ⟨i₀, hi₀, rfl⟩⟩
    · rintro _ ⟨i, _, rfl⟩
      exact Nat.cast_nonneg _

lemma minObsCount_le {N n : ℕ} (S_seq : Fin n → Finset (Fin N)) {S_star : Finset (Fin N)}
    {i : Fin N} (hi : i ∈ S_star) :
    minObsCount S_seq S_star ≤ (obsCount S_seq i : ℝ) := by
  rw [minObsCount_def]
  exact csInf_le (S_star.finite_toSet.image _).bddBelow ⟨i, hi, rfl⟩

lemma minObsCount_pos {N n : ℕ} (S_seq : Fin n → Finset (Fin N)) {S_star : Finset (Fin N)}
    (hne : S_star.Nonempty) (hpos : ∀ i ∈ S_star, 0 < obsCount S_seq i) :
    0 < minObsCount S_seq S_star := by
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S_star (fun i ↦ (obsCount S_seq i : ℝ)) hne
  have hle : (obsCount S_seq i₀ : ℝ) ≤ minObsCount S_seq S_star := by
    rw [minObsCount_def]
    refine le_csInf ⟨_, ⟨i₀, hi₀, rfl⟩⟩ ?_
    rintro _ ⟨i, hi, rfl⟩
    exact hmin i hi
  exact lt_of_lt_of_le (Nat.cast_pos.mpr (hpos i₀ hi₀)) hle

/-- Constant-radius dual perturbation factor `C(ρ)` from Theorem B.1 (`0 < cRho ρ ≤ 2`, guarded
at `c = 0` and `ρ = 0`). -/
noncomputable def cRho (ρ : ℝ) : ℝ :=
  if 0 < ρ then
    min (sInf ((fun c ↦ c * max 2 (Real.exp (1 / c) - 1)) '' Set.Ioc 0 (1 / ρ))) (1 / ρ)
  else
    sInf ((fun c ↦ c * max 2 (Real.exp (1 / c) - 1)) '' Set.Ioi 0)

lemma cRho_def (ρ : ℝ) :
    cRho ρ = if 0 < ρ then
      min (sInf ((fun c ↦ c * max 2 (Real.exp (1 / c) - 1)) '' Set.Ioc 0 (1 / ρ))) (1 / ρ)
    else
      sInf ((fun c ↦ c * max 2 (Real.exp (1 / c) - 1)) '' Set.Ioi 0) := by rfl

private lemma one_le_c_mul_max {c : ℝ} (hc : 0 < c) :
    1 ≤ c * max 2 (Real.exp (1 / c) - 1) := by
  have hexp : 1 / c + 1 ≤ Real.exp (1 / c) := Real.add_one_le_exp (1 / c)
  have hmax : 1 / c ≤ max 2 (Real.exp (1 / c) - 1) := le_trans (by linarith) (le_max_right _ _)
  calc (1 : ℝ) = c * (1 / c) := (mul_one_div_cancel hc.ne').symm
    _ ≤ c * max 2 (Real.exp (1 / c) - 1) := mul_le_mul_of_nonneg_left hmax hc.le

lemma one_le_cRho_zero : 1 ≤ cRho 0 := by
  rw [cRho_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0))]
  refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨c, hc, rfl⟩
  exact one_le_c_mul_max hc

lemma cRho_pos {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < cRho ρ := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · exact lt_of_lt_of_le zero_lt_one one_le_cRho_zero
  · rw [cRho_def, ite_eq_left_iff.mpr (fun h ↦ absurd hρ_pos h)]
    have hinf : 1 ≤ sInf ((fun c ↦ c * max 2 (Real.exp (1 / c) - 1)) '' Set.Ioc 0 (1 / ρ)) := by
      refine le_csInf ⟨_, ⟨1 / ρ, ⟨div_pos zero_lt_one hρ_pos, le_rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨c, hc, rfl⟩
      exact one_le_c_mul_max hc.1
    exact lt_min (lt_of_lt_of_le zero_lt_one hinf) (div_pos zero_lt_one hρ_pos)

private lemma exp_one_sub_one_lt_two : Real.exp 1 - 1 < 2 := by
  linarith [Real.exp_one_lt_d9]

lemma cRho_le_two {ρ : ℝ} (hρ : 0 ≤ ρ) : cRho ρ ≤ 2 := by
  have hg1 : (1 : ℝ) * max 2 (Real.exp (1 / 1) - 1) = 2 := by
    simp [max_eq_left exp_one_sub_one_lt_two.le]
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · rw [cRho_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0))]
    refine le_trans (csInf_le ⟨1, ?_⟩ ⟨1, zero_lt_one, rfl⟩) hg1.le
    rintro _ ⟨c, hc, rfl⟩
    exact one_le_c_mul_max hc
  · rw [cRho_def, ite_eq_left_iff.mpr (fun h ↦ absurd hρ_pos h)]
    by_cases hρ1 : ρ ≤ 1
    · have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 (1 / ρ) := ⟨zero_lt_one, (one_le_div hρ_pos).mpr hρ1⟩
      have hle : sInf ((fun c ↦ c * max 2 (Real.exp (1 / c) - 1)) '' Set.Ioc 0 (1 / ρ)) ≤ 2 := by
        refine le_trans (csInf_le ⟨1, ?_⟩ ⟨1, h1_mem, rfl⟩) hg1.le
        rintro _ ⟨c, hc, rfl⟩
        exact one_le_c_mul_max hc.1
      exact le_trans (min_le_left _ _) hle
    · push Not at hρ1
      exact le_trans (min_le_right _ _) (((div_le_one hρ_pos).mpr hρ1.le).trans (by norm_num))

lemma cRho_zero_le : cRho 0 ≤ 2 / Real.log 3 := by
  rw [cRho_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0))]
  have hc0 : 0 < 1 / Real.log 3 := div_pos zero_lt_one (Real.log_pos (by norm_num))
  have hval : (1 / Real.log 3) * max 2 (Real.exp (1 / (1 / Real.log 3)) - 1) =
      2 / Real.log 3 := by
    rw [one_div_one_div, Real.exp_log (by norm_num)]; norm_num; ring
  refine le_trans (csInf_le ⟨1, ?_⟩ ⟨1 / Real.log 3, hc0, rfl⟩) hval.le
  rintro _ ⟨c, hc, rfl⟩; exact one_le_c_mul_max hc

private lemma two_div_log_three_add_one_lt_three : 2 / Real.log 3 + 1 < 3 := by
  have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog3_gt : 1 < Real.log 3 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp3
  have hdiv_lt : 2 / Real.log 3 < 2 :=
    (div_lt_iff₀ (zero_lt_one.trans hlog3_gt)).mpr (by linarith)
  linarith

lemma constRobustRevenue_empty' {N : ℕ} {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) (ρ : ℝ) : constRobustRevenue r v hv ρ ∅ = 0 := by
  rw [constRobustRevenue_def]
  refine le_antisymm ?_ (robustRevenue_nonneg hr _ _)
  have hle := robustRevenue_le_expectedRevenue hr (self_mem_klBall (mnlPMF v hv ∅) ρ)
  have h0 : expectedRevenue r (mnlPMF v hv ∅) = 0 := by
    rw [expectedRevenue_def]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [mnlPMF_apply_succ_of_notMem v hv (Finset.notMem_empty i)]; simp
  linarith

lemma varyingRobustRevenue_empty' {N : ℕ} {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) (ρ₀ : ℝ) : varyingRobustRevenue r v hv ρ₀ ∅ = 0 := by
  rw [varyingRobustRevenue_def, ← constRobustRevenue_def]
  exact constRobustRevenue_empty' hr hv _

lemma subOpt_eq_zero_of_obj_star_zero {N K : ℕ} (obj : Finset (Fin N) → ℝ)
    {S_star S_hat : Finset (Fin N)} (hopt : IsOptAssortment obj K S_star)
    (hhat_card : S_hat.card ≤ K) (hhat_nn : 0 ≤ obj S_hat) (hstar0 : obj S_star = 0) :
    subOpt obj K S_hat = 0 := by
  rw [subOpt_eq_sub hopt, hstar0]
  have hhat_le : obj S_hat ≤ 0 := hstar0 ▸ (isOptAssortment_iff.mp hopt).2 S_hat hhat_card
  linarith

private lemma dual_ratio_sub_one_le_simple {N : ℕ} {r v v' : Fin N → ℝ} {lam : ℝ}
    {S_star : Finset (Fin N)} (hv' : ∀ i, 0 ≤ v' i) (hle : ∀ i ∈ S_star, v' i ≤ v i)
    (_hlam : 0 < lam) :
    let A := 1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lam)
    let A' := 1 + ∑ i ∈ S_star, v' i * Real.exp (-r i / lam)
    let B := totalAttr v S_star
    let B' := totalAttr v' S_star
    (A' / B') * (B / A) - 1 ≤ (B - B') / B' := by
  intro A A' B B'
  have hB'_pos : 0 < B' := totalAttr_pos hv' S_star
  have hA'_le_A : A' ≤ A := by
    dsimp only [A', A]; gcongr with i hi; exact hle i hi
  have hA'_pos : 0 < A' := by
    dsimp only [A']
    linarith [Finset.sum_nonneg (s := S_star) fun i _ ↦
      mul_nonneg (hv' i) (Real.exp_pos (-r i / lam)).le]
  have hA_pos : 0 < A := lt_of_lt_of_le hA'_pos hA'_le_A
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; rw [totalAttr_def]
    linarith [Finset.sum_nonneg fun i hi ↦ le_trans (hv' i) (hle i hi)]
  have hdiv : (A' / B') * (B / A) ≤ B / B' := by
    rw [div_mul_div_comm, mul_comm A' B, ← div_mul_div_comm]
    exact mul_le_of_le_one_right (div_nonneg hB_nn hB'_pos.le) ((div_le_one hA_pos).mpr hA'_le_A)
  exact (sub_le_sub_right hdiv 1).trans_eq (by field_simp [hB'_pos.ne'])

private lemma dual_ratio_sub_one_le_exp {N : ℕ} {r v v' : Fin N → ℝ} {rMax lam : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax)
    (hv' : ∀ i, 0 ≤ v' i) (hle : ∀ i ∈ S_star, v' i ≤ v i) (hlam : 0 < lam) :
    let A := 1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lam)
    let A' := 1 + ∑ i ∈ S_star, v' i * Real.exp (-r i / lam)
    let B := totalAttr v S_star
    let B' := totalAttr v' S_star
    lam * ((A' / B') * (B / A) - 1) ≤
      lam * Real.exp (rMax / lam) * (1 - Real.exp (-rMax / lam)) * ((B - B') / B') := by
  intro A A' B B'
  have hB'_pos : 0 < B' := totalAttr_pos hv' S_star
  have hB_ge : B' ≤ B := by
    dsimp only [B, B']; rw [totalAttr_def, totalAttr_def]; gcongr with i hi; exact hle i hi
  have he_le1 : ∀ i, Real.exp (-r i / lam) ≤ 1 := fun i ↦
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr i)) hlam.le)
  have he_ge : ∀ i, Real.exp (-rMax / lam) ≤ Real.exp (-r i / lam) := fun i ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hrm i)) hlam.le)
  have he0_le1 : Real.exp (-rMax / lam) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrMax) hlam.le)
  have hA'_le_B' : A' ≤ B' := by
    dsimp only [A', B']; rw [totalAttr_def]
    gcongr with i _; exact mul_le_of_le_one_right (hv' i) (he_le1 i)
  have hA_sub : (B - B') * Real.exp (-rMax / lam) ≤ A - A' := by
    have hBB' : B - B' = ∑ i ∈ S_star, (v i - v' i) := by
      dsimp only [B, B']
      rw [totalAttr_def, totalAttr_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hAA' : A - A' = ∑ i ∈ S_star, (v i - v' i) * Real.exp (-r i / lam) := by
      dsimp only [A, A']; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hBB', hAA', Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (he_ge i) (sub_nonneg.mpr (hle i hi))
  have hA_low : B' * Real.exp (-rMax / lam) ≤ A := by
    have hB_low : B * Real.exp (-rMax / lam) ≤ A := by
      dsimp only [B, A]; rw [totalAttr_def, add_mul, one_mul, Finset.sum_mul]
      exact add_le_add he0_le1 (Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (he_ge i) (le_trans (hv' i) (hle i hi)))
    exact (mul_le_mul_of_nonneg_right hB_ge (Real.exp_pos _).le).trans hB_low
  have hA_pos : 0 < A := lt_of_lt_of_le (mul_pos hB'_pos (Real.exp_pos _)) hA_low
  have heq : (A' / B') * (B / A) - 1 = (A' * (B - B') - (A - A') * B') / (B' * A) := by
    field_simp [hB'_pos.ne', hA_pos.ne']; ring
  have hnum : A' * (B - B') - (A - A') * B' ≤ B' * (B - B') * (1 - Real.exp (-rMax / lam)) := by
    have h1 := mul_le_mul_of_nonneg_right hA'_le_B' (sub_nonneg.mpr hB_ge)
    have h2 := mul_le_mul_of_nonneg_right hA_sub hB'_pos.le
    linarith
  have hratio : (A' / B') * (B / A) - 1 ≤
      Real.exp (rMax / lam) * (1 - Real.exp (-rMax / lam)) * ((B - B') / B') := by
    rw [heq]
    have h1 : (A' * (B - B') - (A - A') * B') / (B' * A) ≤
        ((B - B') * (1 - Real.exp (-rMax / lam))) / A :=
      (div_le_div_of_nonneg_right hnum (mul_pos hB'_pos hA_pos).le).trans_eq
        (by field_simp [hB'_pos.ne', hA_pos.ne'])
    have h2 : ((B - B') * (1 - Real.exp (-rMax / lam))) / A ≤
        ((B - B') * (1 - Real.exp (-rMax / lam))) / (B' * Real.exp (-rMax / lam)) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (sub_nonneg.mpr hB_ge) (sub_nonneg.mpr he0_le1))
        (mul_pos hB'_pos (Real.exp_pos _)) hA_low
    refine h1.trans (h2.trans_eq ?_)
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (Real.exp _), neg_div, Real.exp_neg, inv_inv]; ring
  exact (mul_le_mul_of_nonneg_left hratio hlam.le).trans_eq (by ring)

private lemma constDualObj_sub_le_cRho {N : ℕ} {r v v' : Fin N → ℝ} {rMax ρ lam : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax)
    (hv' : ∀ i, 0 ≤ v' i) (hle : ∀ i ∈ S_star, v' i ≤ v i) (hρ : 0 ≤ ρ) (hlam : 0 < lam)
    (hlam_hi : 0 < ρ → lam ≤ rMax / ρ) :
    constDualObj r v ρ S_star lam - constDualObj r v' ρ S_star lam ≤
      cRho ρ * rMax * ((totalAttr v S_star - totalAttr v' S_star) / totalAttr v' S_star) := by
  let A := 1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lam)
  let A' := 1 + ∑ i ∈ S_star, v' i * Real.exp (-r i / lam)
  let B := totalAttr v S_star
  let B' := totalAttr v' S_star
  let D := (B - B') / B'
  have hB'_pos : 0 < B' := totalAttr_pos hv' S_star
  have hB_ge : B' ≤ B := by
    dsimp only [B, B']; rw [totalAttr_def, totalAttr_def]; gcongr with i hi; exact hle i hi
  have hD_nn : 0 ≤ D := div_nonneg (sub_nonneg.mpr hB_ge) hB'_pos.le
  have hA'_pos : 0 < A' := by
    dsimp only [A']
    linarith [Finset.sum_nonneg (s := S_star) fun i _ ↦
      mul_nonneg (hv' i) (Real.exp_pos (-r i / lam)).le]
  have hA_pos : 0 < A := by
    dsimp only [A]
    linarith [Finset.sum_nonneg fun i hi ↦
      mul_nonneg (le_trans (hv' i) (hle i hi)) (Real.exp_pos (-r i / lam)).le]
  have hB_pos : 0 < B := lt_of_lt_of_le hB'_pos hB_ge
  have hlog_step : constDualObj r v ρ S_star lam - constDualObj r v' ρ S_star lam ≤
      lam * ((A' / B') * (B / A) - 1) := by
    rw [constDualObj_def, constDualObj_def]
    have hdiv_pos : 0 < (A' / B') * (B / A) :=
      mul_pos (div_pos hA'_pos hB'_pos) (div_pos hB_pos hA_pos)
    have heq : -lam * Real.log (A / B) - lam * ρ - (-lam * Real.log (A' / B') - lam * ρ) =
        lam * Real.log ((A' / B') * (B / A)) := by
      rw [Real.log_mul (div_pos hA'_pos hB'_pos).ne' (div_pos hB_pos hA_pos).ne',
        Real.log_div hA'_pos.ne' hB'_pos.ne', Real.log_div hB_pos.ne' hA_pos.ne',
        Real.log_div hA_pos.ne' hB_pos.ne']; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hdiv_pos) hlam.le
  have hsimple : lam * ((A' / B') * (B / A) - 1) ≤ lam * D :=
    mul_le_mul_of_nonneg_left (dual_ratio_sub_one_le_simple hv' hle hlam) hlam.le
  rcases hrMax.eq_or_lt with hrm0 | hrMax_pos
  · have hr0 : ∀ i, r i = 0 := fun i ↦ le_antisymm (hrm0 ▸ hrm i) (hr i)
    have hAA' : A = B ∧ A' = B' := by
      dsimp only [A, A', B, B']; rw [totalAttr_def, totalAttr_def]; simp [hr0]
    rw [← hrm0, mul_zero, zero_mul]
    refine hlog_step.trans_eq ?_
    rw [hAA'.1, hAA'.2, div_self hB'_pos.ne', div_self hB_pos.ne', mul_one, sub_self, mul_zero]
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · have h0 : lam * D = 0 := by rw [← hD0, mul_zero]
    rw [show cRho ρ * rMax * D = 0 by rw [← hD0, mul_zero]]; linarith
  have h_for_c : ∀ {c : ℝ} (hc : 0 < c) (h_exp : c * rMax ≤ lam →
      lam * Real.exp (rMax / lam) * (1 - Real.exp (-rMax / lam)) ≤
        c * rMax * (Real.exp (1 / c) - 1)),
      lam * ((A' / B') * (B / A) - 1) ≤
        (c * max 2 (Real.exp (1 / c) - 1)) * (rMax * D) := by
    intro c hc h_exp
    by_cases hle_c : lam ≤ c * rMax
    · have hmax : (1 : ℝ) ≤ max 2 (Real.exp (1 / c) - 1) :=
        le_trans (by norm_num) (le_max_left _ _)
      calc lam * ((A' / B') * (B / A) - 1) ≤ lam * D := hsimple
        _ ≤ (c * 1) * (rMax * D) := by
            linarith [mul_le_mul_of_nonneg_right hle_c hD_pos.le]
        _ ≤ (c * max 2 (Real.exp (1 / c) - 1)) * (rMax * D) := by gcongr
    · push Not at hle_c
      have hexp := dual_ratio_sub_one_le_exp hr hrMax_pos.le hrm hv' hle hlam
      have h2 := mul_le_mul_of_nonneg_right (h_exp hle_c.le) hD_pos.le
      have hmax : Real.exp (1 / c) - 1 ≤ max 2 (Real.exp (1 / c) - 1) := le_max_right _ _
      calc lam * ((A' / B') * (B / A) - 1)
          ≤ (c * (Real.exp (1 / c) - 1)) * (rMax * D) := by linarith
        _ ≤ (c * max 2 (Real.exp (1 / c) - 1)) * (rMax * D) := by gcongr
  have hrD_pos : 0 < rMax * D := mul_pos hrMax_pos hD_pos
  have hbound : lam * ((A' / B') * (B / A) - 1) ≤ cRho ρ * (rMax * D) := by
    rw [← div_le_iff₀ hrD_pos]
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · rw [cRho_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0))]
      refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_; rintro _ ⟨c, hc, rfl⟩
      exact (div_le_iff₀ hrD_pos).mpr
        (h_for_c hc fun h ↦ exp_mul_one_sub_exp_le_of_le hrMax_pos.le hc h)
    · rw [cRho_def, ite_eq_left_iff.mpr (fun h ↦ absurd hρ_pos h)]
      refine le_min ?_ ?_
      · refine le_csInf ⟨_, ⟨1 / ρ, ⟨div_pos zero_lt_one hρ_pos, le_rfl⟩, rfl⟩⟩ ?_
        rintro _ ⟨c, hc, rfl⟩
        exact (div_le_iff₀ hrD_pos).mpr (h_for_c hc.1 fun h ↦
          exp_mul_one_sub_exp_le hrMax_pos.le hc.1 hρ_pos h (hlam_hi hρ_pos))
      · rw [div_le_iff₀ hrD_pos]
        have hlam_bd : lam ≤ (1 / ρ) * rMax := by
          simpa [one_div, div_eq_mul_inv, mul_comm] using hlam_hi hρ_pos
        exact hsimple.trans ((mul_le_mul_of_nonneg_right hlam_bd hD_pos.le).trans_eq (by ring))
  exact (hlog_step.trans hbound).trans_eq (by ring)

lemma constRobustRevenue_sub_le {N : ℕ} {r v v' : Fin N → ℝ} {rMax ρ : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 ≤ v' i) (hle : ∀ i ∈ S_star, v' i ≤ v i) (hρ : 0 ≤ ρ) :
    constRobustRevenue r v hv ρ S_star - constRobustRevenue r v' hv' ρ S_star ≤
      cRho ρ * rMax * ((totalAttr v S_star - totalAttr v' S_star) / totalAttr v' S_star) := by
  have hB'_pos : 0 < totalAttr v' S_star := totalAttr_pos hv' S_star
  have hB_ge : totalAttr v' S_star ≤ totalAttr v S_star := by
    rw [totalAttr_def, totalAttr_def]; gcongr with i hi; exact hle i hi
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · have hzero : ∀ (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i),
        constRobustRevenue r w hw 0 S_star = (∑ i ∈ S_star, w i * r i) / totalAttr w S_star := by
      intro w hw
      rw [constRobustRevenue_def, robustRevenue_zero hr, expectedRevenue_def,
        ← Finset.sum_subset (Finset.subset_univ S_star) fun i _ hi ↦ by
          rw [toReal_mnlPMF_apply, mnlWeight_succ_of_notMem w hi, zero_mul], Finset.sum_div]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [toReal_mnlPMF_apply, mnlWeight_succ_of_mem w hi, div_mul_eq_mul_div]
    rw [hzero v hv, hzero v' hv']
    have hnum'_nn : 0 ≤ ∑ i ∈ S_star, v' i * r i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv' i) (hr i)
    have hB_pos : 0 < totalAttr v S_star := totalAttr_pos hv S_star
    have hdiv_le := div_le_div_of_nonneg_left hnum'_nn hB'_pos hB_ge
    have hsub_num : ∑ i ∈ S_star, v i * r i - ∑ i ∈ S_star, v' i * r i ≤
        rMax * (totalAttr v S_star - totalAttr v' S_star) := by
      rw [← Finset.sum_sub_distrib, totalAttr_def, totalAttr_def, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_; rw [← sub_mul]
      exact (mul_le_mul_of_nonneg_left (hrm i) (sub_nonneg.mpr (hle i hi))).trans_eq
        (mul_comm _ _)
    have h1 : (∑ i ∈ S_star, v i * r i) / totalAttr v S_star -
        (∑ i ∈ S_star, v' i * r i) / totalAttr v' S_star ≤
        rMax * ((totalAttr v S_star - totalAttr v' S_star) / totalAttr v' S_star) := by
      calc _ ≤ (∑ i ∈ S_star, v i * r i - ∑ i ∈ S_star, v' i * r i) / totalAttr v S_star := by
            rw [sub_div]; exact sub_le_sub_left hdiv_le _
        _ ≤ (rMax * (totalAttr v S_star - totalAttr v' S_star)) / totalAttr v S_star :=
            div_le_div_of_nonneg_right hsub_num hB_pos.le
        _ ≤ (rMax * (totalAttr v S_star - totalAttr v' S_star)) / totalAttr v' S_star :=
            div_le_div_of_nonneg_left (mul_nonneg hrMax (sub_nonneg.mpr hB_ge)) hB'_pos hB_ge
        _ = _ := by ring
    exact h1.trans ((le_mul_of_one_le_left
      (mul_nonneg hrMax (div_nonneg (sub_nonneg.mpr hB_ge) hB'_pos.le))
      one_le_cRho_zero).trans_eq (by ring))
  · obtain ⟨lam, hlam, heq⟩ := exists_mem_Icc_constDualObj_eq hr hrMax hrm hv hρ_pos S_star
    rcases hlam.1.eq_or_lt with h0 | hlam_pos
    · have hstar0 : constRobustRevenue r v hv ρ S_star = 0 := by
        rw [← heq, ← h0, constDualObj_zero]
      have hnn : 0 ≤ constRobustRevenue r v' hv' ρ S_star := by
        rw [constRobustRevenue_def]; exact robustRevenue_nonneg hr _ _
      have hrhs_nn : 0 ≤ cRho ρ * rMax *
          ((totalAttr v S_star - totalAttr v' S_star) / totalAttr v' S_star) :=
        mul_nonneg (mul_nonneg (cRho_pos hρ).le hrMax)
          (div_nonneg (sub_nonneg.mpr hB_ge) hB'_pos.le)
      linarith
    · have hdual_le := constDualObj_le_constRobustRevenue hr hv' hρ_pos.le hlam.1 S_star
      have hsub := constDualObj_sub_le_cRho hr hrMax hrm hv' hle hρ_pos.le hlam_pos
        (fun _ ↦ hlam.2)
      linarith

lemma pr2bvObj_sub_le {N : ℕ} {r v v' : Fin N → ℝ} {rMax ρ₀ : ℝ}
    {S_star : Finset (Fin N)} (hr : ∀ i, 0 ≤ r i) (hrMax : 0 ≤ rMax) (hrm : ∀ i, r i ≤ rMax)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 ≤ v' i) (hle : ∀ i ∈ S_star, v' i ≤ v i)
    (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v) ρ₀ < 1) :
    pr2bvObj r v (vTot v) ρ₀ S_star - pr2bvObj r v' (vTot v) ρ₀ S_star ≤
      3 * rMax * ((totalAttr v S_star - totalAttr v' S_star) /
        (totalAttr v' S_star - aDagger (vTot v) ρ₀)) := by
  let a := aDagger (vTot v) ρ₀
  let B := totalAttr v S_star
  let B' := totalAttr v' S_star
  have ha0 : 0 ≤ a := aDagger_nonneg (vTot_nonneg hv) hρ₀
  have hB'_ge1 : 1 ≤ B' := one_le_totalAttr hv' S_star
  have hB_ge : B' ≤ B := by
    dsimp only [B, B']; rw [totalAttr_def, totalAttr_def]; gcongr with i hi; exact hle i hi
  have hBa_pos : 0 < B' - a := by linarith
  have hBa_pos' : 0 < B - a := by linarith
  have hB'_pos : 0 < B' := totalAttr_pos hv' S_star
  have hB_pos : 0 < B := totalAttr_pos hv S_star
  rcases eq_or_lt_of_le hρ₀ with rfl | hρ₀_pos
  · have hconst : ∀ (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i),
        pr2bvObj r w (vTot v) 0 S_star = constRobustRevenue r w hw 0 S_star := fun w hw ↦ by
      rw [pr2bvObj_eq_constRobustRevenue hr hw (vTot_nonneg hv) le_rfl ha S_star]
      simp [aDagger_def]
    rw [hconst v hv, hconst v' hv']
    have hsub := constRobustRevenue_sub_le hr hrMax hrm hv hv' hle le_rfl
    have hc_le : cRho 0 ≤ 3 :=
      cRho_zero_le.trans (by linarith [two_div_log_three_add_one_lt_three])
    rw [show aDagger (vTot v) 0 = 0 by simp [aDagger_def], sub_zero]
    dsimp only [B, B'] at hB_ge hB'_pos
    exact hsub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le hrMax)
      (div_nonneg (sub_nonneg.mpr hB_ge) hB'_pos.le))
  · obtain ⟨lam, hlam, heq⟩ :=
      exists_mem_Icc_varyingDualObj_eq_pr2bvObj hr hrMax hrm hv (vTot_nonneg hv) hρ₀_pos ha S_star
    rcases hlam.1.eq_or_lt with h0 | hlam_pos
    · have hstar0 : pr2bvObj r v (vTot v) ρ₀ S_star = 0 := by
        rw [← heq, ← h0, varyingDualObj_zero]
      have hnn : 0 ≤ pr2bvObj r v' (vTot v) ρ₀ S_star := by
        simpa [varyingDualObj_zero] using
          varyingDualObj_le_pr2bvObj hr hv' (vTot_nonneg hv) hρ₀_pos.le ha S_star le_rfl
      have hrhs_nn : 0 ≤ 3 * rMax * ((B - B') / (B' - a)) :=
        mul_nonneg (mul_nonneg (by norm_num) hrMax) (div_nonneg (sub_nonneg.mpr hB_ge) hBa_pos.le)
      linarith
    · have hdual_le :=
        varyingDualObj_le_pr2bvObj hr hv' (vTot_nonneg hv) hρ₀_pos.le ha S_star hlam.1
      let A := 1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lam)
      let A' := 1 + ∑ i ∈ S_star, v' i * Real.exp (-r i / lam)
      have hA_pos : 0 < A := by
        dsimp only [A]
        linarith [Finset.sum_nonneg (s := S_star) fun i _ ↦
          mul_nonneg (hv i) (Real.exp_pos (-r i / lam)).le]
      have hA'_pos : 0 < A' := by
        dsimp only [A']
        linarith [Finset.sum_nonneg (s := S_star) fun i _ ↦
          mul_nonneg (hv' i) (Real.exp_pos (-r i / lam)).le]
      have hsplit : varyingDualObj r v (vTot v) ρ₀ S_star lam -
            varyingDualObj r v' (vTot v) ρ₀ S_star lam =
          (constDualObj r v 0 S_star lam - constDualObj r v' 0 S_star lam) +
            lam * (Real.log (B' / (B' - a)) - Real.log (B / (B - a))) := by
        rw [varyingDualObj_eq_neg_mul_log hv ha S_star lam,
          varyingDualObj_eq_neg_mul_log hv' ha S_star lam, constDualObj_def, constDualObj_def]
        have h1 : A / (B - a) = (A / B) * (B / (B - a)) := by
          field_simp [hB_pos.ne', hBa_pos'.ne']
        have h2 : A' / (B' - a) = (A' / B') * (B' / (B' - a)) := by
          field_simp [hB'_pos.ne', hBa_pos.ne']
        rw [h1, h2, Real.log_mul (div_pos hA_pos hB_pos).ne' (div_pos hB_pos hBa_pos').ne',
          Real.log_mul (div_pos hA'_pos hB'_pos).ne' (div_pos hB'_pos hBa_pos).ne']; ring
      have hterm1 : constDualObj r v 0 S_star lam - constDualObj r v' 0 S_star lam ≤
          (2 / Real.log 3) * rMax * ((B - B') / (B' - a)) := by
        have h1 := constDualObj_sub_le_cRho hr hrMax hrm hv' hle le_rfl hlam_pos
          (fun h ↦ absurd h (lt_irrefl 0))
        have hlog3 : 0 ≤ 2 / Real.log 3 :=
          div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le
        have hdiv : (B - B') / B' ≤ (B - B') / (B' - a) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hB_ge) hBa_pos (by linarith)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cRho_zero_le hrMax)
          (div_nonneg (sub_nonneg.mpr hB_ge) hB'_pos.le)
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hdiv (mul_nonneg hlog3 hrMax)))
      have ha_pos : 0 < a := aDagger_pos (vTot_nonneg hv) hρ₀_pos
      have hterm2 : lam * (Real.log (B' / (B' - a)) - Real.log (B / (B - a))) ≤
          rMax * ((B - B') / (B' - a)) := by
        have hlog_sub : Real.log (B' / (B' - a)) - Real.log (B / (B - a)) ≤
            a * (B - B') / (B * (B' - a)) := by
          have hid : (B' / (B' - a)) / (B / (B - a)) = 1 + a * (B - B') / (B * (B' - a)) := by
            field_simp [hBa_pos.ne', hBa_pos'.ne', hB_pos.ne']; ring
          have hpos_q : 0 < (B' / (B' - a)) / (B / (B - a)) :=
            div_pos (div_pos hB'_pos hBa_pos) (div_pos hB_pos hBa_pos')
          rw [← Real.log_div (div_pos hB'_pos hBa_pos).ne' (div_pos hB_pos hBa_pos').ne', hid]
          exact (Real.log_le_sub_one_of_pos (hid ▸ hpos_q)).trans_eq (by ring)
        have hlog_low : a / B ≤ Real.log (B / (B - a)) := by
          have hle1 := Real.log_le_sub_one_of_pos (div_pos hBa_pos' hB_pos)
          have hinv : Real.log (B / (B - a)) = -Real.log ((B - a) / B) := by
            rw [Real.log_div hB_pos.ne' hBa_pos'.ne', Real.log_div hBa_pos'.ne' hB_pos.ne']; ring
          have hsub1 : (B - a) / B - 1 = -(a / B) := by field_simp [hB_pos.ne']; ring
          linarith
        have hlam_bd : lam ≤ rMax * B / a := by
          have hle_b := hlam.2; rw [varyingDualBound_def] at hle_b
          exact (hle_b.trans (div_le_div_of_nonneg_left hrMax
            (div_pos ha_pos hB_pos) hlog_low)).trans_eq (by field_simp [ha_pos.ne', hB_pos.ne'])
        have hlog_nn : 0 ≤ Real.log (B' / (B' - a)) - Real.log (B / (B - a)) := by
          rw [sub_nonneg]
          exact Real.log_le_log (div_pos hB_pos hBa_pos')
            ((div_le_div_iff₀ hBa_pos' hBa_pos).mpr (by nlinarith))
        exact (mul_le_mul hlam_bd hlog_sub hlog_nn (by positivity)).trans_eq
          (by field_simp [ha_pos.ne', hB_pos.ne', hBa_pos.ne'])
      have hcomb : varyingDualObj r v (vTot v) ρ₀ S_star lam -
            varyingDualObj r v' (vTot v) ρ₀ S_star lam ≤ 3 * rMax * ((B - B') / (B' - a)) := by
        calc _ = (constDualObj r v 0 S_star lam - constDualObj r v' 0 S_star lam) +
              lam * (Real.log (B' / (B' - a)) - Real.log (B / (B - a))) := hsplit
          _ ≤ (2 / Real.log 3 + 1) * (rMax * ((B - B') / (B' - a))) := by
              linarith [add_le_add hterm1 hterm2]
          _ ≤ 3 * (rMax * ((B - B') / (B' - a))) :=
              mul_le_mul_of_nonneg_right two_div_log_three_add_one_lt_three.le
                (mul_nonneg hrMax (div_nonneg (sub_nonneg.mpr hB_ge) hBa_pos.le))
          _ = _ := by ring
      linarith

private lemma log_three_mul_div_le {N : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hδ : 0 < δ)
    (hδ_half : δ < 1 / 2) :
    Real.log (3 * (N : ℝ) / δ) ≤ 2.6 * Real.log ((N : ℝ) / δ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hlog2_lt : Real.log 2 < Real.log ((N : ℝ) / δ) :=
    Real.log_lt_log two_pos ((lt_div_iff₀ hδ).mpr (by linarith))
  have hlog3_le : 5 * Real.log 3 < 8 * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
  have hsplit : Real.log (3 * (N : ℝ) / δ) = Real.log 3 + Real.log ((N : ℝ) / δ) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos (Nat.cast_pos.mpr hN) hδ).ne']
  linarith

lemma sqrt_two_six_div_le (a b : ℝ) :
    Real.sqrt (2.6 * a / b) ≤ 2 * Real.sqrt (a / b) := by
  rw [show 2.6 * a / b = 2.6 * (a / b) by ring, Real.sqrt_mul (by norm_num)]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)

private lemma sum_inv_obsCount_le {N n K : ℕ} (S_seq : Fin n → Finset (Fin N))
    {S_star : Finset (Fin N)} (hcard : S_star.card ≤ K)
    (hpos : ∀ i ∈ S_star, 0 < obsCount S_seq i) :
    ∑ i ∈ S_star, ((obsCount S_seq i : ℝ))⁻¹ ≤ (K : ℝ) / minObsCount S_seq S_star := by
  rcases S_star.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]
    exact div_nonneg (Nat.cast_nonneg _) (minObsCount_nonneg _ _)
  · have hn_pos : 0 < minObsCount S_seq S_star := minObsCount_pos S_seq hne hpos
    calc ∑ i ∈ S_star, ((obsCount S_seq i : ℝ))⁻¹
        ≤ ∑ _i ∈ S_star, (minObsCount S_seq S_star)⁻¹ :=
          Finset.sum_le_sum fun i hi ↦ inv_anti₀ hn_pos (minObsCount_le S_seq hi)
      _ ≤ (K : ℝ) * (minObsCount S_seq S_star)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (inv_nonneg.mpr hn_pos.le)
      _ = _ := by rw [div_eq_mul_inv]

private lemma sum_sqrt_v_div_obsCount_le {N n K : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) {S_star : Finset (Fin N)} (hcard : S_star.card ≤ K)
    (hpos : ∀ i ∈ S_star, 0 < obsCount S_seq i) :
    ∑ i ∈ S_star, Real.sqrt (v i / (obsCount S_seq i : ℝ)) ≤
      Real.sqrt (attrSum v S_star) * Real.sqrt ((K : ℝ) / minObsCount S_seq S_star) := by
  rcases S_star.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hn_pos : 0 < minObsCount S_seq S_star := minObsCount_pos S_seq hne hpos
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_star (fun i ↦ Real.sqrt (v i))
      (fun i ↦ Real.sqrt ((obsCount S_seq i : ℝ)⁻¹))
    have hsum1 : ∑ i ∈ S_star, Real.sqrt (v i) ^ 2 = attrSum v S_star := by
      rw [attrSum_def]; exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hv i)
    have hsum2 : ∑ i ∈ S_star, Real.sqrt ((obsCount S_seq i : ℝ)⁻¹) ^ 2 ≤
        (K : ℝ) / minObsCount S_seq S_star := by
      rw [Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact sum_inv_obsCount_le S_seq hcard hpos
    have hid : ∑ i ∈ S_star, Real.sqrt (v i / (obsCount S_seq i : ℝ)) =
        ∑ i ∈ S_star, Real.sqrt (v i) * Real.sqrt ((obsCount S_seq i : ℝ)⁻¹) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv, Real.sqrt_mul (hv i)]
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [hid, mul_pow, Real.sq_sqrt (attrSum_nonneg hv S_star),
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg K) hn_pos.le)]
    exact hcs.trans
      (by rw [hsum1]; exact mul_le_mul_of_nonneg_left hsum2 (attrSum_nonneg hv S_star))

lemma uniform_dual_lt {N : ℕ} {r v : Fin N → ℝ} {rMax a lam : ℝ}
    {S₁ S₂ : Finset (Fin N)} (hrMax : 0 < rMax) (huni : ∀ i, r i = rMax) (hv : ∀ i, 0 ≤ v i)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hlam : 0 < lam) (hattr : attrSum v S₁ < attrSum v S₂) :
    -lam * Real.log ((1 + ∑ i ∈ S₁, v i * Real.exp (-r i / lam)) / (totalAttr v S₁ - a)) <
      -lam * Real.log ((1 + ∑ i ∈ S₂, v i * Real.exp (-r i / lam)) / (totalAttr v S₂ - a)) := by
  have hden_pos : ∀ S : Finset (Fin N), 0 < totalAttr v S - a := fun S ↦ by
    linarith [one_le_totalAttr hv S]
  have hid : ∀ S : Finset (Fin N),
      (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - a) =
        Real.exp (-rMax / lam) + (1 - Real.exp (-rMax / lam) * (1 - a)) /
          (totalAttr v S - a) := fun S ↦ by
    have hsum : ∑ i ∈ S, v i * Real.exp (-r i / lam) = Real.exp (-rMax / lam) * attrSum v S := by
      rw [attrSum_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [huni i]; ring
    rw [hsum, totalAttr_def, ← attrSum_def]
    have h1 := (hden_pos S).ne'; rw [totalAttr_def, ← attrSum_def] at h1
    field_simp [h1]; ring
  have hpos : ∀ S : Finset (Fin N),
      0 < (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) / (totalAttr v S - a) := fun S ↦
    div_pos (by linarith [Finset.sum_nonneg fun i (_ : i ∈ S) ↦
      mul_nonneg (hv i) (Real.exp_pos (-r i / lam)).le]) (hden_pos S)
  have hexp_lt : Real.exp (-rMax / lam) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hrMax) hlam)
  have hnum_pos : 0 < 1 - Real.exp (-rMax / lam) * (1 - a) := by
    nlinarith [mul_lt_mul_of_pos_right hexp_lt (sub_pos.mpr ha1)]
  have hden_lt : totalAttr v S₁ - a < totalAttr v S₂ - a := by
    rw [totalAttr_def, totalAttr_def, ← attrSum_def, ← attrSum_def]; linarith
  have hfrac_lt : (1 + ∑ i ∈ S₂, v i * Real.exp (-r i / lam)) / (totalAttr v S₂ - a) <
      (1 + ∑ i ∈ S₁, v i * Real.exp (-r i / lam)) / (totalAttr v S₁ - a) := by
    rw [hid S₂, hid S₁]; linarith [div_lt_div_of_pos_left hnum_pos (hden_pos S₁) hden_lt]
  nlinarith [Real.log_lt_log (hpos S₂) hfrac_lt]

lemma obsCount_pos_of_cov {N n K : ℕ} {v : Fin N → ℝ} {vMax δ : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)}
    (hvMax : ∀ i, v i ≤ vMax) (hδ : 0 < δ) (hδ_half : δ < 1 / 2)
    (hcov : HasItemwiseCoverage v vMax K δ S_seq S_star) :
    ∀ i ∈ S_star, 0 < obsCount S_seq i := fun i hi ↦ by
  obtain ⟨hvi_pos, hni⟩ := (hasItemwiseCoverage_iff v vMax K δ S_seq S_star).mp hcov i hi
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Fin.pos i)
  have hη : 0 < Real.log (3 * (N : ℝ) / δ) := Real.log_pos ((one_lt_div hδ).mpr (by linarith))
  have hvMax0 : 0 ≤ vMax := le_trans hvi_pos.le (hvMax i)
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hni)

private lemma effectiveWeight_nonneg {N n : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) (i : Fin N) : 0 ≤ effectiveWeight v S_seq i := by
  rw [effectiveWeight_def]
  exact Finset.sum_nonneg fun k _ ↦ by
    split_ifs <;> [exact inv_nonneg.mpr (totalAttr_pos hv (S_seq k)).le; exact le_rfl]

lemma eta_nonneg (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ < 1 / 2) :
    0 ≤ Real.log (3 * (N : ℝ) / δ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    exact (Real.log_pos ((one_lt_div hδ).mpr (by linarith))).le

lemma sharp_sum_nonneg {N n : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) (S_star : Finset (Fin N)) {η a b : ℝ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * ∑ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) +
      b * ∑ i ∈ S_star, (1 + v i) * η / effectiveWeight v S_seq i :=
  add_nonneg (mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
    (mul_nonneg hb (Finset.sum_nonneg fun i _ ↦
      div_nonneg (mul_nonneg (by linarith [hv i]) hη) (effectiveWeight_nonneg hv S_seq i)))

lemma widen_effective_sum {N n : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S_seq : Fin n → Finset (Fin N)) (S_star : Finset (Fin N)) {η a₁ b₁ a₂ b₂ : ℝ} (hη : 0 ≤ η)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    ∑ i ∈ S_star, (a₁ * Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) +
      b₁ * (1 + v i) * η / effectiveWeight v S_seq i) ≤
    ∑ i ∈ S_star, (a₂ * Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) +
      b₂ * (1 + v i) * η / effectiveWeight v S_seq i) :=
  Finset.sum_le_sum fun i _ ↦ by
    have hW := effectiveWeight_nonneg hv S_seq i
    have h1v : 0 ≤ 1 + v i := by linarith [hv i]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb h1v) hη) hW)

lemma split_effective_sum {N n : ℕ} (v : Fin N → ℝ) (S_seq : Fin n → Finset (Fin N))
    (S_star : Finset (Fin N)) (η a b : ℝ) :
    ∑ i ∈ S_star, (a * Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) +
      b * (1 + v i) * η / effectiveWeight v S_seq i) =
    a * ∑ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) +
      b * ∑ i ∈ S_star, (1 + v i) * η / effectiveWeight v S_seq i := by
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_effective_bounds_of_inv_le {N n K : ℕ} {v : Fin N → ℝ} {vMax η M : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)} (hv : ∀ i, 0 ≤ v i)
    (hvMax : ∀ i, v i ≤ vMax) (hKstar : S_star.card ≤ K)
    (hpos : ∀ i ∈ S_star, 0 < obsCount S_seq i) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (h1vMax : 0 ≤ 1 + vMax)
    (hinv_le : ∀ i ∈ S_star, (effectiveWeight v S_seq i)⁻¹ ≤ M / (obsCount S_seq i : ℝ)) :
    (∑ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) ≤
      Real.sqrt (1 + vMax) * Real.sqrt M * Real.sqrt (attrSum v S_star) *
        Real.sqrt ((K : ℝ) * η / minObsCount S_seq S_star)) ∧
    (∑ i ∈ S_star, (1 + v i) * η / effectiveWeight v S_seq i ≤
      (1 + vMax) * M * (K : ℝ) * η / minObsCount S_seq S_star) := by
  have hW_nn : ∀ i, 0 ≤ (effectiveWeight v S_seq i)⁻¹ := fun i ↦
    inv_nonneg.mpr (effectiveWeight_nonneg hv S_seq i)
  have h1v_le : ∀ i, 1 + v i ≤ 1 + vMax := fun i ↦ by linarith [hvMax i]
  have hcs := sum_sqrt_v_div_obsCount_le hv S_seq hKstar hpos
  have hinv_sum := sum_inv_obsCount_le S_seq hKstar hpos
  refine ⟨?_, ?_⟩
  · have hitem : ∀ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) ≤
        Real.sqrt ((1 + vMax) * M * η) * Real.sqrt (v i / (obsCount S_seq i : ℝ)) := fun i hi ↦ by
      have hmul : v i * (1 + v i) * η / effectiveWeight v S_seq i ≤
          ((1 + vMax) * M * η) * (v i / (obsCount S_seq i : ℝ)) := by
        rw [div_eq_mul_inv]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h1v_le i) (hv i)) hη) (hinv_le i hi) (hW_nn i)
          (mul_nonneg (mul_nonneg (hv i) (by linarith [hvMax i])) hη)).trans_eq (by ring)
      exact (Real.sqrt_le_sqrt hmul).trans_eq
        (Real.sqrt_mul (mul_nonneg (mul_nonneg h1vMax hM) hη) _)
    have hsum_le := (Finset.sum_le_sum hitem).trans
      ((Finset.mul_sum S_star _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)))
    refine hsum_le.trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg h1vMax hM), Real.sqrt_mul h1vMax]
    have hcomb : Real.sqrt η * Real.sqrt ((K : ℝ) / minObsCount S_seq S_star) =
        Real.sqrt ((K : ℝ) * η / minObsCount S_seq S_star) := by
      rw [show (K : ℝ) * η / minObsCount S_seq S_star =
        η * ((K : ℝ) / minObsCount S_seq S_star) by ring, Real.sqrt_mul hη]
    calc _ = Real.sqrt (1 + vMax) * Real.sqrt M * Real.sqrt (attrSum v S_star) *
          (Real.sqrt η * Real.sqrt ((K : ℝ) / minObsCount S_seq S_star)) := by ring
      _ = _ := by rw [hcomb]
  · have hitem : ∀ i ∈ S_star, (1 + v i) * η / effectiveWeight v S_seq i ≤
        (1 + vMax) * M * η * ((obsCount S_seq i : ℝ))⁻¹ := fun i hi ↦ by
      rw [div_eq_mul_inv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (h1v_le i) hη) (hinv_le i hi) (hW_nn i)
        (mul_nonneg (by linarith [hvMax i]) hη)).trans_eq (by ring)
    have hsum := (Finset.sum_le_sum hitem).trans_eq (Finset.mul_sum S_star _ _).symm
    exact (hsum.trans (mul_le_mul_of_nonneg_left hinv_sum (by positivity))).trans_eq (by ring)

lemma log_eta_props {N : ℕ} {S_star : Finset (Fin N)} (hne : S_star.Nonempty) {δ : ℝ}
    (hδ : 0 < δ) (hδ_half : δ < 1 / 2) :
    0 < Real.log ((N : ℝ) / δ) ∧ 0 < Real.log (3 * (N : ℝ) / δ) ∧
      Real.log (3 * (N : ℝ) / δ) ≤ 2.6 * Real.log ((N : ℝ) / δ) := by
  have ⟨i₀, _⟩ := hne
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Fin.pos i₀)
  exact ⟨Real.log_pos ((lt_div_iff₀ hδ).mpr (by linarith)),
    Real.log_pos ((one_lt_div hδ).mpr (by linarith)),
    log_three_mul_div_le (Fin.pos i₀) hδ hδ_half⟩

private lemma k_pos_of_nonempty_le {N K : ℕ} {S_star : Finset (Fin N)} (hne : S_star.Nonempty)
    (hcard : S_star.card ≤ K) : (1 : ℝ) ≤ (K : ℝ) := by
  have ⟨i₀, hi₀⟩ := hne
  exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr fun h0 ↦
    Finset.notMem_empty i₀ ((Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h0 ▸ hcard))) ▸ hi₀))

lemma nonuniform_effective_bounds {N n K : ℕ} {v : Fin N → ℝ} {vMax δ : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)} (hv : ∀ i, 0 ≤ v i)
    (hvMax : ∀ i, v i ≤ vMax) (hcard : ∀ k, (S_seq k).card ≤ K) (hne : S_star.Nonempty)
    (hKstar : S_star.card ≤ K) (hpos : ∀ i ∈ S_star, 0 < obsCount S_seq i)
    (hδ : 0 < δ) (hδ_half : δ < 1 / 2) :
    let η := Real.log (3 * (N : ℝ) / δ)
    let η₀ := Real.log ((N : ℝ) / δ)
    let nMin := minObsCount S_seq S_star
    (∑ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) ≤
      Real.sqrt (attrSum v S_star) * (1 + vMax) * (K : ℝ) * Real.sqrt (2.6 * η₀ / nMin)) ∧
    (∑ i ∈ S_star, (1 + v i) * η / effectiveWeight v S_seq i ≤
      (1 + vMax) ^ 2 * (K : ℝ) ^ 2 * η / nMin) := by
  have ⟨_, hη_pos, hη_le⟩ := log_eta_props hne hδ hδ_half
  have h1vMax : 1 ≤ 1 + vMax := by have ⟨i₀, _⟩ := hne; linarith [hv i₀, hvMax i₀]
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := k_pos_of_nonempty_le hne hKstar
  have hvMax0 : 0 ≤ vMax := by linarith
  have hnMin_pos : 0 < minObsCount S_seq S_star := minObsCount_pos S_seq hne hpos
  have h1K : 0 < 1 + (K : ℝ) * vMax := by positivity
  have hinv : ∀ i ∈ S_star, (effectiveWeight v S_seq i)⁻¹ ≤
      (1 + (K : ℝ) * vMax) / (obsCount S_seq i : ℝ) := fun i hi ↦
    (inv_anti₀ (div_pos (Nat.cast_pos.mpr (hpos i hi)) h1K)
      (effectiveWeight_ge_obsCount_div hv hvMax S_seq hcard i)).trans_eq (inv_div _ _)
  have ⟨h1, h2⟩ := sum_effective_bounds_of_inv_le hv hvMax hKstar hpos hη_pos.le h1K.le
    (zero_le_one.trans h1vMax) hinv
  have hKV : 1 + (K : ℝ) * vMax ≤ (K : ℝ) * (1 + vMax) := by nlinarith
  have hsqrtM : Real.sqrt (1 + vMax) * Real.sqrt (1 + (K : ℝ) * vMax) ≤
      (1 + vMax) * Real.sqrt (K : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hKV) (Real.sqrt_nonneg _)).trans_eq (by
      rw [Real.sqrt_mul (Nat.cast_nonneg K), mul_left_comm,
        Real.mul_self_sqrt (zero_le_one.trans h1vMax), mul_comm])
  have hsqrtK : Real.sqrt (K : ℝ) * Real.sqrt ((K : ℝ) * Real.log (3 * (N : ℝ) / δ) /
      minObsCount S_seq S_star) ≤ (K : ℝ) * Real.sqrt (2.6 * Real.log ((N : ℝ) / δ) /
      minObsCount S_seq S_star) := by
    rw [mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg K), ← mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg K)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hη_le hnMin_pos.le)) (Nat.cast_nonneg K)
  refine ⟨?_, h2.trans ((by gcongr : _ ≤ (1 + vMax) * ((K : ℝ) * (1 + vMax)) * (K : ℝ) *
      Real.log (3 * (N : ℝ) / δ) / minObsCount S_seq S_star).trans_eq (by ring))⟩
  calc _ ≤ ((1 + vMax) * Real.sqrt (K : ℝ)) * Real.sqrt (attrSum v S_star) *
            Real.sqrt ((K : ℝ) * Real.log (3 * (N : ℝ) / δ) / minObsCount S_seq S_star) :=
          h1.trans (by gcongr)
      _ = Real.sqrt (attrSum v S_star) * (1 + vMax) * (Real.sqrt (K : ℝ) *
            Real.sqrt ((K : ℝ) * Real.log (3 * (N : ℝ) / δ) / minObsCount S_seq S_star)) := by
          ring
      _ ≤ _ := (by gcongr : _ ≤ Real.sqrt (attrSum v S_star) * (1 + vMax) *
            ((K : ℝ) * Real.sqrt (2.6 * Real.log ((N : ℝ) / δ) / minObsCount S_seq S_star)))
      _ = _ := by ring

lemma uniform_effective_bounds {N n K : ℕ} {v : Fin N → ℝ} {vMax η : ℝ}
    {S_seq : Fin n → Finset (Fin N)} {S_star : Finset (Fin N)} (hv : ∀ i, 0 ≤ v i)
    (hvMax : ∀ i, v i ≤ vMax) (hne : S_star.Nonempty) (hKstar : S_star.card ≤ K)
    (hpos : ∀ i ∈ S_star, 0 < obsCount S_seq i)
    (htot : ∀ k, totalAttr v (S_seq k) ≤ totalAttr v S_star) (hη : 0 ≤ η) :
    let nMin := minObsCount S_seq S_star
    (∑ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) ≤
      Real.sqrt (totalAttr v S_star) * Real.sqrt (attrSum v S_star) *
        (1 + vMax) * Real.sqrt (K : ℝ) * Real.sqrt (η / nMin)) ∧
    (∑ i ∈ S_star, (1 + v i) * η / effectiveWeight v S_seq i ≤
      totalAttr v S_star * (1 + vMax) * (K : ℝ) * η / nMin) := by
  have h1vMax : 1 ≤ 1 + vMax := by have ⟨i₀, _⟩ := hne; linarith [hv i₀, hvMax i₀]
  have htot_pos : 0 < totalAttr v S_star := totalAttr_pos hv S_star
  have hinv : ∀ i ∈ S_star, (effectiveWeight v S_seq i)⁻¹ ≤
      totalAttr v S_star / (obsCount S_seq i : ℝ) := fun i hi ↦ by
    have hW_ge : (obsCount S_seq i : ℝ) / totalAttr v S_star ≤ effectiveWeight v S_seq i := by
      rw [effectiveWeight_def, obsCount_def, div_eq_mul_inv, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k _ ↦ inv_anti₀ (totalAttr_pos hv (S_seq k)) (htot k)
    exact (inv_anti₀ (div_pos (Nat.cast_pos.mpr (hpos i hi)) htot_pos) hW_ge).trans_eq
      (inv_div _ _)
  have ⟨h1, h2⟩ := sum_effective_bounds_of_inv_le hv hvMax hKstar hpos hη htot_pos.le
    (zero_le_one.trans h1vMax) hinv
  have h1v_sq : Real.sqrt (1 + vMax) ≤ 1 + vMax :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h1vMax, by nlinarith⟩
  have h1' : ∑ i ∈ S_star, Real.sqrt (v i * (1 + v i) * η / effectiveWeight v S_seq i) ≤
      (1 + vMax) * Real.sqrt (totalAttr v S_star) * Real.sqrt (attrSum v S_star) *
        Real.sqrt ((K : ℝ) * η / minObsCount S_seq S_star) := by
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1v_sq (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  refine ⟨h1'.trans_eq ?_, h2.trans_eq (by ring)⟩
  rw [mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg K)]; ring

end Helpers

end Papers.arxiv_2602_10696
