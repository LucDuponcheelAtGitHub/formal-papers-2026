module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbod Abtahi, Hamed Rahimian, Amin
   Khademi, "A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning",
   arXiv:2609.37489v1, https://arxiv.org/abs/2609.37489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37489.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Expected Recourse Reformulation, Piecewise Structure, and Blockwise Convexity

Formalization of the single-customer second-stage recourse LP reformulation, piecewise-linear
structure, Gaussian expectation formulas, blockwise convexity in `(x, n)`, and standard-normal
sample-average integral identities from Abtahi, Rahimian, and Khademi, *A Two-Stage Stochastic
Facility Location Problem with Endogenous Demand Learning* (`arXiv:2609.37489v1`).

## Main declarations

- `Papers.arxiv_2609_37489.antitone_cExt`
- `Papers.arxiv_2609_37489.recourseWeakDuality`
- `Papers.arxiv_2609_37489.recourseExtremeDual_feasible_and_eq`
- `Papers.arxiv_2609_37489.recourseCost_eq_recourseMaxAffine`
- `Papers.arxiv_2609_37489.recourseCost_eq_recourseMaxAffine_of_perm`
- `Papers.arxiv_2609_37489.recourseLP_infeasible_neg_demand_counterexample`
- `Papers.arxiv_2609_37489.recourseIntercept_succ_sub_castSucc`
- `Papers.arxiv_2609_37489.antitone_recourseThreshold`
- `Papers.arxiv_2609_37489.recourseMaxAffine_eq_sum_max`
- `Papers.arxiv_2609_37489.recourseMaxAffine_eq_piece`
- `Papers.arxiv_2609_37489.recourseMaxAffine_zero`
- `Papers.arxiv_2609_37489.recourseMaxAffine_eq_of_ge_threshold_zero`
- `Papers.arxiv_2609_37489.recourseMaxAffine_eq_of_mem_Ico`
- `Papers.arxiv_2609_37489.recourseMaxAffine_eq_of_lt_threshold_last`
- `Papers.arxiv_2609_37489.convexOn_recourseMaxAffine`
- `Papers.arxiv_2609_37489.monotone_recourseMaxAffine`
- `Papers.arxiv_2609_37489.intervalIntegral_mul_gaussianPDFReal`
- `Papers.arxiv_2609_37489.gaussianPDFReal_eq_integral_indicator_mul`
- `Papers.arxiv_2609_37489.normalLoss_eq_integral_max`
- `Papers.arxiv_2609_37489.integral_recourseMaxAffine_gaussianReal`
- `Papers.arxiv_2609_37489.facilityLocationLearningObj_eq_abstractObj`
- `Papers.arxiv_2609_37489.facilityLocationLearningObj_perm_eq_abstractObj`
- `Papers.arxiv_2609_37489.isAffine_recourseThreshold_sub`
- `Papers.arxiv_2609_37489.isAffine_recourseThreshold_sub_perm`
- `Papers.arxiv_2609_37489.convexOn_abstractObj_x`
- `Papers.arxiv_2609_37489.strictConvexOn_abstractObj_n`

## Source correspondence

- `lem: affine_cost_j`: `antitone_cExt`, `recourseWeakDuality`,
  `recourseExtremeDual_feasible_and_eq`, `recourseCost_eq_recourseMaxAffine`,
  `recourseCost_eq_recourseMaxAffine_of_perm`, `recourseLP_infeasible_neg_demand_counterexample`.
- `prop: piecewise_cost_j`: `recourseIntercept_succ_sub_castSucc`, `antitone_recourseThreshold`,
  `recourseMaxAffine_eq_sum_max`, `recourseMaxAffine_eq_piece`, `recourseMaxAffine_zero`,
  `recourseMaxAffine_eq_of_ge_threshold_zero`, `recourseMaxAffine_eq_of_mem_Ico`,
  `recourseMaxAffine_eq_of_lt_threshold_last`, `convexOn_recourseMaxAffine`,
  `monotone_recourseMaxAffine`.
- `lem:2`: `intervalIntegral_mul_gaussianPDFReal`.
- `prop: recourse_j`, `eq: abstract_model`, `eq: abstract_model_f`:
  `integral_recourseMaxAffine_gaussianReal`, `facilityLocationLearningObj_eq_abstractObj`,
  `facilityLocationLearningObj_perm_eq_abstractObj`, `isAffine_recourseThreshold_sub`,
  `isAffine_recourseThreshold_sub_perm`.
- `prop:convexity_x`: `convexOn_abstractObj_x`.
- `prop:convexity_n`: `strictConvexOn_abstractObj_n`.
- `lem:SAA`, `lem:SAA_phi`: `normalLoss_eq_integral_max`,
  `gaussianPDFReal_eq_integral_indicator_mul`.

## Formalization Notes

- `lem: affine_cost_j` states `R(x, ξ) = max_{k=0}^{|I|} {a_k(x) + c_k ξ}` for arbitrary fixed
  `x` and `ξ`, omitting nonnegativity `ξ ≥ 0` (and `D_i x_i ≥ 0`). When `ξ < 0`, the primal
  recourse LP is infeasible (`recourseCostTop = ⊤`) while `recourseMaxAffine` remains finite
  (`recourseLP_infeasible_neg_demand_counterexample`).
- `prop: recourse_j` evaluates `E[R(x, ξ)]` under `ξ ~ N(μ, Σ_n)` (supported on all of `ℝ`) by
  integrating the max-affine extension `recourseMaxAffine` rather than the primal LP (which is
  infeasible for `ξ < 0`), and describes `g_{ij}(x)` as linear rather than affine (due to `- μ_j`).
- `prop:convexity_n` proves strict convexity in `n` on `ℝ_+^{|J|}` using `h''(n) > 0` and
  `B(n) > 0`; under Assumption 1 (`IsLearningStdDev`, which gives strict convexity and `C^1`
  regularity without `C^2` or `g_{ij}(x) ≠ 0`), strict convexity on `[0, ∞)^{|J|}` still holds
  via the convexity and strict monotonicity of the perspective `t ↦ t Ψ(g / t)`.
- `facilityLocationLearningObj` in `Defs` evaluates `recourseMaxAffine` in the given coordinate
  ordering; `facilityLocationLearningObj_eq_abstractObj` records the identity when each
  `c (·) j` is antitone, while `facilityLocationLearningObj_perm_eq_abstractObj` handles
  arbitrary per-customer sorting permutations `π j`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2609_37489

/-! ### Lemma 4: Single-Customer Recourse LP Duality and Max-Affine Reformulation -/

/-- Prepending `c0` to an antitone vector `c` with `∀ i, c i ≤ c0` yields an antitone vector
`cExt c0 c` on `Fin (m + 1)`. -/
theorem antitone_cExt {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ} (hc_le : ∀ i, c i ≤ c0)
    (hc_anti : Antitone c) : Antitone (cExt c0 c) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact le_rfl
    | succ jb => simpa [cExt_zero, cExt_succ] using hc_le jb
  | succ ja =>
    cases b using Fin.cases with
    | zero => exact absurd hab (Fin.not_le.mpr (Fin.succ_pos ja))
    | succ jb =>
      simp only [cExt_succ]
      exact hc_anti (Fin.succ_le_succ_iff.mp hab)

private lemma recourseThreshold_castSucc_sub_succ {m : ℕ} (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    recourseThreshold m D x k.castSucc - recourseThreshold m D x k.succ = D k * x k := by
  rw [recourseThreshold_def, recourseThreshold_def, ← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans
    ?_
  · simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : k.1 + 1 ≤ i.1
    · have h2 : k.1 ≤ i.1 := by omega
      simp only [h1, h2, ↓reduceIte, sub_self]
    · have h2 : ¬ k.1 ≤ i.1 := by
        intro hle
        exact hik (Fin.ext (by omega))
      simp only [h1, h2, ↓reduceIte, sub_self]
  · simp [Fin.val_castSucc, Fin.val_succ]

/-- Weak duality between any primal feasible point `(y, s) ∈ recourseFeasible m D x ξ` and any
dual feasible point `(α, β) ∈ recourseDualFeasible m c c0`. -/
theorem recourseWeakDuality {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ} {D : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {ξ : ℝ} {ys αβ : (Fin m → ℝ) × ℝ}
    (hys : ys ∈ recourseFeasible m D x ξ) (hαβ : αβ ∈ recourseDualFeasible m c c0) :
    αβ.2 * ξ + ∑ i : Fin m, αβ.1 i * (D i * x i) ≤
      ∑ i : Fin m, c i * ys.1 i + c0 * ys.2 := by
  rw [mem_recourseFeasible_iff] at hys
  rw [mem_recourseDualFeasible_iff] at hαβ
  rcases hys with ⟨hy, hs, hsum⟩
  rcases hαβ with ⟨hβ, hα⟩
  have h1 : ∑ i : Fin m, αβ.1 i * (D i * x i) ≤ ∑ i : Fin m, αβ.1 i * ys.1 i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonpos_left (hy i).2 (hα i).1
  have h2 : αβ.2 * ξ + ∑ i : Fin m, αβ.1 i * ys.1 i =
      ∑ i : Fin m, (αβ.2 + αβ.1 i) * ys.1 i + αβ.2 * ys.2 := by
    rw [← hsum, mul_add, Finset.mul_sum, add_assoc, add_comm (αβ.2 * ys.2), ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h3 : ∑ i : Fin m, (αβ.2 + αβ.1 i) * ys.1 i + αβ.2 * ys.2 ≤
      ∑ i : Fin m, c i * ys.1 i + c0 * ys.2 := by
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (mul_le_mul_of_nonneg_right hβ hs)
    exact mul_le_mul_of_nonneg_right (hα i).2 (hy i).1
  linarith

/-- Dual feasibility and objective identity for each extreme-point candidate
`(fun i ↦ min 0 (c i - cExt c0 c k), cExt c0 c k)` indexed by `k : Fin (m + 1)`. -/
theorem recourseExtremeDual_feasible_and_eq {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ}
    {D : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin m)} (hc_le : ∀ i, c i ≤ c0)
    (hc_anti : Antitone c) (k : Fin (m + 1)) (ξ : ℝ) :
    (fun i ↦ min 0 (c i - cExt c0 c k), cExt c0 c k) ∈ recourseDualFeasible m c c0 ∧
      cExt c0 c k * ξ +
          ∑ i : Fin m, min 0 (c i - cExt c0 c k) * (D i * x i) =
        recourseIntercept m c c0 D x k + cExt c0 c k * ξ := by
  refine ⟨?_, ?_⟩
  · rw [mem_recourseDualFeasible_iff]
    refine ⟨?_, fun i ↦ ⟨min_le_left _ _, ?_⟩⟩
    · refine Fin.cases le_rfl (fun j ↦ ?_) k
      simpa [cExt_succ] using hc_le j
    · linarith [min_le_right 0 (c i - cExt c0 c k)]
  · rw [recourseIntercept_def, add_comm _ (cExt c0 c k * ξ)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases k using Fin.cases with
    | zero =>
      simp only [cExt_zero, Fin.val_zero, Nat.zero_le, ↓reduceIte]
      rw [min_eq_right (sub_nonpos.mpr (hc_le i))]
      ring
    | succ j =>
      simp only [cExt_succ, Fin.val_succ]
      by_cases hij : j.1 + 1 ≤ i.1
      · have hci : c i ≤ c j := hc_anti (show j ≤ i from Nat.le_of_lt hij)
        simp only [min_eq_right (sub_nonpos.mpr hci), hij, ↓reduceIte]
        ring
      · have hji : c j ≤ c i := hc_anti (show i ≤ j from Nat.le_of_not_lt hij)
        simp only [min_eq_left (sub_nonneg.mpr hji), zero_mul, hij, ↓reduceIte]

private lemma recourseMaxAffine_le_feasible {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ} {D : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {ξ : ℝ} (hc_le : ∀ i, c i ≤ c0) (hc_anti : Antitone c)
    {ys : (Fin m → ℝ) × ℝ} (hys : ys ∈ recourseFeasible m D x ξ) :
    recourseMaxAffine m c c0 D x ξ ≤ ∑ i : Fin m, c i * ys.1 i + c0 * ys.2 := by
  rw [recourseMaxAffine_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  obtain ⟨hdual, heq⟩ := recourseExtremeDual_feasible_and_eq (D := D) (x := x) hc_le hc_anti k ξ
  rw [← heq]
  exact recourseWeakDuality hys hdual

private lemma recourseCost_eq_recourseMaxAffine_aux {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ}
    {D : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin m)} {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hDx : ∀ i, 0 ≤ D i * x i) (hc_le : ∀ i, c i ≤ c0) (hc_anti : Antitone c) :
    recourseCost m c c0 D x ξ = recourseMaxAffine m c c0 D x ξ := by
  classical
  have hwitness : ∃ ys ∈ recourseFeasible m D x ξ,
      ∑ i : Fin m, c i * ys.1 i + c0 * ys.2 = recourseMaxAffine m c c0 D x ξ := by
    by_cases htop : recourseThreshold m D x 0 ≤ ξ
    · refine ⟨(fun i ↦ D i * x i, ξ - recourseThreshold m D x 0), ?_, ?_⟩
      · rw [mem_recourseFeasible_iff]
        refine ⟨fun i ↦ ⟨hDx i, le_rfl⟩, sub_nonneg.mpr htop, ?_⟩
        rw [recourseThreshold_def]
        simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]
        ring
      · have hval : ∑ i : Fin m, c i * (D i * x i) + c0 * (ξ - recourseThreshold m D x 0) =
            recourseIntercept m c c0 D x 0 + cExt c0 c 0 * ξ := by
          rw [recourseIntercept_def, recourseThreshold_def, cExt_zero]
          simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]
          rw [mul_sub, Finset.mul_sum]
          have hsum : (∑ i : Fin m, c i * (D i * x i)) - ∑ i : Fin m, c0 * (D i * x i) =
              ∑ i : Fin m, D i * (c i - c0) * x i := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          linarith
        refine le_antisymm ?_ ?_
        · rw [hval, recourseMaxAffine_def]
          exact Finset.le_sup' (fun k : Fin (m + 1) ↦
            recourseIntercept m c c0 D x k + cExt c0 c k * ξ) (Finset.mem_univ 0)
        · refine recourseMaxAffine_le_feasible hc_le hc_anti ?_
          rw [mem_recourseFeasible_iff]
          refine ⟨fun i ↦ ⟨hDx i, le_rfl⟩, sub_nonneg.mpr htop, ?_⟩
          rw [recourseThreshold_def]
          simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]
          ring
    · push Not at htop
      have hm : 0 < m := by
        by_contra hm0
        have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
        subst hm0'
        have hzero : recourseThreshold 0 D x 0 = 0 := by
          rw [recourseThreshold_def]
          simp
        linarith
      let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦
        recourseThreshold m D x k.succ ≤ ξ
      have hS_ne : S.Nonempty := by
        refine ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hlast : (⟨m - 1, Nat.sub_lt hm one_pos⟩ : Fin m).succ = Fin.last m := by
          ext
          simp only [Fin.val_succ, Fin.val_last]
          omega
        rw [hlast, recourseThreshold_last]
        exact hξ
      let k₀ : Fin m := S.min' hS_ne
      have hk₀_lo : recourseThreshold m D x k₀.succ ≤ ξ :=
        (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
      have hk₀_hi : ξ < recourseThreshold m D x k₀.castSucc := by
        by_cases hk0 : k₀.1 = 0
        · have hcast : k₀.castSucc = 0 := by ext; simp [hk0]
          rwa [hcast]
        · have hkpos : 0 < k₀.1 := Nat.pos_of_ne_zero hk0
          let k' : Fin m := ⟨k₀.1 - 1, lt_of_lt_of_le (Nat.sub_lt hkpos one_pos) k₀.isLt.le⟩
          have hk'lt : k' < k₀ := by
            change k'.1 < k₀.1
            simp only [k']
            omega
          have hk'notin : k' ∉ S := fun hmem ↦ (Finset.min'_le S k' hmem).not_gt hk'lt
          have hsucc_eq : k'.succ = k₀.castSucc := by
            ext
            simp only [Fin.val_succ, Fin.val_castSucc, k']
            omega
          have hnotle : ¬ recourseThreshold m D x k'.succ ≤ ξ := by
            intro hle
            exact hk'notin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          rw [hsucc_eq] at hnotle
          exact lt_of_not_ge hnotle
      let y : Fin m → ℝ := fun i ↦
        if k₀.1 < i.1 then D i * x i
        else if i = k₀ then ξ - recourseThreshold m D x k₀.succ else 0
      have hfeas : (y, (0 : ℝ)) ∈ recourseFeasible m D x ξ := by
        rw [mem_recourseFeasible_iff]
        refine ⟨fun i ↦ ?_, le_rfl, ?_⟩
        · simp only [y]
          split_ifs with hlt heq
          · exact ⟨hDx i, le_rfl⟩
          · refine ⟨sub_nonneg.mpr hk₀_lo, ?_⟩
            subst heq
            have hdiff := recourseThreshold_castSucc_sub_succ D x k₀
            linarith
          · exact ⟨le_rfl, hDx i⟩
        · rw [add_zero]
          have hsplit : ∑ i : Fin m, y i =
              (∑ i : Fin m, if k₀.1 < i.1 then D i * x i else 0) +
                (ξ - recourseThreshold m D x k₀.succ) := by
            have hite : ∀ i : Fin m, y i =
                (if k₀.1 < i.1 then D i * x i else 0) +
                  (if i = k₀ then ξ - recourseThreshold m D x k₀.succ else 0) := by
              intro i
              simp only [y]
              by_cases h1 : k₀.1 < i.1
              · have hne : i ≠ k₀ := fun h ↦ by subst h; exact h1.false
                simp [h1, hne]
              · simp [h1]
            simp_rw [hite, Finset.sum_add_distrib]
            simp
          rw [hsplit]
          have hthresh : (∑ i : Fin m, if k₀.1 < i.1 then D i * x i else 0) =
              recourseThreshold m D x k₀.succ := by
            rw [recourseThreshold_def]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Fin.val_succ]
            by_cases h1 : k₀.1 < i.1
            · have h2 : k₀.1 + 1 ≤ i.1 := h1
              simp only [h1, h2, ↓reduceIte]
            · have h2 : ¬ k₀.1 + 1 ≤ i.1 := h1
              simp only [h1, h2, ↓reduceIte]
          rw [hthresh]
          ring
      refine ⟨(y, 0), hfeas, le_antisymm ?_ (recourseMaxAffine_le_feasible hc_le hc_anti hfeas)⟩
      have hobj : ∑ i : Fin m, c i * y i + c0 * 0 =
          recourseIntercept m c c0 D x k₀.succ + cExt c0 c k₀.succ * ξ := by
        rw [mul_zero, add_zero, recourseIntercept_def, cExt_succ]
        have hite : ∀ i : Fin m, c i * y i =
            (if k₀.1 < i.1 then c i * (D i * x i) else 0) +
              (if i = k₀ then c k₀ * (ξ - recourseThreshold m D x k₀.succ) else 0) := by
          intro i
          simp only [y]
          by_cases h1 : k₀.1 < i.1
          · have hne : i ≠ k₀ := fun h ↦ by subst h; exact h1.false
            simp [h1, hne]
          · by_cases h2 : i = k₀
            · subst h2; simp
            · simp [h1, h2]
        simp_rw [hite, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [recourseThreshold_def]
        have hsub : c k₀ * (ξ - ∑ i : Fin m, if k₀.succ.1 ≤ i.1 then D i * x i else 0) =
            c k₀ * ξ - ∑ i : Fin m, if k₀.1 < i.1 then c k₀ * (D i * x i) else 0 := by
          rw [mul_sub, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Fin.val_succ]
          by_cases h1 : k₀.1 < i.1
          · have h2 : k₀.1 + 1 ≤ i.1 := h1
            simp only [h1, h2, ↓reduceIte]
          · have h2 : ¬ k₀.1 + 1 ≤ i.1 := h1
            simp only [h1, h2, ↓reduceIte, mul_zero]
        have hdiff_sum : (∑ i : Fin m, if k₀.1 < i.1 then c i * (D i * x i) else 0) -
            (∑ i : Fin m, if k₀.1 < i.1 then c k₀ * (D i * x i) else 0) =
            ∑ i : Fin m, if k₀.succ.1 ≤ i.1 then D i * (c i - c k₀) * x i else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Fin.val_succ]
          by_cases h1 : k₀.1 < i.1
          · have h2 : k₀.1 + 1 ≤ i.1 := h1
            simp only [h1, h2, ↓reduceIte]
            ring
          · have h2 : ¬ k₀.1 + 1 ≤ i.1 := h1
            simp only [h1, h2, ↓reduceIte, sub_self]
        linarith
      rw [hobj, recourseMaxAffine_def]
      exact Finset.le_sup' (fun k : Fin (m + 1) ↦
        recourseIntercept m c c0 D x k + cExt c0 c k * ξ) (Finset.mem_univ k₀.succ)
  obtain ⟨ys, hys, hys_eq⟩ := hwitness
  rw [recourseCost_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨recourseMaxAffine m c c0 D x ξ, ?_⟩ ⟨ys, hys, hys_eq.symm⟩
    rintro v ⟨ys', hys', rfl⟩
    exact recourseMaxAffine_le_feasible hc_le hc_anti hys'
  · refine le_csInf ⟨_, ⟨ys, hys, hys_eq.symm⟩⟩ ?_
    rintro v ⟨ys', hys', rfl⟩
    exact recourseMaxAffine_le_feasible hc_le hc_anti hys'

/-- Closed-form characterization of the single-customer recourse LP optimal cost as
`recourseMaxAffine` when `0 ≤ ξ`, `∀ i, 0 ≤ D i * x i`, `∀ i, 0 ≤ c i ∧ c i < c0`, and `c` is
antitone. -/
theorem recourseCost_eq_recourseMaxAffine {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ} {D : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {ξ : ℝ} (hξ : 0 ≤ ξ) (hDx : ∀ i, 0 ≤ D i * x i)
    (hc : ∀ i, 0 ≤ c i ∧ c i < c0) (hc_anti : Antitone c) :
    recourseCost m c c0 D x ξ = recourseMaxAffine m c c0 D x ξ :=
  recourseCost_eq_recourseMaxAffine_aux hξ hDx (fun i ↦ (hc i).2.le) hc_anti

private lemma recourseCost_perm {m : ℕ} (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : ℝ) (π : Equiv.Perm (Fin m)) :
    recourseCost m c c0 D x ξ =
      recourseCost m (c ∘ π) c0 (D ∘ π) (WithLp.toLp 2 (fun i ↦ x (π i))) ξ := by
  rw [recourseCost_def, recourseCost_def]
  congr 1
  ext v
  constructor
  · rintro ⟨ys, hys, rfl⟩
    rw [mem_recourseFeasible_iff] at hys
    refine ⟨(ys.1 ∘ π, ys.2), ?_, ?_⟩
    · rw [mem_recourseFeasible_iff]
      refine ⟨fun i ↦ hys.1 (π i), hys.2.1, ?_⟩
      simpa [Equiv.sum_comp π ys.1] using hys.2.2
    · simp only [Function.comp_apply]
      rw [Equiv.sum_comp π (fun i ↦ c i * ys.1 i)]
  · rintro ⟨ys, hys, rfl⟩
    rw [mem_recourseFeasible_iff] at hys
    refine ⟨(ys.1 ∘ π.symm, ys.2), ?_, ?_⟩
    · rw [mem_recourseFeasible_iff]
      refine ⟨fun i ↦ ?_, hys.2.1, ?_⟩
      · simpa using hys.1 (π.symm i)
      · simpa [Equiv.sum_comp π.symm ys.1] using hys.2.2
    · simp only [Function.comp_apply]
      congr 1
      simpa using Equiv.sum_comp π (fun i ↦ c i * ys.1 (π.symm i))

/-- Closed-form characterization of the single-customer recourse LP optimal cost for an arbitrary
cost vector `c` via a sorting permutation `π : Equiv.Perm (Fin m)` making `c ∘ π` antitone. -/
theorem recourseCost_eq_recourseMaxAffine_of_perm {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ}
    {D : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin m)} {ξ : ℝ} (π : Equiv.Perm (Fin m))
    (hξ : 0 ≤ ξ) (hDx : ∀ i, 0 ≤ D i * x i) (hc : ∀ i, 0 ≤ c i ∧ c i < c0)
    (hc_anti : Antitone (c ∘ π)) :
    recourseCost m c c0 D x ξ =
      recourseMaxAffine m (c ∘ π) c0 (D ∘ π) (WithLp.toLp 2 (fun i ↦ x (π i))) ξ := by
  rw [recourseCost_perm c c0 D x ξ π]
  exact recourseCost_eq_recourseMaxAffine hξ (fun i ↦ hDx (π i)) (fun i ↦ hc (π i)) hc_anti

/-- Genuine-carrier counterexample showing that when demand `ξ = -1 < 0`, the single-customer
recourse LP is infeasible (`recourseFeasible = ∅`, `recourseCostTop = ⊤`, `recourseCost = 0`),
whereas `recourseMaxAffine` evaluates to `-1`. -/
theorem recourseLP_infeasible_neg_demand_counterexample :
    let c : Fin 1 → ℝ := fun _ ↦ 1
    let c0 : ℝ := 2
    let D : Fin 1 → ℝ := fun _ ↦ 1
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    x ∈ facilitySet 1 1 ∧
      (∀ i, 0 ≤ c i ∧ c i < c0) ∧ Antitone c ∧ (∀ i, 0 ≤ D i * x i) ∧
      recourseFeasible 1 D x (-1) = ∅ ∧
      recourseCostTop 1 c c0 D x (-1) = ⊤ ∧
      recourseCost 1 c c0 D x (-1) = 0 ∧
      recourseMaxAffine 1 c c0 D x (-1) = -1 := by
  intro c c0 D x
  have hfeas : recourseFeasible 1 D x (-1) = ∅ := by
    ext ys
    simp only [mem_recourseFeasible_iff, mem_empty_iff_false, iff_false, not_and]
    intro hy hs hsum
    have hy0 := (hy 0).1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
    linarith
  refine ⟨?_, fun _ ↦ ⟨zero_le_one, one_lt_two⟩, fun _ _ _ ↦ le_rfl, fun _ ↦ by simp [D, x],
      hfeas, ?_, ?_, ?_⟩
  · rw [mem_facilitySet_iff]
    exact ⟨fun _ ↦ Or.inr rfl, by simp [x]⟩
  · rw [recourseCostTop_def, hfeas]
    simp
  · rw [recourseCost_def, hfeas]
    simp
  · rw [recourseMaxAffine_def]
    have h0 : recourseIntercept 1 c c0 D x 0 + cExt c0 c 0 * (-1 : ℝ) = -3 := by
      rw [recourseIntercept_def, cExt_zero]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_zero,
        le_refl, ↓reduceIte, c, c0, D, x]
      norm_num
    have h1 : recourseIntercept 1 c c0 D x 1 + cExt c0 c 1 * (-1 : ℝ) = -1 := by
      have h1_last : (1 : Fin 2) = Fin.last 1 := rfl
      have h1_cExt : cExt c0 c (1 : Fin 2) = c 0 := cExt_succ c0 c 0
      rw [h1_cExt, h1_last, recourseIntercept_last, zero_add]
      simp [c]
    have hsup : Finset.sup' Finset.univ Finset.univ_nonempty
        (fun k : Fin 2 ↦ recourseIntercept 1 c c0 D x k + cExt c0 c k * (-1 : ℝ)) =
        max (recourseIntercept 1 c c0 D x 0 + cExt c0 c 0 * (-1 : ℝ))
          (recourseIntercept 1 c c0 D x 1 + cExt c0 c 1 * (-1 : ℝ)) := by
      let f : Fin 2 → ℝ := fun k ↦ recourseIntercept 1 c c0 D x k + cExt c0 c k * (-1 : ℝ)
      refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
        (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
      cases k using Fin.cases with
      | zero => exact le_max_left _ _
      | succ j => rw [Fin.eq_zero j]; exact le_max_right _ _
    rw [hsup, h0, h1]
    norm_num

/-! ### Proposition 4: Piecewise Affine Structure, Convexity, and Monotonicity -/

/-- Telescoping difference of consecutive recourse intercepts:
`a_{k+1}(x) - a_k(x) = (cExt c0 c k - c k) * ξ̂_k(x)`. -/
theorem recourseIntercept_succ_sub_castSucc {m : ℕ} (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    recourseIntercept m c c0 D x k.succ - recourseIntercept m c c0 D x k.castSucc =
      (cExt c0 c k.castSucc - c k) * recourseThreshold m D x k.castSucc := by
  rw [recourseIntercept_def, recourseIntercept_def, recourseThreshold_def,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [cExt_succ, Fin.val_succ, Fin.val_castSucc]
  by_cases hik : i.1 < k.1
  · have h1 : ¬ k.1 + 1 ≤ i.1 := by omega
    have h2 : ¬ k.1 ≤ i.1 := by omega
    simp only [h1, h2, ↓reduceIte, sub_self, mul_zero]
  · by_cases heq : i.1 = k.1
    · have hik' : i = k := Fin.ext heq
      subst hik'
      have h1 : ¬ i.1 + 1 ≤ i.1 := by omega
      have h2 : i.1 ≤ i.1 := le_rfl
      simp only [h1, h2, ↓reduceIte, zero_sub]
      ring
    · have h1 : k.1 + 1 ≤ i.1 := by omega
      have h2 : k.1 ≤ i.1 := by omega
      simp only [h1, h2, ↓reduceIte]
      ring

/-- The breakpoint thresholds `recourseThreshold m D x k` are antitone in `k : Fin (m + 1)`
whenever `∀ i, 0 ≤ D i * x i`. -/
theorem antitone_recourseThreshold {m : ℕ} {D : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hDx : ∀ i, 0 ≤ D i * x i) : Antitone (recourseThreshold m D x) := by
  intro a b hab
  rw [recourseThreshold_def, recourseThreshold_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hb : b.1 ≤ i.1
  · have ha : a.1 ≤ i.1 := le_trans hab hb
    simp [ha, hb]
  · split_ifs
    · exact hDx i
    · exact le_rfl

private lemma recourseLine_eq_sum_from_zero {m : ℕ} (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (j : Fin (m + 1)) (ξ : ℝ) :
    recourseIntercept m c c0 D x j + cExt c0 c j * ξ =
      recourseIntercept m c c0 D x 0 + c0 * ξ +
        ∑ k : Fin m, if k.1 < j.1 then
          (cExt c0 c k.castSucc - c k) * (recourseThreshold m D x k.castSucc - ξ)
        else 0 := by
  induction j using Fin.induction with
  | zero => simp [cExt_zero]
  | succ j ih =>
    have hj_eq : (recourseIntercept m c c0 D x j.succ + cExt c0 c j.succ * ξ) -
        (recourseIntercept m c c0 D x j.castSucc + cExt c0 c j.castSucc * ξ) =
        (cExt c0 c j.castSucc - c j) * (recourseThreshold m D x j.castSucc - ξ) := by
      have hsub := recourseIntercept_succ_sub_castSucc c c0 D x j
      rw [cExt_succ]
      linarith
    have hsum : (∑ k : Fin m, if k.1 < j.succ.1 then
          (cExt c0 c k.castSucc - c k) * (recourseThreshold m D x k.castSucc - ξ) else 0) =
        (∑ k : Fin m, if k.1 < j.castSucc.1 then
          (cExt c0 c k.castSucc - c k) * (recourseThreshold m D x k.castSucc - ξ) else 0) +
          (cExt c0 c j.castSucc - c j) * (recourseThreshold m D x j.castSucc - ξ) := by
      have hsingle : (cExt c0 c j.castSucc - c j) * (recourseThreshold m D x j.castSucc - ξ) =
          ∑ k : Fin m, if k = j then
            (cExt c0 c k.castSucc - c k) * (recourseThreshold m D x k.castSucc - ξ) else 0 := by
        simp
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases hlt : k.1 < j.1
      · have hne : k ≠ j := Fin.ne_of_lt hlt
        have hlt' : k.1 < j.1 + 1 := by omega
        simp [hlt, hne, hlt']
      · by_cases heq : k = j
        · subst heq
          simp
        · have hlt' : ¬ k.1 < j.1 + 1 := by
            intro h
            apply heq
            ext
            omega
          simp [hlt, heq, hlt']
    linarith

private lemma cExt_castSucc_sub_nonneg {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ}
    (hc_le : ∀ i, c i ≤ c0) (hc_anti : Antitone c) (k : Fin m) :
    0 ≤ cExt c0 c k.castSucc - c k := by
  have hle : k.castSucc ≤ k.succ := Nat.le_succ k.1
  have hanti := antitone_cExt hc_le hc_anti hle
  rw [cExt_succ] at hanti
  exact sub_nonneg.mpr hanti

/-- Telescoping representation of `recourseMaxAffine m c c0 D x ξ` as a base affine line plus
a nonnegative weighted sum of hinge terms `max 0 (recourseThreshold m D x k.castSucc - ξ)`. -/
theorem recourseMaxAffine_eq_sum_max {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ} {D : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hc_le : ∀ i, c i ≤ c0) (hc_anti : Antitone c)
    (hDx : ∀ i, 0 ≤ D i * x i) (ξ : ℝ) :
    recourseMaxAffine m c c0 D x ξ =
      recourseIntercept m c c0 D x 0 + c0 * ξ +
        ∑ k : Fin m, (cExt c0 c k.castSucc - c k) *
          max 0 (recourseThreshold m D x k.castSucc - ξ) := by
  classical
  set rhs := recourseIntercept m c c0 D x 0 + c0 * ξ +
    ∑ k : Fin m, (cExt c0 c k.castSucc - c k) * max 0 (recourseThreshold m D x k.castSucc - ξ)
  refine le_antisymm ?_ ?_
  · rw [recourseMaxAffine_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    rw [recourseLine_eq_sum_from_zero c c0 D x j ξ]
    dsimp only [rhs]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
    have hdiff := cExt_castSucc_sub_nonneg hc_le hc_anti k
    split_ifs
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hdiff
    · exact mul_nonneg hdiff (le_max_left _ _)
  · have hcut : ∃ j : Fin (m + 1),
        (∀ k : Fin m, k.1 < j.1 → ξ ≤ recourseThreshold m D x k.castSucc) ∧
        (∀ k : Fin m, j.1 ≤ k.1 → recourseThreshold m D x k.castSucc ≤ ξ) := by
      let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦
        recourseThreshold m D x k.castSucc ≤ ξ
      by_cases hS : S.Nonempty
      · let k₀ : Fin m := S.min' hS
        refine ⟨k₀.castSucc, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · have hklt : k < k₀ := hk
          have hnot : k ∉ S := fun hmem ↦ (Finset.min'_le S k hmem).not_gt hklt
          have hnotle : ¬ recourseThreshold m D x k.castSucc ≤ ξ := fun hle ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          exact le_of_not_ge hnotle
        · have hle : k₀.castSucc ≤ k.castSucc := hk
          have hk₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2
          exact (antitone_recourseThreshold hDx hle).trans hk₀
      · refine ⟨Fin.last m, fun k _ ↦ ?_, fun k hk ↦ ?_⟩
        · have hnot : k ∉ S := fun hmem ↦ hS ⟨k, hmem⟩
          have hnotle : ¬ recourseThreshold m D x k.castSucc ≤ ξ := fun hle ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          exact le_of_not_ge hnotle
        · exact absurd hk (Nat.not_le_of_gt k.isLt)
    obtain ⟨j, hlo, hhi⟩ := hcut
    have heq : rhs = recourseIntercept m c c0 D x j + cExt c0 c j * ξ := by
      rw [recourseLine_eq_sum_from_zero c c0 D x j ξ]
      dsimp only [rhs]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.1 < j.1
      · simp [hk, max_eq_right (sub_nonneg.mpr (hlo k hk))]
      · have hkge : j.1 ≤ k.1 := Nat.le_of_not_lt hk
        simp [hk, max_eq_left (sub_nonpos.mpr (hhi k hkge))]
    rw [heq, recourseMaxAffine_def]
    exact Finset.le_sup' (fun i : Fin (m + 1) ↦
      recourseIntercept m c c0 D x i + cExt c0 c i * ξ) (Finset.mem_univ j)

private lemma recourseMaxAffine_eq_of_bounds {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ} {D : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hc_le : ∀ i, c i ≤ c0) (hc_anti : Antitone c)
    (hDx : ∀ i, 0 ≤ D i * x i) (j : Fin (m + 1)) {ξ : ℝ}
    (hlo : ∀ k : Fin m, j.1 ≤ k.1 → recourseThreshold m D x k.castSucc ≤ ξ)
    (hhi : ∀ k : Fin m, k.1 < j.1 → ξ ≤ recourseThreshold m D x k.castSucc) :
    recourseMaxAffine m c c0 D x ξ = recourseIntercept m c c0 D x j + cExt c0 c j * ξ := by
  rw [recourseMaxAffine_eq_sum_max hc_le hc_anti hDx ξ,
    recourseLine_eq_sum_from_zero c c0 D x j ξ]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.1 < j.1
  · simp [hk, max_eq_right (sub_nonneg.mpr (hhi k hk))]
  · have hkge : j.1 ≤ k.1 := Nat.le_of_not_lt hk
    simp [hk, max_eq_left (sub_nonpos.mpr (hlo k hkge))]

/-- Unified piecewise affine characterization of `recourseMaxAffine m c c0 D x ξ` on all `m + 1`
regions indexed by `k : Fin (m + 1)`. -/
theorem recourseMaxAffine_eq_piece {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ} {D : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hc_le : ∀ i, c i ≤ c0) (hc_anti : Antitone c)
    (hDx : ∀ i, 0 ≤ D i * x i) (k : Fin (m + 1)) {ξ : ℝ}
    (hlo : (if hk : k.1 < m then (recourseThreshold m D x ⟨k.1, Nat.lt_succ_of_lt hk⟩ : EReal)
      else ⊥) ≤ (ξ : EReal))
    (hhi : (ξ : EReal) ≤ Fin.cases ⊤ (fun j : Fin m ↦
      (recourseThreshold m D x j.castSucc : EReal)) k) :
    recourseMaxAffine m c c0 D x ξ = recourseIntercept m c c0 D x k + cExt c0 c k * ξ := by
  refine recourseMaxAffine_eq_of_bounds hc_le hc_anti hDx k ?_ ?_
  · intro j hj
    have hkm : k.1 < m := lt_of_le_of_lt hj j.isLt
    simp only [hkm, ↓reduceDIte, EReal.coe_le_coe_iff] at hlo
    have hk_le_j : (⟨k.1, Nat.lt_succ_of_lt hkm⟩ : Fin (m + 1)) ≤ j.castSucc := hj
    exact (antitone_recourseThreshold hDx hk_le_j).trans hlo
  · intro j hj
    cases k using Fin.cases with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ i =>
      simp only [Fin.cases_succ, EReal.coe_le_coe_iff] at hhi
      have hji : j.castSucc ≤ i.castSucc := Nat.le_of_lt_succ hj
      exact hhi.trans (antitone_recourseThreshold hDx hji)

/-- For `m = 0`, `recourseMaxAffine 0 c c0 D x ξ = c0 * ξ` everywhere on `ℝ`. -/
theorem recourseMaxAffine_zero (c : Fin 0 → ℝ) (c0 : ℝ) (D : Fin 0 → ℝ)
    (x : EuclideanSpace ℝ (Fin 0)) (ξ : ℝ) :
    recourseMaxAffine 0 c c0 D x ξ = c0 * ξ := by
  rw [recourseMaxAffine_def]
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
  · rw [Fin.eq_zero k, recourseIntercept_def, cExt_zero]
    simp
  · have h0 := Finset.le_sup' (fun k : Fin 1 ↦
      recourseIntercept 0 c c0 D x k + cExt c0 c k * ξ) (Finset.mem_univ 0)
    rwa [recourseIntercept_def, cExt_zero, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      at h0

/-- On `[recourseThreshold m D x 0, ∞)`, `recourseMaxAffine m c c0 D x ξ` equals the top-slope
affine piece `recourseIntercept m c c0 D x 0 + c0 * ξ`. -/
theorem recourseMaxAffine_eq_of_ge_threshold_zero {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ}
    {D : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin m)} (hc_le : ∀ i, c i ≤ c0)
    (hc_anti : Antitone c) (hDx : ∀ i, 0 ≤ D i * x i) {ξ : ℝ}
    (hξ : recourseThreshold m D x 0 ≤ ξ) :
    recourseMaxAffine m c c0 D x ξ = recourseIntercept m c c0 D x 0 + c0 * ξ := by
  rw [← cExt_zero c0 c]
  refine recourseMaxAffine_eq_of_bounds hc_le hc_anti hDx 0 (fun k _ ↦ ?_)
    (fun k hk ↦ absurd hk (Nat.not_lt_zero _))
  exact (antitone_recourseThreshold hDx (Fin.zero_le k.castSucc)).trans hξ

/-- On each interior interval `[recourseThreshold m D x k.succ, recourseThreshold m D x k.castSucc)`
(`k : Fin m`), `recourseMaxAffine` equals `recourseIntercept m c c0 D x k.succ + c k * ξ`. -/
theorem recourseMaxAffine_eq_of_mem_Ico {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ} {D : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hc_le : ∀ i, c i ≤ c0) (hc_anti : Antitone c)
    (hDx : ∀ i, 0 ≤ D i * x i) (k : Fin m) {ξ : ℝ}
    (hlo : recourseThreshold m D x k.succ ≤ ξ)
    (hhi : ξ < recourseThreshold m D x k.castSucc) :
    recourseMaxAffine m c c0 D x ξ = recourseIntercept m c c0 D x k.succ + c k * ξ := by
  rw [← cExt_succ c0 c k]
  refine recourseMaxAffine_eq_of_bounds hc_le hc_anti hDx k.succ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · exact (antitone_recourseThreshold hDx hj).trans hlo
  · have hjk : j.castSucc ≤ k.castSucc := Nat.le_of_lt_succ hj
    exact hhi.le.trans (antitone_recourseThreshold hDx hjk)

/-- On the lower tail `(-∞, recourseThreshold m D x ⟨m - 1, _⟩)` for `0 < m`,
`recourseMaxAffine` equals `c ⟨m - 1, _⟩ * ξ`. -/
theorem recourseMaxAffine_eq_of_lt_threshold_last {m : ℕ} (hm : 0 < m) {c : Fin m → ℝ} {c0 : ℝ}
    {D : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin m)} (hc_le : ∀ i, c i ≤ c0)
    (hc_anti : Antitone c) (hDx : ∀ i, 0 ≤ D i * x i) {ξ : ℝ}
    (hhi : ξ < recourseThreshold m D x (⟨m - 1, Nat.sub_lt hm one_pos⟩ : Fin m).castSucc) :
    recourseMaxAffine m c c0 D x ξ = c ⟨m - 1, Nat.sub_lt hm one_pos⟩ * ξ := by
  let klast : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
  have hlast_succ : klast.succ = Fin.last m := by
    ext
    simp only [Fin.val_succ, Fin.val_last, klast]
    omega
  have heq := recourseMaxAffine_eq_of_bounds hc_le hc_anti hDx (Fin.last m)
    (fun j hj ↦ absurd hj (Nat.not_le_of_gt j.isLt))
    (fun j _ ↦ by
      have hjk : j.castSucc ≤ klast.castSucc := by
        change j.1 ≤ m - 1
        omega
      exact hhi.le.trans (antitone_recourseThreshold hDx hjk))
  rw [recourseIntercept_last, zero_add, ← hlast_succ, cExt_succ] at heq
  exact heq

/-- `recourseMaxAffine m c c0 D x` is convex on `ℝ`. -/
theorem convexOn_recourseMaxAffine (m : ℕ) (c : Fin m → ℝ) (c0 : ℝ) (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (recourseMaxAffine m c c0 D x) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  rw [recourseMaxAffine_def, recourseMaxAffine_def, recourseMaxAffine_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  have hcomb : recourseIntercept m c c0 D x k + cExt c0 c k * (a • ξ₁ + b • ξ₂) =
      a • (recourseIntercept m c c0 D x k + cExt c0 c k * ξ₁) +
        b • (recourseIntercept m c c0 D x k + cExt c0 c k * ξ₂) := by
    simp only [smul_eq_mul]
    linear_combination recourseIntercept m c c0 D x k * hab.symm
  rw [hcomb]
  have hk1 := Finset.le_sup' (fun j : Fin (m + 1) ↦
    recourseIntercept m c c0 D x j + cExt c0 c j * ξ₁) (Finset.mem_univ k)
  have hk2 := Finset.le_sup' (fun j : Fin (m + 1) ↦
    recourseIntercept m c c0 D x j + cExt c0 c j * ξ₂) (Finset.mem_univ k)
  exact add_le_add (mul_le_mul_of_nonneg_left hk1 ha) (mul_le_mul_of_nonneg_left hk2 hb)

/-- `recourseMaxAffine m c c0 D x` is monotone increasing on `ℝ` whenever `0 ≤ c0` and
`∀ i, 0 ≤ c i`. -/
theorem monotone_recourseMaxAffine {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ} (D : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (hc0 : 0 ≤ c0) (hc : ∀ i, 0 ≤ c i) :
    Monotone (recourseMaxAffine m c c0 D x) := by
  intro ξ₁ ξ₂ hξ
  rw [recourseMaxAffine_def, recourseMaxAffine_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  have hck : 0 ≤ cExt c0 c k := Fin.cases hc0 hc k
  have hle : recourseIntercept m c c0 D x k + cExt c0 c k * ξ₁ ≤
      recourseIntercept m c c0 D x k + cExt c0 c k * ξ₂ :=
    add_le_add_right (mul_le_mul_of_nonneg_left hξ hck) _
  exact hle.trans (Finset.le_sup' (fun j : Fin (m + 1) ↦
    recourseIntercept m c c0 D x j + cExt c0 c j * ξ₂) (Finset.mem_univ k))

/-! ### Lemmas 5, 9, and 10: Standard Normal Integral Identities -/

/-- Integration identity for `ζ * φ(ζ)` over `[a, b]` against the standard normal density. -/
theorem intervalIntegral_mul_gaussianPDFReal (a b : ℝ) :
    ∫ ζ in a..b, ζ * gaussianPDFReal 0 1 ζ =
      gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (-gaussianPDFReal 0 1) (t * gaussianPDFReal 0 1 t) t := by
    intro t _
    have hd := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
    convert hd.neg using 1
    simp [sub_zero, NNReal.coe_one, div_one]
  have hint : IntervalIntegrable (fun t ↦ t * gaussianPDFReal 0 1 t) volume a b := by
    refine (continuous_id.mul ?_).intervalIntegrable a b
    rw [gaussianPDFReal_def]
    fun_prop
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Pi.neg_apply] at hres
  linarith

/-- Standard normal density identity `φ(z) = E[ζ · 1_{ζ + z > 0}]` for `ζ ~ N(0, 1)`. -/
theorem gaussianPDFReal_eq_integral_indicator_mul (z : ℝ) :
    gaussianPDFReal 0 1 z =
      ∫ ζ, (if 0 < ζ + z then ζ else 0) ∂gaussianReal 0 1 := by
  have hgauss : ∫ ζ, (if 0 < ζ + z then ζ else 0) ∂gaussianReal 0 1 =
      ∫ ζ, gaussianPDFReal 0 1 ζ * (if 0 < ζ + z then ζ else 0) := by
    simpa [smul_eq_mul] using
      (integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero
        (f := fun ζ : ℝ ↦ if 0 < ζ + z then ζ else 0))
  have hind : (fun ζ : ℝ ↦ gaussianPDFReal 0 1 ζ * (if 0 < ζ + z then ζ else 0)) =
      (Ioi (-z)).indicator (fun ζ : ℝ ↦ ζ * gaussianPDFReal 0 1 ζ) := by
    ext ζ
    by_cases h : 0 < ζ + z
    · have hmem : ζ ∈ Ioi (-z) := by simpa [mem_Ioi] using (by linarith : -z < ζ)
      simp [h, hmem, mul_comm]
    · have hnmem : ζ ∉ Ioi (-z) := by simpa [mem_Ioi] using (by linarith : ¬ -z < ζ)
      simp [h, hnmem]
  have hint_all : Integrable (fun ζ : ℝ ↦ ζ * gaussianPDFReal 0 1 ζ) volume := by
    have hid : Integrable (fun ζ : ℝ ↦ ζ) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
    have hdens := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero (g := fun ζ : ℝ ↦ ζ)).mp hid
    refine hdens.congr (ae_of_all _ fun ζ ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have htend_int : Tendsto (fun b : ℝ ↦ ∫ ζ in (-z)..b, ζ * gaussianPDFReal 0 1 ζ) atTop
      (𝓝 (∫ ζ in Ioi (-z), ζ * gaussianPDFReal 0 1 ζ)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (-z) hint_all.integrableOn tendsto_id
  have htend_pdf : Tendsto (fun b : ℝ ↦ gaussianPDFReal 0 1 (-z) - gaussianPDFReal 0 1 b)
      atTop (𝓝 (gaussianPDFReal 0 1 (-z))) := by
    have h0 : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
      have heq : gaussianPDFReal 0 1 =
          fun b : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(b ^ 2 / 2)) :=
        funext TauCeti.Probability.gaussianPDFReal_zero_one
      rw [heq]
      have hexp : Tendsto (fun b : ℝ ↦ -(b ^ 2 / 2)) atTop atBot := by
        refine tendsto_neg_atTop_atBot.comp ?_
        exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const zero_lt_two
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hexp)
    simpa using tendsto_const_nhds.sub h0
  have htend_eq : (fun b : ℝ ↦ ∫ ζ in (-z)..b, ζ * gaussianPDFReal 0 1 ζ) =
      fun b : ℝ ↦ gaussianPDFReal 0 1 (-z) - gaussianPDFReal 0 1 b :=
    funext fun b ↦ intervalIntegral_mul_gaussianPDFReal (-z) b
  rw [hgauss, hind, integral_indicator measurableSet_Ioi]
  rw [htend_eq] at htend_int
  rw [← TauCeti.Probability.gaussianPDFReal_zero_neg 1 z]
  exact (tendsto_nhds_unique htend_int htend_pdf).symm

/-- Standard normal loss expectation identity `Ψ(z) = E[max 0 (ζ + z)]` for `ζ ~ N(0, 1)`. -/
theorem normalLoss_eq_integral_max (z : ℝ) :
    normalLoss z = ∫ ζ, max 0 (ζ + z) ∂gaussianReal 0 1 := by
  have hsplit : (fun ζ : ℝ ↦ max 0 (ζ + z)) =
      fun ζ : ℝ ↦ (if 0 < ζ + z then ζ else 0) + z * (if 0 < ζ + z then 1 else 0) := by
    ext ζ
    by_cases h : 0 < ζ + z
    · simp [h, max_eq_right h.le]
    · simp [h, max_eq_left (not_lt.mp h)]
  have hint1 : Integrable (fun ζ : ℝ ↦ if 0 < ζ + z then ζ else 0) (gaussianReal 0 1) := by
    refine (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono' ?_
      (ae_of_all _ fun ζ ↦ ?_)
    · exact Measurable.aestronglyMeasurable
        (Measurable.ite (measurableSet_lt measurable_const (measurable_id.add_const z))
          measurable_id measurable_const)
    · rw [Real.norm_eq_abs]
      split_ifs
      · exact le_rfl
      · simp
  have hint2 : Integrable (fun ζ : ℝ ↦ z * (if 0 < ζ + z then (1 : ℝ) else 0))
      (gaussianReal 0 1) := by
    refine (integrable_const |z|).mono' ?_ (ae_of_all _ fun ζ ↦ ?_)
    · exact Measurable.aestronglyMeasurable
        (measurable_const.mul (Measurable.ite
          (measurableSet_lt measurable_const (measurable_id.add_const z))
          measurable_const measurable_const))
    · rw [Real.norm_eq_abs, abs_mul]
      split_ifs <;> simp
  have hind_eq : (fun ζ : ℝ ↦ if 0 < ζ + z then (1 : ℝ) else 0) =
      (Ioi (-z)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ζ
    by_cases h : 0 < ζ + z
    · have hmem : ζ ∈ Ioi (-z) := by simpa [mem_Ioi] using (by linarith : -z < ζ)
      simp [h, hmem]
    · have hnmem : ζ ∉ Ioi (-z) := by simpa [mem_Ioi] using (by linarith : ¬ -z < ζ)
      simp [h, hnmem]
  rw [hsplit, integral_add hint1 hint2, integral_const_mul,
    ← gaussianPDFReal_eq_integral_indicator_mul z, hind_eq,
    integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero (-z)]
  simp only [sub_neg_eq_add, zero_add, NNReal.coe_one, Real.sqrt_one, div_one]
  rw [normalLoss_def]
  ring

/-! ### Proposition 1: Gaussian Expectation and Abstract Model Reformulation -/

private lemma integrable_max_sub_gaussianReal (z : ℝ) :
    Integrable (fun ζ : ℝ ↦ max 0 ((-ζ) + z)) (gaussianReal 0 1) := by
  refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).add (integrable_const |z|)).mono'
    ?_ (ae_of_all _ fun ζ ↦ ?_)
  · exact (continuous_const.max (continuous_id.neg.add continuous_const)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    simp only [Pi.add_apply]
    exact max_le (by positivity) (by linarith [neg_le_abs ζ, le_abs_self z])

private lemma integral_max_neg_add_gaussianReal (z : ℝ) :
    ∫ ζ : ℝ, max 0 ((-ζ) + z) ∂gaussianReal 0 1 = normalLoss z := by
  have hsym : (gaussianReal 0 1).map (fun ζ : ℝ ↦ -ζ) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hmap : ∫ ζ : ℝ, max 0 ((-ζ) + z) ∂gaussianReal 0 1 =
      ∫ ζ : ℝ, max 0 (ζ + z) ∂(gaussianReal 0 1).map (fun ζ : ℝ ↦ -ζ) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, hsym, ← normalLoss_eq_integral_max z]

/-- Closed-form expectation of `recourseMaxAffine` under `ξ ~ N(μ, s^2)` (`0 < s`) in terms of
the standard normal loss function `normalLoss`. -/
theorem integral_recourseMaxAffine_gaussianReal {m : ℕ} {c : Fin m → ℝ} {c0 : ℝ} {D : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {μ s : ℝ} (hs : 0 < s) (hc_anti : Antitone c)
    (hc : ∀ i, 0 ≤ c i ∧ c i < c0) (hDx : ∀ i, 0 ≤ D i * x i) :
    ∫ ξ, recourseMaxAffine m c c0 D x ξ ∂gaussianReal μ ⟨s ^ 2, sq_nonneg s⟩ =
      recourseIntercept m c c0 D x 0 + c0 * μ +
        s * ∑ k : Fin m, (cExt c0 c k.castSucc - c k) *
          normalLoss ((recourseThreshold m D x k.castSucc - μ) / s) := by
  have hmap_law : (gaussianReal 0 1).map (fun ζ : ℝ ↦ μ + s * ζ) =
      gaussianReal μ ⟨s ^ 2, sq_nonneg s⟩ := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · simp only [mul_one]; rfl
  have hcont : Continuous (recourseMaxAffine m c c0 D x) := by
    have hfun : recourseMaxAffine m c c0 D x = fun ξ ↦
        Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 1) ↦
          recourseIntercept m c c0 D x k + cExt c0 c k * ξ :=
      funext (recourseMaxAffine_def m c c0 D x)
    rw [hfun]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦ by fun_prop
  rw [← hmap_law, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  simp_rw [recourseMaxAffine_eq_sum_max (fun i ↦ (hc i).2.le) hc_anti hDx]
  have hid : Integrable (fun ζ : ℝ ↦ ζ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  have hbase_int : Integrable (fun ζ : ℝ ↦
      recourseIntercept m c c0 D x 0 + c0 * (μ + s * ζ)) (gaussianReal 0 1) := by
    refine ((integrable_const (recourseIntercept m c c0 D x 0 + c0 * μ)).add
      (hid.const_mul (c0 * s))).congr (ae_of_all _ fun ζ ↦ ?_)
    dsimp
    ring
  have hterm_eq : ∀ k : Fin m, (fun ζ : ℝ ↦ (cExt c0 c k.castSucc - c k) *
        max 0 (recourseThreshold m D x k.castSucc - (μ + s * ζ))) =
      fun ζ : ℝ ↦ (s * (cExt c0 c k.castSucc - c k)) *
        max 0 ((-ζ) + (recourseThreshold m D x k.castSucc - μ) / s) := by
    intro k
    ext ζ
    have harg : s * ((-ζ) + (recourseThreshold m D x k.castSucc - μ) / s) =
        recourseThreshold m D x k.castSucc - (μ + s * ζ) := by
      field_simp [hs.ne']
      ring
    have hmax : max (0 : ℝ) (s * ((-ζ) + (recourseThreshold m D x k.castSucc - μ) / s)) =
        s * max 0 ((-ζ) + (recourseThreshold m D x k.castSucc - μ) / s) := by
      simpa using (mul_max_of_nonneg (0 : ℝ)
        ((-ζ) + (recourseThreshold m D x k.castSucc - μ) / s) hs.le).symm
    rw [← harg, hmax]
    ring
  have hsum_int : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun ζ : ℝ ↦ (cExt c0 c k.castSucc - c k) *
        max 0 (recourseThreshold m D x k.castSucc - (μ + s * ζ))) (gaussianReal 0 1) := by
    intro k _
    rw [hterm_eq k]
    exact (integrable_max_sub_gaussianReal _).const_mul _
  rw [integral_add hbase_int (integrable_finsetSum _ hsum_int),
    integral_finsetSum _ hsum_int]
  congr 1
  · have hlin : (fun ζ : ℝ ↦ recourseIntercept m c c0 D x 0 + c0 * (μ + s * ζ)) =
        fun ζ : ℝ ↦ (recourseIntercept m c c0 D x 0 + c0 * μ) + (c0 * s) * ζ := by
      ext ζ; ring
    rw [hlin, integral_add (integrable_const _) (hid.const_mul _), integral_const,
      integral_const_mul, integral_id_gaussianReal]
    simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hterm_eq k, integral_const_mul, integral_max_neg_add_gaussianReal]
    ring

private lemma inner_withLp_add_sum {m k : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (c : Fin m → Fin k → ℝ) (c0 : Fin k → ℝ) (D : Fin m → Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u x + ∑ j : Fin k, recourseIntercept m (fun i ↦ c i j) (c0 j) (fun i ↦ D i j) x 0 =
      inner ℝ (WithLp.toLp 2 (fun i ↦ u i + ∑ j : Fin k, D i j * (c i j - c0 j))) x := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, recourseIntercept_def,
    cExt_zero, Fin.val_zero, Nat.zero_le, ↓reduceIte]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Reformulation of `facilityLocationLearningObj` as `abstractObj e d r h q g σ x n` when
each customer's cost vector `fun i ↦ c i j` is sorted antitone. -/
theorem facilityLocationLearningObj_eq_abstractObj {m k : ℕ}
    (u : EuclideanSpace ℝ (Fin m)) (d : Fin k → ℝ)
    (c : Fin m → Fin k → ℝ) (c0 : Fin k → ℝ) (D : Fin m → Fin k → ℝ)
    (μ : Fin k → ℝ) (h : Fin k → ℝ → ℝ → ℝ) (σ : Fin k → ℝ)
    {x : EuclideanSpace ℝ (Fin m)} {n : EuclideanSpace ℝ (Fin k)}
    (hh : ∀ j, 0 < h j (n j) (σ j)) (hc_anti : ∀ j, Antitone (fun i ↦ c i j))
    (hc : ∀ j i, 0 ≤ c i j ∧ c i j < c0 j) (hDx : ∀ j i, 0 ≤ D i j * x i) :
    let e : ℝ := ∑ j : Fin k, c0 j * μ j
    let r : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i ↦ u i + ∑ j : Fin k, D i j * (c i j - c0 j))
    let q : Fin k → Fin m → ℝ := fun j i ↦
      cExt (c0 j) (fun t ↦ c t j) i.castSucc - c i j
    let g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ := fun j i y ↦
      recourseThreshold m (fun t ↦ D t j) y i.castSucc - μ j
    facilityLocationLearningObj u d c c0 D μ h σ x n = abstractObj e d r h q g σ x n := by
  intro e r q g
  rw [facilityLocationLearningObj_def, abstractObj_def, abstractNonlinearObj_def]
  have hint : ∀ j : Fin k,
      ∫ ξ, recourseMaxAffine m (fun i ↦ c i j) (c0 j) (fun i ↦ D i j) x ξ
        ∂gaussianReal (μ j) ⟨(h j (n j) (σ j)) ^ 2, sq_nonneg _⟩ =
      recourseIntercept m (fun i ↦ c i j) (c0 j) (fun i ↦ D i j) x 0 + c0 j * μ j +
        abstractNonlinearTerm (h j) (q j) (g j) (σ j) x (n j) := by
    intro j
    rw [abstractNonlinearTerm_def]
    exact integral_recourseMaxAffine_gaussianReal (hh j) (hc_anti j) (hc j) (hDx j)
  simp_rw [hint, Finset.sum_add_distrib]
  have hr := inner_withLp_add_sum u c c0 D x
  dsimp only [e, r]
  linarith

/-- Reformulation of the per-customer sorted two-stage expected recourse objective as
`abstractObj e d r h q g σ x n`, for arbitrary sorting permutations `π j : Equiv.Perm (Fin m)`
making `fun i ↦ c (π j i) j` antitone. -/
theorem facilityLocationLearningObj_perm_eq_abstractObj {m k : ℕ}
    (u : EuclideanSpace ℝ (Fin m)) (d : Fin k → ℝ)
    (c : Fin m → Fin k → ℝ) (c0 : Fin k → ℝ) (D : Fin m → Fin k → ℝ)
    (μ : Fin k → ℝ) (h : Fin k → ℝ → ℝ → ℝ) (σ : Fin k → ℝ)
    (π : Fin k → Equiv.Perm (Fin m))
    {x : EuclideanSpace ℝ (Fin m)} {n : EuclideanSpace ℝ (Fin k)}
    (hh : ∀ j, 0 < h j (n j) (σ j))
    (hc_anti : ∀ j, Antitone (fun i ↦ c (π j i) j))
    (hc : ∀ j i, 0 ≤ c i j ∧ c i j < c0 j) (hDx : ∀ j i, 0 ≤ D i j * x i) :
    let e : ℝ := ∑ j : Fin k, c0 j * μ j
    let r : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i ↦ u i + ∑ j : Fin k, D i j * (c i j - c0 j))
    let q : Fin k → Fin m → ℝ := fun j i ↦
      cExt (c0 j) (fun t ↦ c (π j t) j) i.castSucc - c (π j i) j
    let g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ := fun j i y ↦
      recourseThreshold m (fun t ↦ D (π j t) j)
        (WithLp.toLp 2 (fun t ↦ y (π j t))) i.castSucc - μ j
    inner ℝ u x + (∑ j : Fin k, d j * n j) +
      ∑ j : Fin k, ∫ ξ, recourseMaxAffine m (fun i ↦ c (π j i) j) (c0 j)
        (fun i ↦ D (π j i) j) (WithLp.toLp 2 (fun i ↦ x (π j i))) ξ
        ∂gaussianReal (μ j) ⟨(h j (n j) (σ j)) ^ 2, sq_nonneg _⟩ =
      abstractObj e d r h q g σ x n := by
  intro e r q g
  rw [abstractObj_def, abstractNonlinearObj_def]
  have hint : ∀ j : Fin k,
      ∫ ξ, recourseMaxAffine m (fun i ↦ c (π j i) j) (c0 j)
        (fun i ↦ D (π j i) j) (WithLp.toLp 2 (fun i ↦ x (π j i))) ξ
        ∂gaussianReal (μ j) ⟨(h j (n j) (σ j)) ^ 2, sq_nonneg _⟩ =
      recourseIntercept m (fun i ↦ c i j) (c0 j) (fun i ↦ D i j) x 0 + c0 j * μ j +
        abstractNonlinearTerm (h j) (q j) (g j) (σ j) x (n j) := by
    intro j
    have hraw := integral_recourseMaxAffine_gaussianReal
      (c := fun i ↦ c (π j i) j) (D := fun i ↦ D (π j i) j)
      (x := WithLp.toLp 2 (fun i ↦ x (π j i))) (μ := μ j)
      (hh j) (hc_anti j) (fun i ↦ hc j (π j i)) (fun i ↦ hDx j (π j i))
    have hinter : recourseIntercept m (fun i ↦ c (π j i) j) (c0 j) (fun i ↦ D (π j i) j)
        (WithLp.toLp 2 (fun i ↦ x (π j i))) 0 =
        recourseIntercept m (fun i ↦ c i j) (c0 j) (fun i ↦ D i j) x 0 := by
      simp only [recourseIntercept_def, cExt_zero, Fin.val_zero, Nat.zero_le, ↓reduceIte]
      exact Equiv.sum_comp (π j) (fun i ↦ D i j * (c i j - c0 j) * x i)
    rw [hinter] at hraw
    simpa [abstractNonlinearTerm_def, q, g] using hraw
  simp_rw [hint, Finset.sum_add_distrib]
  have hr := inner_withLp_add_sum u c c0 D x
  dsimp only [e, r]
  linarith

/-- For fixed capacities `D`, threshold index `k`, and mean demand `μ`, the shifted threshold
map `y ↦ recourseThreshold m D y k - μ` is affine on `EuclideanSpace ℝ (Fin m)`. -/
theorem isAffine_recourseThreshold_sub {m : ℕ} (D : Fin m → ℝ) (k : Fin (m + 1)) (μ : ℝ) :
    ∃ f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ,
      ∀ y : EuclideanSpace ℝ (Fin m), recourseThreshold m D y k - μ = f y := by
  let w : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun t : Fin m ↦ if k.1 ≤ t.1 then D t else 0)
  refine ⟨⟨fun y ↦ inner ℝ w y - μ, (innerSL ℝ w).toLinearMap, fun p v ↦ ?_⟩, fun y ↦ ?_⟩
  · simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_add_right]
    ring
  · simp only [AffineMap.coe_mk, recourseThreshold_def, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, w]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : k.1 ≤ t.1
    · simp only [h, ↓reduceIte]
      ring
    · simp only [h, ↓reduceIte, mul_zero]

/-- Permuted variant of `isAffine_recourseThreshold_sub`: for any sorting permutation `π`,
`y ↦ recourseThreshold m (D ∘ π) (WithLp.toLp 2 (fun t ↦ y (π t))) k - μ` is affine on
`EuclideanSpace ℝ (Fin m)`. -/
theorem isAffine_recourseThreshold_sub_perm {m : ℕ} (D : Fin m → ℝ) (π : Equiv.Perm (Fin m))
    (k : Fin (m + 1)) (μ : ℝ) :
    ∃ f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ,
      ∀ y : EuclideanSpace ℝ (Fin m),
        recourseThreshold m (D ∘ π) (WithLp.toLp 2 (fun t ↦ y (π t))) k - μ = f y := by
  let w : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun s : Fin m ↦ if k.1 ≤ (π.symm s).1 then D s else 0)
  refine ⟨⟨fun y ↦ inner ℝ w y - μ, (innerSL ℝ w).toLinearMap, fun p v ↦ ?_⟩, fun y ↦ ?_⟩
  · simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_add_right]
    ring
  · simp only [AffineMap.coe_mk, recourseThreshold_def, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, w]
    congr 1
    rw [← Equiv.sum_comp π (fun s ↦ y s * if k.1 ≤ (π.symm s).1 then D s else 0)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    by_cases h : k.1 ≤ t.1
    · simp only [h, ↓reduceIte]
      ring
    · simp only [h, ↓reduceIte, mul_zero]

/-! ### Propositions 2 and 3: Blockwise Convexity in `x` and Strict Convexity in `n` -/

/-- For fixed sampling effort `n`, `abstractObj e d r h q g σ · n` is convex on
`EuclideanSpace ℝ (Fin m)` whenever `∀ j, 0 < h j (n j) (σ j)`, `∀ j i, 0 ≤ q j i`, and each
`g j i` is affine on `EuclideanSpace ℝ (Fin m)`. -/
theorem convexOn_abstractObj_x {m k : ℕ} (e : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (n : EuclideanSpace ℝ (Fin k))
    (hh : ∀ j, 0 < h j (n j) (σ j)) (hq : ∀ j i, 0 ≤ q j i)
    (hg : ∀ j i, ∃ f : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ, ∀ x, g j i x = f x) :
    ConvexOn ℝ Set.univ (fun x ↦ abstractObj e d r h q g σ x n) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [abstractObj_def, abstractNonlinearObj_def, abstractNonlinearTerm_def, smul_eq_mul]
  have hlin : inner ℝ r (a • x + b • y) = a * inner ℝ r x + b * inner ℝ r y := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hconst : e + ∑ j : Fin k, d j * n j =
      a * (e + ∑ j : Fin k, d j * n j) + b * (e + ∑ j : Fin k, d j * n j) := by
    linear_combination (e + ∑ j : Fin k, d j * n j) * hab.symm
  have hnonlin : ∑ j : Fin k, h j (n j) (σ j) *
        ∑ i : Fin m, q j i * normalLoss (g j i (a • x + b • y) / h j (n j) (σ j)) ≤
      a * (∑ j : Fin k, h j (n j) (σ j) *
          ∑ i : Fin m, q j i * normalLoss (g j i x / h j (n j) (σ j))) +
        b * (∑ j : Fin k, h j (n j) (σ j) *
          ∑ i : Fin m, q j i * normalLoss (g j i y / h j (n j) (σ j))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_pos : 0 ≤ h j (n j) (σ j) := (hh j).le
    have hsum_i : ∑ i : Fin m, q j i * normalLoss (g j i (a • x + b • y) / h j (n j) (σ j)) ≤
        a * (∑ i : Fin m, q j i * normalLoss (g j i x / h j (n j) (σ j))) +
          b * (∑ i : Fin m, q j i * normalLoss (g j i y / h j (n j) (σ j))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨f, hf⟩ := hg j i
      have harg : g j i (a • x + b • y) / h j (n j) (σ j) =
          a • (g j i x / h j (n j) (σ j)) + b • (g j i y / h j (n j) (σ j)) := by
        rw [hf, hf, hf, Convex.combo_affine_apply hab]
        simp only [smul_eq_mul]
        ring
      have hconv := convexOn_normalLoss.2 (Set.mem_univ (g j i x / h j (n j) (σ j)))
        (Set.mem_univ (g j i y / h j (n j) (σ j))) ha hb hab
      rw [← harg] at hconv
      simp only [smul_eq_mul] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (hq j i)
      linarith
    have hmul_j := mul_le_mul_of_nonneg_left hsum_i hj_pos
    linarith
  linarith

private lemma persp_strictMonoOn_and_convexOn (a : ℝ) :
    StrictMonoOn (fun t : ℝ ↦ t * normalLoss (a / t)) (Set.Ioi 0) ∧
      ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t * normalLoss (a / t)) := by
  let φ : ℝ → ℝ := fun t ↦ t * normalLoss (a / t)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (gaussianPDFReal 0 1 (a / t)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hdiv : HasDerivAt (fun s : ℝ ↦ a / s) (-a / t ^ 2) t := by
      have hinv := ((hasDerivAt_id t).inv ht0).const_mul a
      convert hinv using 1
      · ext s; simp [div_eq_mul_inv]
      · simp only [id_eq]; ring
    have hcomp : HasDerivAt (fun s : ℝ ↦ normalLoss (a / s))
        (cdf (gaussianReal 0 1) (a / t) * (-a / t ^ 2)) t :=
      (hasDerivAt_normalLoss (a / t)).comp t hdiv
    have hmul : HasDerivAt φ (gaussianPDFReal 0 1 (a / t)) t := by
      refine ((hasDerivAt_id' t).mul hcomp).congr_deriv ?_
      have heq : 1 * normalLoss (a / t) + t * (cdf (gaussianReal 0 1) (a / t) * (-a / t ^ 2)) =
          normalLoss (a / t) - (a / t) * cdf (gaussianReal 0 1) (a / t) := by
        field_simp [ht0]
        ring
      exact heq.trans (normalLoss_sub_mul_cdf (a / t))
    exact hmul
  have hcont : ContinuousOn φ (Set.Ioi 0) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn φ (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    rw [(hderiv t ht).deriv]
    exact gaussianPDFReal_pos 0 1 (a / t) one_ne_zero
  have hconv : ConvexOn ℝ (Set.Ioi 0) φ := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0) hcont ?_ ?_
    · rw [interior_Ioi]
      exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t₁ ht₁ t₂ ht₂ hle
      rw [(hderiv t₁ ht₁).deriv, (hderiv t₂ ht₂).deriv]
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        TauCeti.Probability.gaussianPDFReal_zero_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq : (a / t₂) ^ 2 ≤ (a / t₁) ^ 2 := by
        rw [div_pow, div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg a) (pow_pos ht₁ 2)
          (pow_le_pow_left₀ ht₁.le hle 2)
      linarith
  exact ⟨hmono, hconv⟩

private lemma strictConvexOn_persp_learningStdDev {h : ℝ → ℝ → ℝ} {σ a : ℝ}
    (hh : IsLearningStdDev h) (hσ : 0 < σ) :
    StrictConvexOn ℝ (Set.Ici 0) (fun n ↦ h n σ * normalLoss (a / h n σ)) := by
  rw [isLearningStdDev_def] at hh
  rcases hh with ⟨hpos, hstrict, _⟩
  obtain ⟨hmono_p, hconv_p⟩ := persp_strictMonoOn_and_convexOn a
  refine ⟨convex_Ici 0, fun n₁ hn₁ n₂ hn₂ hne u v hu hv huv ↦ ?_⟩
  have hh₁ : 0 < h n₁ σ := hpos σ hσ n₁ hn₁
  have hh₂ : 0 < h n₂ σ := hpos σ hσ n₂ hn₂
  have hh_comb : 0 < h (u • n₁ + v • n₂) σ :=
    hpos σ hσ (u • n₁ + v • n₂) ((convex_Ici (0 : ℝ)) hn₁ hn₂ hu.le hv.le huv)
  have hlt_h : h (u • n₁ + v • n₂) σ < u • h n₁ σ + v • h n₂ σ :=
    (hstrict σ hσ).2 hn₁ hn₂ hne hu hv huv
  have hmem_comb : u • h n₁ σ + v • h n₂ σ ∈ Set.Ioi (0 : ℝ) := by
    rw [mem_Ioi]
    simp only [smul_eq_mul]
    positivity
  have hlt_p := hmono_p hh_comb hmem_comb hlt_h
  have hle_p := hconv_p.2 hh₁ hh₂ hu.le hv.le huv
  exact hlt_p.trans_le hle_p

/-- For fixed facility locations `x`, `abstractObj e d r h q g σ x` is strictly convex on the
nonnegative orthant `{n | ∀ j, 0 ≤ n j}` when `[Nonempty (Fin m)]`, each `h j` satisfies
`IsLearningStdDev`, `0 < σ j`, and `0 < q j i`. -/
theorem strictConvexOn_abstractObj_n {m k : ℕ} [Nonempty (Fin m)] (e : ℝ) (d : Fin k → ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (h : Fin k → ℝ → ℝ → ℝ) (q : Fin k → Fin m → ℝ)
    (g : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin m))
    (hh : ∀ j, IsLearningStdDev (h j)) (hσ : ∀ j, 0 < σ j) (hq : ∀ j i, 0 < q j i) :
    StrictConvexOn ℝ {n : EuclideanSpace ℝ (Fin k) | ∀ j, 0 ≤ n j}
      (fun n ↦ abstractObj e d r h q g σ x n) := by
  have hconv_set : Convex ℝ {n : EuclideanSpace ℝ (Fin k) | ∀ j, 0 ≤ n j} := by
    intro n₁ hn₁ n₂ hn₂ a b ha hb _ j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hn₁ j)) (mul_nonneg hb (hn₂ j))
  refine ⟨hconv_set, fun n₁ hn₁ n₂ hn₂ hne a b ha hb hab ↦ ?_⟩
  have hcoord : ∃ j₀ : Fin k, n₁ j₀ ≠ n₂ j₀ := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext j
    exact hcon j
  obtain ⟨j₀, hj₀⟩ := hcoord
  have hterm_strict : ∀ j : Fin k,
      StrictConvexOn ℝ (Set.Ici 0) (fun t ↦ abstractNonlinearTerm (h j) (q j) (g j) (σ j) x t) := by
    intro j
    refine ⟨convex_Ici 0, fun t₁ ht₁ t₂ ht₂ hne_t u v hu hv huv ↦ ?_⟩
    simp only [abstractNonlinearTerm_def, Finset.mul_sum]
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    have hsc := (strictConvexOn_persp_learningStdDev (a := g j i x) (hh j) (hσ j)).2
      ht₁ ht₂ hne_t hu hv huv
    simp only [smul_eq_mul] at hsc
    have hmul := mul_lt_mul_of_pos_left hsc (hq j i)
    linarith
  simp only [abstractObj_def, abstractNonlinearObj_def, smul_eq_mul]
  have haff : e + (∑ j : Fin k, d j * (a • n₁ + b • n₂) j) + inner ℝ r x =
      a * (e + (∑ j : Fin k, d j * n₁ j) + inner ℝ r x) +
        b * (e + (∑ j : Fin k, d j * n₂ j) + inner ℝ r x) := by
    have hc : e + inner ℝ r x = a * (e + inner ℝ r x) + b * (e + inner ℝ r x) := by
      linear_combination (e + inner ℝ r x) * hab.symm
    have hsum_d : ∑ j : Fin k, d j * (a • n₁ + b • n₂) j =
        a * (∑ j : Fin k, d j * n₁ j) + b * (∑ j : Fin k, d j * n₂ j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    linarith
  have hnonlin : ∑ j : Fin k,
        abstractNonlinearTerm (h j) (q j) (g j) (σ j) x ((a • n₁ + b • n₂) j) <
      a * (∑ j : Fin k, abstractNonlinearTerm (h j) (q j) (g j) (σ j) x (n₁ j)) +
        b * (∑ j : Fin k, abstractNonlinearTerm (h j) (q j) (g j) (σ j) x (n₂ j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact (hterm_strict j).convexOn.2 (hn₁ j) (hn₂ j) ha.le hb.le hab
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact (hterm_strict j₀).2 (hn₁ j₀) (hn₂ j₀) hj₀ ha hb hab
  linarith

end Papers.arxiv_2609_37489
