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

public import Papers.arxiv_2609_37489.Recourse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Customer Subproblem Structure, Local Growth, and Partial Derivative Signs

Formalization of the univariate customer subproblem structural lemmas (`lem:char-g`,
`lem:min-g`, `cor:min-g`, and `lem:g-signs`) from Section 4 of Abtahi, Rahimian, and Khademi,
*A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning*
(`arXiv:2609.37489v1`).

## Main declarations

- `Papers.arxiv_2609_37489.customerSumA`, `Papers.arxiv_2609_37489.customerSumB`,
  `Papers.arxiv_2609_37489.criticalSamplingCost`: univariate subproblem aggregates `A(n; σ)`,
  `B(n; σ)`, and threshold sampling cost `d₀ = -h'(0) A(0)`.
- `Papers.arxiv_2609_37489.hasDerivWithinAt_customerSubproblemObj`,
  `Papers.arxiv_2609_37489.deriv_customerSubproblemObj_of_pos`,
  `Papers.arxiv_2609_37489.hasDerivAt_deriv_customerSubproblemObj`: first and second derivative
  formulas for `customerSubproblemObj`.
- `Papers.arxiv_2609_37489.criticalSamplingCost_pos`,
  `Papers.arxiv_2609_37489.subproblem_strictConvexOn_and_strictMonoOn_derivWithin`,
  `Papers.arxiv_2609_37489.subproblem_strictMonoOn_iff`,
  `Papers.arxiv_2609_37489.subproblem_existsUnique_root_iff`,
  `Papers.arxiv_2609_37489.subproblem_anti_and_mono_at_root`,
  `Papers.arxiv_2609_37489.lem_char_g_nonpos_d_counterexample`: Lemma 1 (`lem:char-g`) and
  genuine-carrier counterexample for `d ≤ 0`.
- `Papers.arxiv_2609_37489.subproblem_zero_uniqueMin_iff`,
  `Papers.arxiv_2609_37489.subproblem_root_uniqueMin_iff`: Lemma 2 (`lem:min-g`).
- `Papers.arxiv_2609_37489.subproblem_zero_min_linearGrowth`,
  `Papers.arxiv_2609_37489.subproblem_root_min_quadraticGrowth`,
  `Papers.arxiv_2609_37489.cor_min_g_boundary_d0_counterexample`,
  `Papers.arxiv_2609_37489.flatLearningStdDev`,
  `Papers.arxiv_2609_37489.isLearningStdDev_flatLearningStdDev`,
  `Papers.arxiv_2609_37489.contDiff_flatLearningStdDev`,
  `Papers.arxiv_2609_37489.cor_min_g_flat_curvature_counterexample`: Corollary 1 (`cor:min-g`),
  boundary counterexample at `d = d₀`, and flat-curvature `C^∞` counterexample at `n* = 1`.
- `Papers.arxiv_2609_37489.hasDerivAt_customerSubproblemObj_sigma`,
  `Papers.arxiv_2609_37489.deriv_customerSubproblemObj_sigma_pos`,
  `Papers.arxiv_2609_37489.hasDerivWithinAt_derivSigma_n`,
  `Papers.arxiv_2609_37489.derivWithin_derivSigma_n_neg`: Lemma 3 (`lem:g-signs`).

## Source correspondence

- `lem:char-g`: `criticalSamplingCost_pos`,
  `subproblem_strictConvexOn_and_strictMonoOn_derivWithin`, `subproblem_strictMonoOn_iff`,
  `subproblem_existsUnique_root_iff`, `subproblem_anti_and_mono_at_root`,
  `lem_char_g_nonpos_d_counterexample`.
- `lem:min-g`: `subproblem_zero_uniqueMin_iff`, `subproblem_root_uniqueMin_iff`.
- `cor:min-g`: `subproblem_zero_min_linearGrowth`, `subproblem_root_min_quadraticGrowth`,
  `cor_min_g_boundary_d0_counterexample`, `cor_min_g_flat_curvature_counterexample`.
- `lem:g-signs`: `hasDerivAt_customerSubproblemObj_sigma`,
  `deriv_customerSubproblemObj_sigma_pos`, `hasDerivWithinAt_derivSigma_n`,
  `derivWithin_derivSigma_n_neg`.

## Formalization Notes

- `lem:char-g` part (iii) characterizes a unique root `n_{min} ∈ (0, ∞)` of `φ'` by `d < d₀`,
  omitting `0 < d`; for `d ≤ 0`, `φ' < 0` on `[0, ∞)` (`lem_char_g_nonpos_d_counterexample`),
  while the sharp condition is `0 < d ∧ d < d₀` (`subproblem_existsUnique_root_iff`).
- `cor:min-g` asserts `φ'(0) > 0` and local linear growth around `n* = 0`; when `d = d₀`, `n* = 0`
  is still the unique global minimizer on `[0, ∞)` (`lem:min-g` part (i)), yet `φ'(0) = 0` and
  local linear growth fails (`cor_min_g_boundary_d0_counterexample`). Local linear growth holds
  iff `d > d₀` (`subproblem_zero_min_linearGrowth`). Likewise, for `n* = n_{min} > 0`,
  `φ''(n_{min}) > 0` and local quadratic growth require `C²` smoothness together with
  `h''(n_{min}) > 0` or `∃ i, g_i ≠ 0` (`subproblem_root_min_quadraticGrowth`), failing even for
  the `C^∞` `IsLearningStdDev` witness `flatLearningStdDev` with `g = 0` at `n_{min} = 1`
  (`cor_min_g_flat_curvature_counterexample`).
- In the proof of `lem:g-signs`, the cross-derivative term is written with `g_i(x)` and a
  redundant `g_i(x) ≥ 0` assumption rather than `g_i(x)^2`; using `g_i(x)^2 ≥ 0`, the statement
  of `lem:g-signs` holds without restricting the sign of `g_i(x)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2609_37489

/-! ### Univariate Aggregates and Derivative Formulas -/

/-- Auxiliary sum `A(n; σ) = ∑ i, q i * φ(g i / h n σ)` appearing in `∂φ/∂n` and `∂φ/∂σ`. -/
@[expose] noncomputable def customerSumA {m : ℕ} (h : ℝ → ℝ → ℝ) (q : Fin m → ℝ)
    (g : Fin m → ℝ) (σ n : ℝ) : ℝ :=
  ∑ i : Fin m, q i * gaussianPDFReal 0 1 (g i / h n σ)

/-- Definitional unfolding of `customerSumA`. -/
theorem customerSumA_def {m : ℕ} (h : ℝ → ℝ → ℝ) (q : Fin m → ℝ) (g : Fin m → ℝ) (σ n : ℝ) :
    customerSumA h q g σ n = ∑ i : Fin m, q i * gaussianPDFReal 0 1 (g i / h n σ) := rfl

/-- Auxiliary sum `B(n; σ) = ∑ i, q i * (g i / h n σ)^2 * φ(g i / h n σ)` in `∂²φ/∂n²` and
`∂²φ/(∂n ∂σ)`. -/
@[expose] noncomputable def customerSumB {m : ℕ} (h : ℝ → ℝ → ℝ) (q : Fin m → ℝ)
    (g : Fin m → ℝ) (σ n : ℝ) : ℝ :=
  ∑ i : Fin m, q i * (g i / h n σ) ^ 2 * gaussianPDFReal 0 1 (g i / h n σ)

/-- Definitional unfolding of `customerSumB`. -/
theorem customerSumB_def {m : ℕ} (h : ℝ → ℝ → ℝ) (q : Fin m → ℝ) (g : Fin m → ℝ) (σ n : ℝ) :
    customerSumB h q g σ n =
      ∑ i : Fin m, q i * (g i / h n σ) ^ 2 * gaussianPDFReal 0 1 (g i / h n σ) := rfl

/-- Threshold sampling cost `d₀ = -(∂⁺h/∂n)(0; σ) * A(0; σ)` separating `n* = 0` from interior
solutions `n* > 0`. -/
@[expose] noncomputable def criticalSamplingCost {m : ℕ} (h : ℝ → ℝ → ℝ) (q : Fin m → ℝ)
    (g : Fin m → ℝ) (σ : ℝ) : ℝ :=
  -derivWithin (fun t ↦ h t σ) (Set.Ici 0) 0 * customerSumA h q g σ 0

/-- Definitional unfolding of `criticalSamplingCost`. -/
theorem criticalSamplingCost_def {m : ℕ} (h : ℝ → ℝ → ℝ) (q : Fin m → ℝ) (g : Fin m → ℝ)
    (σ : ℝ) :
    criticalSamplingCost h q g σ =
      -derivWithin (fun t ↦ h t σ) (Set.Ici 0) 0 * customerSumA h q g σ 0 := rfl

/-- Strict positivity of `customerSumA` when `[Nonempty (Fin m)]` and `0 < q i`. -/
theorem customerSumA_pos {m : ℕ} [Nonempty (Fin m)] (h : ℝ → ℝ → ℝ) {q : Fin m → ℝ}
    (hq : ∀ i, 0 < q i) (g : Fin m → ℝ) (σ n : ℝ) :
    0 < customerSumA h q g σ n := by
  rw [customerSumA_def]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hq i) (gaussianPDFReal_pos 0 1 _ one_ne_zero))
    Finset.univ_nonempty

/-- Nonnegativity of `customerSumB` when `0 ≤ q i`. -/
theorem customerSumB_nonneg {m : ℕ} (h : ℝ → ℝ → ℝ) {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i)
    (g : Fin m → ℝ) (σ n : ℝ) :
    0 ≤ customerSumB h q g σ n := by
  rw [customerSumB_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (hq i) (sq_nonneg _)) (gaussianPDFReal_nonneg 0 1 _)

/-- Strict positivity of `customerSumB` when `∀ i, 0 < q i`, `0 < h n σ`, and `∃ i, g i ≠ 0`. -/
theorem customerSumB_pos {m : ℕ} {h : ℝ → ℝ → ℝ} {q : Fin m → ℝ} {g : Fin m → ℝ} {σ n : ℝ}
    (hq : ∀ i, 0 < q i) (hh : 0 < h n σ) (hg : ∃ i, g i ≠ 0) :
    0 < customerSumB h q g σ n := by
  rw [customerSumB_def]
  obtain ⟨i₀, hi₀⟩ := hg
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact mul_nonneg (mul_nonneg (hq i).le (sq_nonneg _)) (gaussianPDFReal_nonneg 0 1 _)
  · exact mul_pos (mul_pos (hq i₀) (sq_pos_of_ne_zero (div_ne_zero hi₀ hh.ne')))
      (gaussianPDFReal_pos 0 1 _ one_ne_zero)

private lemma hasDerivWithinAt_learningStdDev {h : ℝ → ℝ → ℝ} {σ n : ℝ}
    (hh : IsLearningStdDev h) (hσ : 0 < σ) (hn : 0 ≤ n) :
    HasDerivWithinAt (fun t ↦ h t σ) (derivWithin (fun t ↦ h t σ) (Set.Ici 0) n)
      (Set.Ici 0) n :=
  ((hh.2.2.2.1 σ hσ).contDiffWithinAt hn).differentiableWithinAt one_ne_zero |>.hasDerivWithinAt

private lemma hasDerivAt_learningStdDev_of_pos {h : ℝ → ℝ → ℝ} {σ n : ℝ}
    (hh : IsLearningStdDev h) (hσ : 0 < σ) (hn : 0 < n) :
    HasDerivAt (fun t ↦ h t σ) (derivWithin (fun t ↦ h t σ) (Set.Ici 0) n) n :=
  (hasDerivWithinAt_learningStdDev hh hσ hn.le).hasDerivAt (Ici_mem_nhds hn)

private lemma continuousOn_derivWithin_learningStdDev {h : ℝ → ℝ → ℝ} {σ : ℝ}
    (hh : IsLearningStdDev h) (hσ : 0 < σ) :
    ContinuousOn (derivWithin (fun t ↦ h t σ) (Set.Ici 0)) (Set.Ici 0) :=
  (hh.2.2.2.1 σ hσ).continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl

private lemma strictMonoOn_derivWithin_learningStdDev {h : ℝ → ℝ → ℝ} {σ : ℝ}
    (hh : IsLearningStdDev h) (hσ : 0 < σ) :
    StrictMonoOn (derivWithin (fun t ↦ h t σ) (Set.Ici 0)) (Set.Ici 0) :=
  (hh.2.1 σ hσ).strictMonoOn_derivWithin fun _ ht ↦
    ((hh.2.2.2.1 σ hσ).contDiffWithinAt ht).differentiableWithinAt one_ne_zero

private lemma derivWithin_learningStdDev_neg {h : ℝ → ℝ → ℝ} {σ n : ℝ}
    (hh : IsLearningStdDev h) (hσ : 0 < σ) (hn : 0 ≤ n) :
    derivWithin (fun t ↦ h t σ) (Set.Ici 0) n < 0 := by
  have hle : ∀ m ≥ (0 : ℝ), derivWithin (fun t ↦ h t σ) (Set.Ici 0) m ≤ 0 := fun m hm ↦ by
    have hwithin := hasDerivWithinAt_learningStdDev hh hσ hm
    have hanti := hh.2.2.1 σ hσ
    have htend : Tendsto (fun t ↦ slope (fun s ↦ h s σ) m t) (𝓝[>] m)
        (𝓝 (derivWithin (fun t ↦ h t σ) (Set.Ici 0) m)) :=
      (hasDerivWithinAt_iff_tendsto_slope.1 hwithin).mono_left
        (nhdsWithin_mono m fun x hx ↦ show (x ∈ Set.Ici (0 : ℝ) ∧ x ≠ m) from
          ⟨hm.trans (le_of_lt hx), ne_of_gt hx⟩)
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : m < t)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hanti hm (hm.trans ht.le) ht.le))
      (sub_pos.2 ht).le
  by_contra! hnonneg
  have hmem : n + 1 ∈ Set.Ici (0 : ℝ) := by change (0 : ℝ) ≤ n + 1; linarith
  have hlt := strictMonoOn_derivWithin_learningStdDev hh hσ hn hmem (by linarith)
  linarith [hle (n + 1) (by linarith)]

private lemma tendsto_derivWithin_learningStdDev_atTop {h : ℝ → ℝ → ℝ} {σ : ℝ}
    (hh : IsLearningStdDev h) (hσ : 0 < σ) :
    Tendsto (derivWithin (fun t ↦ h t σ) (Set.Ici 0)) atTop (𝓝 0) := by
  have hneg := fun n (hn : 0 ≤ n) ↦ derivWithin_learningStdDev_neg hh hσ hn
  have hmono := strictMonoOn_derivWithin_learningStdDev hh hσ
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hfail
  have hle : ∀ n ≥ (0 : ℝ), derivWithin (fun t ↦ h t σ) (Set.Ici 0) n ≤ -ε := by
    intro n hn
    obtain ⟨m, hm_ge, hm⟩ := hfail (max n 0)
    have hm_nonneg : 0 ≤ m := (le_max_right n 0).trans hm_ge
    rw [Real.dist_eq, sub_zero, abs_of_neg (hneg m hm_nonneg)] at hm
    rcases eq_or_lt_of_le ((le_max_left n 0).trans hm_ge) with rfl | hlt
    · linarith
    · exact (hmono hn hm_nonneg hlt).le.trans (by linarith)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, 0 < N ∧ h 0 σ / ε < N :=
    ⟨max 1 (h 0 σ / ε + 1), by positivity, (lt_add_one _).trans_le (le_max_right _ _)⟩
  have hcont : ContinuousOn (fun t ↦ h t σ) (Set.Icc 0 N) :=
    ((hh.2.2.2.1 σ hσ).continuousOn).mono Set.Icc_subset_Ici_self
  have hderiv : ∀ t ∈ Set.Ioo 0 N,
      HasDerivAt (fun s ↦ h s σ) (derivWithin (fun s ↦ h s σ) (Set.Ici 0) t) t := fun t ht ↦
    hasDerivAt_learningStdDev_of_pos hh hσ ht.1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ h t σ)
    (derivWithin (fun t ↦ h t σ) (Set.Ici 0)) hN.1 hcont hderiv
  have hmul : h N σ - h 0 σ = derivWithin (fun t ↦ h t σ) (Set.Ici 0) c * N := by
    rw [hslope, sub_zero, div_mul_cancel₀ _ hN.1.ne']
  have hle_c := hle c hc.1.le
  have hposN : 0 < h N σ := hh.1 σ hσ N hN.1.le
  nlinarith [mul_lt_mul_of_pos_left hN.2 hε, div_mul_cancel₀ (h 0 σ) hε.ne']

/-- Right/interior derivative formula for `customerSubproblemObj` on `[0, ∞)`:
`φ'(n) = d + (∂⁺h/∂n)(n; σ) * A(n; σ)`. -/
theorem hasDerivWithinAt_customerSubproblemObj {m : ℕ} (d : ℝ) {h : ℝ → ℝ → ℝ} (q : Fin m → ℝ)
    (g : Fin m → ℝ) {σ n : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ) (hn : 0 ≤ n) :
    HasDerivWithinAt (customerSubproblemObj d h q g σ)
      (d + derivWithin (fun t ↦ h t σ) (Set.Ici 0) n * customerSumA h q g σ n)
      (Set.Ici 0) n := by
  have hhd := hasDerivWithinAt_learningStdDev hh hσ hn
  have hne : h n σ ≠ 0 := (hh.1 σ hσ n hn).ne'
  have hterm : ∀ i : Fin m, HasDerivWithinAt (fun t ↦ h t σ * normalLoss (g i / h t σ))
      (derivWithin (fun t ↦ h t σ) (Set.Ici 0) n * gaussianPDFReal 0 1 (g i / h n σ))
      (Set.Ici 0) n := fun i ↦ by
    have hdiv : HasDerivWithinAt (fun t ↦ g i / h t σ)
        (-(g i * derivWithin (fun t ↦ h t σ) (Set.Ici 0) n) / (h n σ) ^ 2) (Set.Ici 0) n :=
      ((hasDerivWithinAt_const n (Set.Ici 0) (g i)).div hhd hne).congr_deriv (by ring)
    have hcomp0 := (hasDerivAt_normalLoss (g i / h n σ)).comp_hasDerivWithinAt n hdiv
    have hcomp : HasDerivWithinAt (fun t ↦ normalLoss (g i / h t σ))
        (cdf (gaussianReal 0 1) (g i / h n σ) *
          (-(g i * derivWithin (fun t ↦ h t σ) (Set.Ici 0) n) / (h n σ) ^ 2))
        (Set.Ici 0) n := by
      simpa only [Function.comp_def] using hcomp0
    refine (hhd.mul hcomp).congr_deriv ?_
    have hpsi := normalLoss_sub_mul_cdf (g i / h n σ)
    calc derivWithin (fun t ↦ h t σ) (Set.Ici 0) n * normalLoss (g i / h n σ) +
          h n σ * (cdf (gaussianReal 0 1) (g i / h n σ) *
            (-(g i * derivWithin (fun t ↦ h t σ) (Set.Ici 0) n) / (h n σ) ^ 2))
        = derivWithin (fun t ↦ h t σ) (Set.Ici 0) n *
            (normalLoss (g i / h n σ) -
              g i / h n σ * cdf (gaussianReal 0 1) (g i / h n σ)) := by
          field_simp [hne]; ring
      _ = derivWithin (fun t ↦ h t σ) (Set.Ici 0) n *
            gaussianPDFReal 0 1 (g i / h n σ) := by rw [hpsi]
  have hsum : HasDerivWithinAt (fun t ↦ ∑ i : Fin m, q i * (h t σ * normalLoss (g i / h t σ)))
      (∑ i : Fin m, q i *
        (derivWithin (fun t ↦ h t σ) (Set.Ici 0) n * gaussianPDFReal 0 1 (g i / h n σ)))
      (Set.Ici 0) n :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (hterm i).const_mul (q i)
  have hd : HasDerivWithinAt (fun t ↦ d * t) d (Set.Ici 0) n := by
    simpa using (hasDerivWithinAt_id n (Set.Ici 0)).const_mul d
  have heq : (fun t ↦ d * t + ∑ i : Fin m, q i * (h t σ * normalLoss (g i / h t σ))) =
      customerSubproblemObj d h q g σ := by
    ext t
    simp only [customerSubproblemObj_def, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [← heq]
  refine (hd.add hsum).congr_deriv ?_
  rw [customerSumA_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Interior derivative formula `deriv (customerSubproblemObj d h q g σ) n` for `0 < n`. -/
theorem deriv_customerSubproblemObj_of_pos {m : ℕ} (d : ℝ) {h : ℝ → ℝ → ℝ} (q : Fin m → ℝ)
    (g : Fin m → ℝ) {σ n : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ) (hn : 0 < n) :
    deriv (customerSubproblemObj d h q g σ) n =
      d + derivWithin (fun t ↦ h t σ) (Set.Ici 0) n * customerSumA h q g σ n :=
  ((hasDerivWithinAt_customerSubproblemObj d q g hh hσ hn.le).hasDerivAt (Ici_mem_nhds hn)).deriv

/-- Second-derivative formula for `customerSubproblemObj` at `n > 0` when `h(·; σ)` is twice
differentiable at `n`. -/
theorem hasDerivAt_deriv_customerSubproblemObj {m : ℕ} (d : ℝ) {h : ℝ → ℝ → ℝ} (q : Fin m → ℝ)
    (g : Fin m → ℝ) {σ n : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ) (hn : 0 < n)
    (hh2 : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ h s σ) t) n) :
    HasDerivAt (deriv (customerSubproblemObj d h q g σ))
      (deriv (fun t ↦ deriv (fun s ↦ h s σ) t) n * customerSumA h q g σ n +
        (deriv (fun s ↦ h s σ) n) ^ 2 / h n σ * customerSumB h q g σ n) n := by
  have hpos_h : 0 < h n σ := hh.1 σ hσ n hn.le
  have hne : h n σ ≠ 0 := hpos_h.ne'
  have hhd1 : HasDerivAt (fun t ↦ h t σ) (deriv (fun t ↦ h t σ) n) n := by
    have hw := hasDerivAt_learningStdDev_of_pos hh hσ hn
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hn)] at hw
  have hhd2 : HasDerivAt (fun t ↦ deriv (fun s ↦ h s σ) t)
      (deriv (fun t ↦ deriv (fun s ↦ h s σ) t) n) n := hh2.hasDerivAt
  have hA : HasDerivAt (fun t ↦ customerSumA h q g σ t)
      ((deriv (fun t ↦ h t σ) n / h n σ) * customerSumB h q g σ n) n := by
    have hterm : ∀ i : Fin m,
        HasDerivAt (fun t ↦ gaussianPDFReal 0 1 (g i / h t σ))
          (gaussianPDFReal 0 1 (g i / h n σ) * (g i / h n σ) ^ 2 *
            (deriv (fun t ↦ h t σ) n / h n σ)) n := fun i ↦ by
      have hdiv : HasDerivAt (fun t ↦ g i / h t σ)
          (-(g i * deriv (fun t ↦ h t σ) n) / (h n σ) ^ 2) n :=
        ((hasDerivAt_const n (g i)).div hhd1 hne).congr_deriv (by ring)
      have hpdf : HasDerivAt (gaussianPDFReal 0 1)
          (-(g i / h n σ) * gaussianPDFReal 0 1 (g i / h n σ)) (g i / h n σ) := by
        simpa [sub_zero, NNReal.coe_one, div_one] using
          TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (g i / h n σ)
      refine (hpdf.comp n hdiv).congr_deriv ?_
      field_simp [hne]
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦
      (hterm i).const_mul (q i)
    have heq : (fun t ↦ ∑ i : Fin m, q i * gaussianPDFReal 0 1 (g i / h t σ)) =
        fun t ↦ customerSumA h q g σ t := rfl
    rw [heq] at hsum
    refine hsum.congr_deriv ?_
    rw [customerSumB_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hprod : HasDerivAt (fun t ↦ d + deriv (fun s ↦ h s σ) t * customerSumA h q g σ t)
      (deriv (fun t ↦ deriv (fun s ↦ h s σ) t) n * customerSumA h q g σ n +
        (deriv (fun s ↦ h s σ) n) ^ 2 / h n σ * customerSumB h q g σ n) n := by
    refine ((hhd2.mul hA).const_add d).congr_deriv ?_
    field_simp [hne]
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hn] with t (ht : 0 < t)
  rw [deriv_customerSubproblemObj_of_pos d q g hh hσ ht,
    derivWithin_of_mem_nhds (Ici_mem_nhds ht)]

/-! ### Lemma 1 (`lem:char-g`), Lemma 2 (`lem:min-g`), and Corollary 1 (`cor:min-g`) -/

/-- Lemma 1 (`lem:char-g`), positivity of `d₀`: for `[Nonempty (Fin m)]`, `0 < q i`, `σ > 0`,
and `IsLearningStdDev h`, `0 < criticalSamplingCost h q g σ`. -/
theorem criticalSamplingCost_pos {m : ℕ} [Nonempty (Fin m)] (h : ℝ → ℝ → ℝ) {q : Fin m → ℝ}
    (hq : ∀ i, 0 < q i) (g : Fin m → ℝ) {σ : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ) :
    0 < criticalSamplingCost h q g σ := by
  rw [criticalSamplingCost_def]
  exact mul_pos (neg_pos.2 (derivWithin_learningStdDev_neg hh hσ le_rfl))
    (customerSumA_pos h hq g σ 0)

/-- Lemma 1 (`lem:char-g`) part (i): for `[Nonempty (Fin m)]`, `0 < q i`, `σ > 0`, and
`IsLearningStdDev h`, `customerSubproblemObj d h q g σ` is strictly convex on `[0, ∞)` and its
right derivative `derivWithin ... (Set.Ici 0)` is strictly increasing on `[0, ∞)`. -/
theorem subproblem_strictConvexOn_and_strictMonoOn_derivWithin {m : ℕ} [Nonempty (Fin m)]
    (d : ℝ) {h : ℝ → ℝ → ℝ} {q : Fin m → ℝ} (g : Fin m → ℝ) {σ : ℝ}
    (hh : IsLearningStdDev h) (hσ : 0 < σ) (hq : ∀ i, 0 < q i) :
    StrictConvexOn ℝ (Set.Ici 0) (customerSubproblemObj d h q g σ) ∧
      StrictMonoOn (derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0)) (Set.Ici 0) := by
  have hsc : StrictConvexOn ℝ (Set.Ici 0) (customerSubproblemObj d h q g σ) := by
    have hcomp := strictConvexOn_abstractObj_n (m := m) (k := 1) 0 (fun _ ↦ d) 0 (fun _ ↦ h)
      (fun _ ↦ q) (fun _ i _ ↦ g i) (fun _ ↦ σ) 0 (fun _ ↦ hh) (fun _ ↦ hσ) (fun _ ↦ hq)
    refine ⟨convex_Ici 0, fun n₁ hn₁ n₂ hn₂ hne a b ha hb hab ↦ ?_⟩
    let v₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ n₁)
    let v₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ n₂)
    have hvne : v₁ ≠ v₂ := fun heq ↦ hne (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq)
    have hv1 : v₁ ∈ {n : EuclideanSpace ℝ (Fin 1) | ∀ j, 0 ≤ n j} := fun _ ↦ by
      simpa [v₁] using hn₁
    have hv2 : v₂ ∈ {n : EuclideanSpace ℝ (Fin 1) | ∀ j, 0 ≤ n j} := fun _ ↦ by
      simpa [v₂] using hn₂
    have hlt := hcomp.2 hv1 hv2 hvne ha hb hab
    simpa [abstractObj_def, abstractNonlinearObj_def, abstractNonlinearTerm_def,
      customerSubproblemObj_def, v₁, v₂] using hlt
  have hdiff : DifferentiableOn ℝ (customerSubproblemObj d h q g σ) (Set.Ici 0) :=
    fun n hn ↦ (hasDerivWithinAt_customerSubproblemObj d q g hh hσ hn).differentiableWithinAt
  exact ⟨hsc, hsc.strictMonoOn_derivWithin hdiff⟩

private lemma tendsto_derivWithin_customerSubproblemObj_atTop {m : ℕ} (d : ℝ) {h : ℝ → ℝ → ℝ}
    {q : Fin m → ℝ} (g : Fin m → ℝ) {σ : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ)
    (hq : ∀ i, 0 ≤ q i) :
    Tendsto (derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0)) atTop (𝓝 d) := by
  have hlim_h' := tendsto_derivWithin_learningStdDev_atTop hh hσ
  have hC : ∀ n ≥ (0 : ℝ),
      |derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) n - d| ≤
        (∑ i : Fin m, q i) * |derivWithin (fun t ↦ h t σ) (Set.Ici 0) n| := by
    intro n hn
    have heq : derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) n =
        d + derivWithin (fun t ↦ h t σ) (Set.Ici 0) n * customerSumA h q g σ n :=
      (hasDerivWithinAt_customerSubproblemObj d q g hh hσ hn).derivWithin
        (uniqueDiffOn_Ici 0 n hn)
    rw [heq, add_sub_cancel_left, abs_mul]
    have hA_nonneg : 0 ≤ customerSumA h q g σ n := by
      rw [customerSumA_def]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq i) (gaussianPDFReal_nonneg 0 1 _)
    have hA_le : customerSumA h q g σ n ≤ ∑ i : Fin m, q i := by
      rw [customerSumA_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpdf_le : gaussianPDFReal 0 1 (g i / h n σ) ≤ 1 := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
        have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
        have hexp : Real.exp (-((g i / h n σ) ^ 2 / 2)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact neg_nonpos.2 (by positivity)
        nlinarith [Real.exp_pos (-((g i / h n σ) ^ 2 / 2))]
      simpa using mul_le_mul_of_nonneg_left hpdf_le (hq i)
    rw [abs_of_nonneg hA_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right hA_le (abs_nonneg _)
  rw [Metric.tendsto_atTop] at hlim_h' ⊢
  intro ε hε
  set S : ℝ := ∑ i : Fin m, q i + 1
  have hS : 0 < S := by
    have hq_sum : 0 ≤ ∑ i : Fin m, q i := Finset.sum_nonneg fun i _ ↦ hq i
    linarith
  obtain ⟨N, hN⟩ := hlim_h' (ε / S) (div_pos hε hS)
  refine ⟨max N 0, fun n hn ↦ ?_⟩
  have hn0 : 0 ≤ n := (le_max_right N 0).trans hn
  have h1 := hN n ((le_max_left N 0).trans hn)
  rw [Real.dist_eq, sub_zero] at h1
  rw [Real.dist_eq]
  have hle_sum : ∑ i : Fin m, q i < S := by dsimp [S]; linarith
  calc |derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) n - d|
      ≤ (∑ i : Fin m, q i) * |derivWithin (fun t ↦ h t σ) (Set.Ici 0) n| := hC n hn0
    _ ≤ S * |derivWithin (fun t ↦ h t σ) (Set.Ici 0) n| :=
        mul_le_mul_of_nonneg_right hle_sum.le (abs_nonneg _)
    _ < S * (ε / S) := mul_lt_mul_of_pos_left h1 hS
    _ = ε := mul_div_cancel₀ ε hS.ne'

/-- Lemma 1 (`lem:char-g`) part (ii): `customerSubproblemObj d h q g σ` is strictly increasing on
`[0, ∞)` if and only if `criticalSamplingCost h q g σ ≤ d`. -/
theorem subproblem_strictMonoOn_iff {m : ℕ} [Nonempty (Fin m)] (d : ℝ) {h : ℝ → ℝ → ℝ}
    {q : Fin m → ℝ} (g : Fin m → ℝ) {σ : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ)
    (hq : ∀ i, 0 < q i) :
    StrictMonoOn (customerSubproblemObj d h q g σ) (Set.Ici 0) ↔
      criticalSamplingCost h q g σ ≤ d := by
  have hd0 : derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) 0 =
      d - criticalSamplingCost h q g σ := by
    rw [(hasDerivWithinAt_customerSubproblemObj d q g hh hσ le_rfl).derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl), criticalSamplingCost_def]
    ring
  have ⟨hsc, hmono_deriv⟩ := subproblem_strictConvexOn_and_strictMonoOn_derivWithin d g hh hσ hq
  constructor
  · intro hsmono
    by_contra! hlt
    have hneg0 : derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) 0 < 0 := by linarith
    have hcont : ContinuousWithinAt (derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0))
        (Set.Ici 0) 0 := by
      have hA_cont : ContinuousOn (fun t ↦ customerSumA h q g σ t) (Set.Ici 0) := by
        change ContinuousOn (fun t ↦ ∑ i : Fin m, q i * gaussianPDFReal 0 1 (g i / h t σ))
          (Set.Ici 0)
        refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul ?_
        have hcont_gauss : Continuous (gaussianPDFReal 0 1) := by
          rw [show gaussianPDFReal 0 1 =
            fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) from
              funext TauCeti.Probability.gaussianPDFReal_zero_one]
          fun_prop
        exact hcont_gauss.comp_continuousOn
          (continuousOn_const.div (hh.2.2.2.1 σ hσ).continuousOn
            fun t ht ↦ (hh.1 σ hσ t ht).ne')
      have hhe : ContinuousWithinAt
          (fun t ↦ d + derivWithin (fun s ↦ h s σ) (Set.Ici 0) t * customerSumA h q g σ t)
          (Set.Ici 0) 0 :=
        continuousWithinAt_const.add
          ((continuousOn_derivWithin_learningStdDev hh hσ 0 le_rfl).mul (hA_cont 0 le_rfl))
      refine hhe.congr_of_eventuallyEq ?_
        ((hasDerivWithinAt_customerSubproblemObj d q g hh hσ le_rfl).derivWithin
          (uniqueDiffOn_Ici 0 0 le_rfl))
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hasDerivWithinAt_customerSubproblemObj d q g hh hσ ht).derivWithin
        (uniqueDiffOn_Ici 0 t ht)
    obtain ⟨δ, hδ, hneg_ball⟩ := Metric.mem_nhdsWithin_iff.1 (hcont.eventually (gt_mem_nhds hneg0))
    have hlt_val : customerSubproblemObj d h q g σ (δ / 2) <
        customerSubproblemObj d h q g σ 0 := by
      have hcont_seg : ContinuousOn (customerSubproblemObj d h q g σ) (Set.Icc 0 (δ / 2)) :=
        fun t ht ↦ (hasDerivWithinAt_customerSubproblemObj d q g hh hσ ht.1).continuousWithinAt.mono
          Set.Icc_subset_Ici_self
      have hderiv_seg : ∀ t ∈ Set.Ioo 0 (δ / 2),
          HasDerivAt (customerSubproblemObj d h q g σ)
            (derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) t) t := fun t ht ↦ by
        have hhd := hasDerivWithinAt_customerSubproblemObj d q g hh hσ ht.1.le
        rw [← hhd.derivWithin (uniqueDiffOn_Ici 0 t ht.1.le)] at hhd
        exact hhd.hasDerivAt (Ici_mem_nhds ht.1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (customerSubproblemObj d h q g σ)
        (derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0)) (half_pos hδ) hcont_seg
        hderiv_seg
      have hc_ball : c ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ici (0 : ℝ) :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2], hc.1.le⟩
      have hneg_c : derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) c < 0 :=
        hneg_ball hc_ball
      rw [sub_zero] at hslope
      have hdiv : (customerSubproblemObj d h q g σ (δ / 2) -
          customerSubproblemObj d h q g σ 0) / (δ / 2) < 0 := hslope ▸ hneg_c
      rcases div_neg_iff.1 hdiv with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith [half_pos hδ]
    exact hlt_val.not_ge (hsmono le_rfl (half_pos hδ).le (half_pos hδ)).le
  · intro hle x hx y hy hxy
    have hlt_deriv : 0 < derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) y := by
      have hm := hmono_deriv le_rfl hy (lt_of_le_of_lt hx hxy)
      linarith
    have hdiff_pos : 0 < y - x := sub_pos.2 hxy
    have hderiv_x : 0 ≤ derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) x := by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · linarith
      · exact (hmono_deriv le_rfl hx hx_pos).le.trans' (by linarith)
    have hlt_slope := hsc.derivWithin_lt_slope hx hy hxy
      (hasDerivWithinAt_customerSubproblemObj d q g hh hσ hx).differentiableWithinAt
    rw [slope_def_field, lt_div_iff₀ hdiff_pos] at hlt_slope
    nlinarith

/-- Lemma 1 (`lem:char-g`) part (iii) (repaired sharp statement): `deriv φ` has a unique root
`nMin ∈ (0, ∞)` if and only if `0 < d ∧ d < criticalSamplingCost h q g σ`. -/
theorem subproblem_existsUnique_root_iff {m : ℕ} [Nonempty (Fin m)] (d : ℝ) {h : ℝ → ℝ → ℝ}
    {q : Fin m → ℝ} (g : Fin m → ℝ) {σ : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ)
    (hq : ∀ i, 0 < q i) :
    (∃! nMin ∈ Set.Ioi (0 : ℝ), deriv (customerSubproblemObj d h q g σ) nMin = 0) ↔
      0 < d ∧ d < criticalSamplingCost h q g σ := by
  have ⟨_, hmono_deriv⟩ := subproblem_strictConvexOn_and_strictMonoOn_derivWithin d g hh hσ hq
  have hderiv_pos : ∀ t > (0 : ℝ),
      deriv (customerSubproblemObj d h q g σ) t =
        derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) t := fun t ht ↦
    (derivWithin_of_mem_nhds (Ici_mem_nhds ht)).symm
  have hd0 : derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) 0 =
      d - criticalSamplingCost h q g σ := by
    rw [(hasDerivWithinAt_customerSubproblemObj d q g hh hσ le_rfl).derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl), criticalSamplingCost_def]
    ring
  have hlim := tendsto_derivWithin_customerSubproblemObj_atTop d g hh hσ (fun i ↦ (hq i).le)
  constructor
  · rintro ⟨nMin, ⟨hnMin, hroot⟩, _⟩
    have hnMin_pos : 0 < nMin := hnMin
    have hm1 := hmono_deriv (le_refl 0) hnMin_pos.le hnMin_pos
    rw [← hderiv_pos nMin hnMin_pos, hroot, hd0] at hm1
    have hlt_d : derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) nMin < d := by
      have hbound : derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) (nMin + 1) ≤ d :=
        ge_of_tendsto hlim ((eventually_gt_atTop (nMin + 1)).mono fun M hM ↦
          (hmono_deriv (by change (0 : ℝ) ≤ nMin + 1; linarith [hnMin_pos])
            (by change (0 : ℝ) ≤ M; linarith [hnMin_pos, hM]) hM).le)
      have hstep := hmono_deriv hnMin_pos.le
        (by change (0 : ℝ) ≤ nMin + 1; linarith [hnMin_pos]) (by linarith)
      linarith
    rw [← hderiv_pos nMin hnMin_pos, hroot] at hlt_d
    exact ⟨hlt_d, by linarith⟩
  · rintro ⟨hd_pos, hd_lt⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (d / 2) (half_pos hd_pos)
    have hpos_right : 0 < derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) (max N 1) := by
      have hdist := hN (max N 1) (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hcont : ContinuousOn (derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0))
        (Set.Icc 0 (max N 1)) := by
      have heq : EqOn (derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0))
          (fun t ↦ d + derivWithin (fun s ↦ h s σ) (Set.Ici 0) t * customerSumA h q g σ t)
          (Set.Icc 0 (max N 1)) := fun t ht ↦
        (hasDerivWithinAt_customerSubproblemObj d q g hh hσ ht.1).derivWithin
          (uniqueDiffOn_Ici 0 t ht.1)
      refine ContinuousOn.congr ?_ heq
      refine continuousOn_const.add ((continuousOn_derivWithin_learningStdDev hh hσ).mono
        Set.Icc_subset_Ici_self |>.mul ?_)
      change ContinuousOn (fun t ↦ ∑ i : Fin m, q i * gaussianPDFReal 0 1 (g i / h t σ))
        (Set.Icc 0 (max N 1))
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul ?_
      have hcont_gauss : Continuous (gaussianPDFReal 0 1) := by
        rw [show gaussianPDFReal 0 1 =
          fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) from
            funext TauCeti.Probability.gaussianPDFReal_zero_one]
        fun_prop
      exact hcont_gauss.comp_continuousOn
        (continuousOn_const.div ((hh.2.2.2.1 σ hσ).continuousOn.mono Set.Icc_subset_Ici_self)
          fun t ht ↦ (hh.1 σ hσ t ht.1).ne')
    have h0_le : (0 : ℝ) ≤ max N 1 := le_trans zero_le_one (le_max_right N 1)
    have hneg0 : derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) 0 < 0 := by linarith
    obtain ⟨nMin, hnMin_mem, hnMin_root⟩ := intermediate_value_Icc h0_le hcont
      ⟨hneg0.le, hpos_right.le⟩
    have hnMin_pos : 0 < nMin := by
      rcases eq_or_lt_of_le hnMin_mem.1 with rfl | hgt
      · linarith
      · exact hgt
    refine ⟨nMin, ⟨hnMin_pos, by rwa [hderiv_pos nMin hnMin_pos]⟩, fun y ⟨hy, hyroot⟩ ↦ ?_⟩
    rw [hderiv_pos y hy] at hyroot
    rcases lt_trichotomy y nMin with hlt | rfl | hgt
    · exact False.elim ((hmono_deriv hy.le hnMin_pos.le hlt).ne (by rw [hyroot, hnMin_root]))
    · rfl
    · exact False.elim ((hmono_deriv hnMin_pos.le hy.le hgt).ne (by rw [hnMin_root, hyroot]))

/-- Strictly decreasing on `[0, nMin]` and strictly increasing on `[nMin, ∞)` at the unique
root `nMin > 0` of `deriv φ nMin = 0`. -/
theorem subproblem_anti_and_mono_at_root {m : ℕ} [Nonempty (Fin m)] (d : ℝ) {h : ℝ → ℝ → ℝ}
    {q : Fin m → ℝ} (g : Fin m → ℝ) {σ nMin : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ)
    (hq : ∀ i, 0 < q i) (hnMin : 0 < nMin)
    (hroot : deriv (customerSubproblemObj d h q g σ) nMin = 0) :
    StrictAntiOn (customerSubproblemObj d h q g σ) (Set.Icc 0 nMin) ∧
      StrictMonoOn (customerSubproblemObj d h q g σ) (Set.Ici nMin) := by
  have ⟨hsc, hmono_deriv⟩ := subproblem_strictConvexOn_and_strictMonoOn_derivWithin d g hh hσ hq
  have hwithin : derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) nMin = 0 := by
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hnMin)]
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have hlt := hsc.slope_lt_derivWithin hx.1 hy.1 hxy
      (hasDerivWithinAt_customerSubproblemObj d q g hh hσ hy.1).differentiableWithinAt
    have hy_deriv : derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) y ≤ 0 := by
      rcases eq_or_lt_of_le hy.2 with rfl | hlt_y
      · exact hwithin.le
      · exact (hmono_deriv hy.1 hnMin.le hlt_y).le.trans hwithin.le
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hxy)] at hlt
    nlinarith [sub_pos.2 hxy]
  · have hlt := hsc.derivWithin_lt_slope (hnMin.le.trans hx) (hnMin.le.trans hy) hxy
      (hasDerivWithinAt_customerSubproblemObj d q g hh hσ
        (hnMin.le.trans hx)).differentiableWithinAt
    have hx_deriv : 0 ≤ derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) x := by
      rcases eq_or_lt_of_le hx with rfl | hlt_x
      · exact hwithin.ge
      · exact hwithin.ge.trans (hmono_deriv hnMin.le (hnMin.le.trans hx) hlt_x).le
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hxy)] at hlt
    nlinarith [sub_pos.2 hxy]

/-- Counterexample for Lemma 1 (`lem:char-g`) part (iii) when `d = 0 ≤ 0`: on `benchmarkStdDev 1`
with `m = 1`, `σ = 1`, `q = 1`, `g = 0`, we have `d < d₀`, yet `φ'` has no root in `(0, ∞)`. -/
theorem lem_char_g_nonpos_d_counterexample :
    let h := benchmarkStdDev 1
    let q : Fin 1 → ℝ := fun _ ↦ 1
    let g : Fin 1 → ℝ := fun _ ↦ 0
    IsLearningStdDev h ∧ (0 : ℝ) < criticalSamplingCost h q g 1 ∧
      ∀ n > (0 : ℝ), deriv (customerSubproblemObj 0 h q g 1) n < 0 := by
  intro h q g
  have hh : IsLearningStdDev h := isLearningStdDev_benchmarkStdDev zero_lt_one
  refine ⟨hh, criticalSamplingCost_pos h (fun _ ↦ zero_lt_one) g hh zero_lt_one, fun n hn ↦ ?_⟩
  rw [deriv_customerSubproblemObj_of_pos 0 q g hh zero_lt_one hn, zero_add]
  exact mul_neg_of_neg_of_pos (derivWithin_learningStdDev_neg hh zero_lt_one hn.le)
    (customerSumA_pos h (fun _ ↦ zero_lt_one) g 1 n)

/-- Lemma 2 (`lem:min-g`) part (i): `n* = 0` is the unique global minimizer of
`customerSubproblemObj d h q g σ` over `[0, ∞)` iff `criticalSamplingCost h q g σ ≤ d`. -/
theorem subproblem_zero_uniqueMin_iff {m : ℕ} [Nonempty (Fin m)] (d : ℝ) {h : ℝ → ℝ → ℝ}
    {q : Fin m → ℝ} (g : Fin m → ℝ) {σ : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ)
    (hq : ∀ i, 0 < q i) :
    (IsMinOn (customerSubproblemObj d h q g σ) (Set.Ici 0) 0 ∧
      ∀ n ∈ Set.Ici 0, customerSubproblemObj d h q g σ 0 =
        customerSubproblemObj d h q g σ n → n = 0) ↔
      criticalSamplingCost h q g σ ≤ d := by
  constructor
  · rintro ⟨hmin, _⟩
    have hderiv0 : 0 ≤ d + derivWithin (fun t ↦ h t σ) (Set.Ici 0) 0 * customerSumA h q g σ 0 := by
      have hwithin := hasDerivWithinAt_customerSubproblemObj d q g hh hσ le_rfl
      have htend : Tendsto (fun t ↦ slope (customerSubproblemObj d h q g σ) 0 t) (𝓝[>] 0)
          (𝓝 (d + derivWithin (fun t ↦ h t σ) (Set.Ici 0) 0 * customerSumA h q g σ 0)) :=
        (hasDerivWithinAt_iff_tendsto_slope.1 hwithin).mono_left
          (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ⟨hx.le, hx.ne'⟩)
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [slope_def_field, sub_zero]
      exact div_nonneg (sub_nonneg.2 (hmin ht.le)) ht.le
    rw [criticalSamplingCost_def]
    linarith
  · intro hle
    have hsmono := (subproblem_strictMonoOn_iff d g hh hσ hq).2 hle
    refine ⟨fun n hn ↦ ?_, fun n hn heq ↦ ?_⟩
    · rcases eq_or_lt_of_le hn with rfl | hgt
      · exact le_rfl
      · exact (hsmono le_rfl hn hgt).le
    · rcases eq_or_lt_of_le hn with rfl | hgt
      · rfl
      · exact absurd heq (hsmono le_rfl hn hgt).ne

/-- Lemma 2 (`lem:min-g`) part (ii): `nMin ∈ (0, ∞)` is the unique global minimizer of
`customerSubproblemObj d h q g σ` over `[0, ∞)` iff `0 < d < criticalSamplingCost h q g σ` and
`deriv (customerSubproblemObj d h q g σ) nMin = 0`. -/
theorem subproblem_root_uniqueMin_iff {m : ℕ} [Nonempty (Fin m)] (d : ℝ) {h : ℝ → ℝ → ℝ}
    {q : Fin m → ℝ} (g : Fin m → ℝ) {σ nMin : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ)
    (hq : ∀ i, 0 < q i) (hnMin : 0 < nMin) :
    (IsMinOn (customerSubproblemObj d h q g σ) (Set.Ici 0) nMin ∧
      ∀ n ∈ Set.Ici 0, customerSubproblemObj d h q g σ nMin =
        customerSubproblemObj d h q g σ n → n = nMin) ↔
      0 < d ∧ d < criticalSamplingCost h q g σ ∧
        deriv (customerSubproblemObj d h q g σ) nMin = 0 := by
  constructor
  · rintro ⟨hmin, _⟩
    have hderiv0 : deriv (customerSubproblemObj d h q g σ) nMin = 0 := by
      have hhd := (hasDerivWithinAt_customerSubproblemObj d q g hh hσ hnMin.le).hasDerivAt
        (Ici_mem_nhds hnMin)
      have hloc : IsLocalMin (customerSubproblemObj d h q g σ) nMin :=
        Filter.eventually_of_mem (Ici_mem_nhds hnMin) fun y hy ↦ hmin hy
      rw [hhd.deriv]
      exact hloc.hasDerivAt_eq_zero hhd
    have huniq : ∃! n ∈ Set.Ioi (0 : ℝ), deriv (customerSubproblemObj d h q g σ) n = 0 :=
      ⟨nMin, ⟨hnMin, hderiv0⟩, fun y ⟨hy, hyr⟩ ↦ by
        have ⟨_, hmono_deriv⟩ := subproblem_strictConvexOn_and_strictMonoOn_derivWithin d g hh hσ hq
        rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hy)] at hyr
        have hwithin : derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) nMin = 0 := by
          rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hnMin)]
        rcases lt_trichotomy y nMin with h1 | rfl | h2
        · exact False.elim ((hmono_deriv hy.le hnMin.le h1).ne (by rw [hyr, hwithin]))
        · rfl
        · exact False.elim ((hmono_deriv hnMin.le hy.le h2).ne (by rw [hwithin, hyr]))⟩
    have hbounds := (subproblem_existsUnique_root_iff d g hh hσ hq).1 huniq
    exact ⟨hbounds.1, hbounds.2, hderiv0⟩
  · rintro ⟨_, _, hroot⟩
    have ⟨hanti, hmono⟩ := subproblem_anti_and_mono_at_root d g hh hσ hq hnMin hroot
    refine ⟨fun n hn ↦ ?_, fun n hn heq ↦ ?_⟩
    · rcases lt_trichotomy n nMin with hlt | rfl | hgt
      · exact (hanti ⟨hn, hlt.le⟩ ⟨hnMin.le, le_rfl⟩ hlt).le
      · exact le_rfl
      · exact (hmono le_rfl hgt.le hgt).le
    · rcases lt_trichotomy n nMin with hlt | rfl | hgt
      · exact absurd heq (hanti ⟨hn, hlt.le⟩ ⟨hnMin.le, le_rfl⟩ hlt).ne
      · rfl
      · exact absurd heq (hmono le_rfl hgt.le hgt).ne

/-- Corollary 1 (`cor:min-g`) boundary counterexample at `d = d₀`: on `benchmarkStdDev 1`,
`n* = 0` is the unique global minimizer on `[0, ∞)`, yet `φ'(0) = 0` and local linear growth
around `0` fails. -/
theorem cor_min_g_boundary_d0_counterexample :
    let h := benchmarkStdDev 1
    let q : Fin 1 → ℝ := fun _ ↦ 1
    let g : Fin 1 → ℝ := fun _ ↦ 0
    let d0 := criticalSamplingCost h q g 1
    IsMinOn (customerSubproblemObj d0 h q g 1) (Set.Ici 0) 0 ∧
      (∀ n ∈ Set.Ici 0, customerSubproblemObj d0 h q g 1 0 =
        customerSubproblemObj d0 h q g 1 n → n = 0) ∧
      derivWithin (customerSubproblemObj d0 h q g 1) (Set.Ici 0) 0 = 0 ∧
      ¬ ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n ∈ Set.Ioo 0 ε,
        customerSubproblemObj d0 h q g 1 0 + c * n ≤ customerSubproblemObj d0 h q g 1 n := by
  intro h q g d0
  have hh : IsLearningStdDev h := isLearningStdDev_benchmarkStdDev zero_lt_one
  have hmin := (subproblem_zero_uniqueMin_iff d0 g hh zero_lt_one (fun _ ↦ zero_lt_one)).2 le_rfl
  have hd0_eq : derivWithin (customerSubproblemObj d0 h q g 1) (Set.Ici 0) 0 = 0 := by
    rw [(hasDerivWithinAt_customerSubproblemObj d0 q g hh zero_lt_one le_rfl).derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl)]
    simp only [d0, criticalSamplingCost_def]
    ring
  refine ⟨hmin.1, hmin.2, hd0_eq, ?_⟩
  rintro ⟨ε, hε, c, hc, hlin⟩
  have hwithin : HasDerivWithinAt (customerSubproblemObj d0 h q g 1) 0 (Set.Ici 0) 0 := by
    refine (hasDerivWithinAt_customerSubproblemObj d0 q g hh zero_lt_one le_rfl).congr_deriv ?_
    simp only [d0, criticalSamplingCost_def]
    ring
  have htend : Tendsto (fun t ↦ slope (customerSubproblemObj d0 h q g 1) 0 t) (𝓝[>] 0) (𝓝 0) :=
    (hasDerivWithinAt_iff_tendsto_slope.1 hwithin).mono_left
      (nhdsWithin_mono 0 fun x hx ↦ ⟨le_of_lt hx, ne_of_gt hx⟩)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), c ≤ slope (customerSubproblemObj d0 h q g 1) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
    linarith [hlin t ht]
  linarith [ge_of_tendsto htend hev]

/-- Corollary 1 (`cor:min-g`) part (i) (repaired sharp statement): for `criticalSamplingCost < d`,
`0` is the unique global minimizer, `0 < φ'(0)`, and `φ` satisfies local linear growth at `0`. -/
theorem subproblem_zero_min_linearGrowth {m : ℕ} [Nonempty (Fin m)] {d : ℝ} {h : ℝ → ℝ → ℝ}
    {q : Fin m → ℝ} (g : Fin m → ℝ) {σ : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ)
    (hq : ∀ i, 0 < q i) (hd : criticalSamplingCost h q g σ < d) :
    0 < derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) 0 ∧
      (∀ y ∈ Set.Ici 0,
        0 ≤ derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) 0 * y) ∧
      ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n ∈ Set.Ico 0 ε,
        customerSubproblemObj d h q g σ 0 + c * n ≤ customerSubproblemObj d h q g σ n := by
  have hd0_val : derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) 0 =
      d - criticalSamplingCost h q g σ := by
    rw [(hasDerivWithinAt_customerSubproblemObj d q g hh hσ le_rfl).derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl), criticalSamplingCost_def]
    ring
  have hpos : 0 < derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) 0 := by linarith
  have hsc := (subproblem_strictConvexOn_and_strictMonoOn_derivWithin d g hh hσ hq).1
  refine ⟨hpos, fun y hy ↦ mul_nonneg hpos.le hy, 1, zero_lt_one,
    derivWithin (customerSubproblemObj d h q g σ) (Set.Ici 0) 0, hpos, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn.1 with rfl | hn_pos
  · simp
  · have hlt := hsc.derivWithin_lt_slope le_rfl hn.1 hn_pos
      (hasDerivWithinAt_customerSubproblemObj d q g hh hσ le_rfl).differentiableWithinAt
    rw [slope_def_field, sub_zero, lt_div_iff₀ hn_pos] at hlt
    linarith

/-- Corollary 1 (`cor:min-g`) part (ii): at the interior root `nMin > 0` (`0 < d < d₀`),
if `h(·; σ)` is `C²` near `nMin` with `0 < h''(nMin)` or `∃ i, g i ≠ 0` (and `0 ≤ h''(nMin)` from
convexity), then `φ''(nMin) > 0` and `φ` satisfies `HasQuadraticGrowthAt` on `[0, ∞)` at
`nMin`. -/
theorem subproblem_root_min_quadraticGrowth {m : ℕ} [Nonempty (Fin m)] {d : ℝ} {h : ℝ → ℝ → ℝ}
    {q : Fin m → ℝ} (g : Fin m → ℝ) {σ nMin : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ)
    (hq : ∀ i, 0 < q i) (hnMin : 0 < nMin)
    (hroot : deriv (customerSubproblemObj d h q g σ) nMin = 0)
    (hh_c2 : ContDiffAt ℝ 2 (fun t ↦ h t σ) nMin)
    (hpos2 : 0 < deriv (fun t ↦ deriv (fun s ↦ h s σ) t) nMin ∨ ∃ i, g i ≠ 0) :
    0 < deriv (deriv (customerSubproblemObj d h q g σ)) nMin ∧
      HasQuadraticGrowthAt (fun t ↦ (customerSubproblemObj d h q g σ t : EReal))
        (Set.Ici 0) nMin := by
  have hcd1 : ContDiffAt ℝ 1 (fun t ↦ deriv (fun s ↦ h s σ) t) nMin :=
    hh_c2.derivWithin (m := 1) (n := 2) le_rfl
  have hh2_diff : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ h s σ) t) nMin :=
    hcd1.differentiableAt one_ne_zero
  have hhd2 := hasDerivAt_deriv_customerSubproblemObj d q g hh hσ hnMin hh2_diff
  have h2_ge : 0 ≤ deriv (fun t ↦ deriv (fun s ↦ h s σ) t) nMin := by
    have hconv_deriv : MonotoneOn (deriv (fun s ↦ h s σ)) (Set.Ioi 0) := by
      intro x hx y hy hxy
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx),
        ← derivWithin_of_mem_nhds (Ici_mem_nhds hy)]
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · exact (strictMonoOn_derivWithin_learningStdDev hh hσ hx.le hy.le hlt).le
    have htend : Tendsto (fun t ↦ slope (deriv (fun s ↦ h s σ)) nMin t) (𝓝[>] nMin)
        (𝓝 (deriv (fun t ↦ deriv (fun s ↦ h s σ) t) nMin)) :=
      (hasDerivAt_iff_tendsto_slope.1 hh2_diff.hasDerivAt).mono_left
        (nhdsWithin_mono nMin fun _ (hx : nMin < _) ↦ hx.ne')
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : nMin < t)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (hconv_deriv hnMin (hnMin.trans ht) ht.le)) (sub_pos.2 ht).le
  have hpos_second : 0 < deriv (deriv (customerSubproblemObj d h q g σ)) nMin := by
    rw [hhd2.deriv]
    have hA_pos : 0 < customerSumA h q g σ nMin := customerSumA_pos h hq g σ nMin
    have hB_nn : 0 ≤ customerSumB h q g σ nMin := customerSumB_nonneg h (fun i ↦ (hq i).le) g σ nMin
    have hh'_ne : deriv (fun s ↦ h s σ) nMin ≠ 0 := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hnMin)]
      exact (derivWithin_learningStdDev_neg hh hσ hnMin.le).ne
    have hh_pos : 0 < h nMin σ := hh.1 σ hσ nMin hnMin.le
    rcases hpos2 with hh2_pos | hg_ne
    · have ht1 : 0 < deriv (fun t ↦ deriv (fun s ↦ h s σ) t) nMin * customerSumA h q g σ nMin :=
        mul_pos hh2_pos hA_pos
      have ht2 : 0 ≤ (deriv (fun s ↦ h s σ) nMin) ^ 2 / h nMin σ * customerSumB h q g σ nMin :=
        mul_nonneg (div_nonneg (sq_nonneg _) hh_pos.le) hB_nn
      linarith
    · have hB_pos : 0 < customerSumB h q g σ nMin := customerSumB_pos hq hh_pos hg_ne
      have ht1 : 0 ≤ deriv (fun t ↦ deriv (fun s ↦ h s σ) t) nMin * customerSumA h q g σ nMin :=
        mul_nonneg h2_ge hA_pos.le
      have ht2 : 0 < (deriv (fun s ↦ h s σ) nMin) ^ 2 / h nMin σ * customerSumB h q g σ nMin :=
        mul_pos (div_pos (sq_pos_of_ne_zero hh'_ne) hh_pos) hB_pos
      linarith
  refine ⟨hpos_second, hnMin.le, EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
  set φ := customerSubproblemObj d h q g σ
  set c := deriv (deriv φ) nMin / 2
  have hc_pos : 0 < c := half_pos hpos_second
  have hcont_d2 : ContinuousAt (deriv (deriv φ)) nMin := by
    have hcd2 : ContinuousAt (deriv (fun t ↦ deriv (fun s ↦ h s σ) t)) nMin :=
      (hcd1.derivWithin (m := 0) (n := 1) le_rfl).continuousAt
    have hcd0 : ContDiffAt ℝ 1 (fun t ↦ h t σ) nMin := hh_c2.of_le (by norm_num)
    have hcont_gauss : Continuous (gaussianPDFReal 0 1) := by
      rw [show gaussianPDFReal 0 1 =
        fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) from
          funext TauCeti.Probability.gaussianPDFReal_zero_one]
      fun_prop
    have hcontA : ContinuousAt (fun t ↦ customerSumA h q g σ t) nMin := by
      change ContinuousAt (fun t ↦ ∑ i : Fin m, q i * gaussianPDFReal 0 1 (g i / h t σ)) nMin
      refine tendsto_finsetSum _ fun i _ ↦ continuousAt_const.mul ?_
      exact hcont_gauss.continuousAt.comp
        (continuousAt_const.div hcd0.continuousAt (hh.1 σ hσ nMin hnMin.le).ne')
    have hcontB : ContinuousAt (fun t ↦ customerSumB h q g σ t) nMin := by
      change ContinuousAt
        (fun t ↦ ∑ i : Fin m, q i * (g i / h t σ) ^ 2 * gaussianPDFReal 0 1 (g i / h t σ)) nMin
      refine tendsto_finsetSum _ fun i _ ↦ (continuousAt_const.mul
        ((continuousAt_const.div hcd0.continuousAt (hh.1 σ hσ nMin hnMin.le).ne').pow 2)).mul ?_
      exact hcont_gauss.continuousAt.comp
        (continuousAt_const.div hcd0.continuousAt (hh.1 σ hσ nMin hnMin.le).ne')
    have heq_ev : deriv (deriv φ) =ᶠ[𝓝 nMin] fun t ↦
        deriv (fun t' ↦ deriv (fun s ↦ h s σ) t') t * customerSumA h q g σ t +
          (deriv (fun s ↦ h s σ) t) ^ 2 / h t σ * customerSumB h q g σ t := by
      have hcd2_loc : ∀ᶠ t in 𝓝 nMin, ContDiffAt ℝ 2 (fun s ↦ h s σ) t :=
        hh_c2.eventually (by simp)
      filter_upwards [Ioi_mem_nhds hnMin, hcd2_loc] with t ht hct
      exact (hasDerivAt_deriv_customerSubproblemObj d q g hh hσ ht
        ((hct.derivWithin (m := 1) (n := 2) le_rfl).differentiableAt one_ne_zero)).deriv
    refine ContinuousAt.congr ?_ heq_ev.symm
    exact (hcd2.mul hcontA).add (((hcd1.continuousAt.pow 2).div hcd0.continuousAt
      (hh.1 σ hσ nMin hnMin.le).ne').mul hcontB)
  have hev_pos : ∀ᶠ t in 𝓝 nMin, c < deriv (deriv φ) t :=
    hcont_d2.eventually (lt_mem_nhds (by dsimp [c]; linarith))
  have hev_diff : ∀ᶠ t in 𝓝 nMin, ContDiffAt ℝ 2 (fun s ↦ h s σ) t :=
    hh_c2.eventually (by simp)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhds_iff.1
    ((eventually_gt_nhds hnMin).and (hev_pos.and hev_diff))
  refine ⟨δ, hδ, c, hc_pos, fun y hy ↦ ?_⟩
  dsimp only
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs, sq_abs]
  rcases lt_trichotomy y nMin with hlt | rfl | hgt
  · have hseg : ∀ z ∈ Set.Icc y nMin, z ∈ Metric.ball nMin δ := fun z hz ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hyb := Metric.mem_ball.1 hy.2
      rw [Real.dist_eq, abs_lt] at hyb
      constructor <;> linarith [hz.1, hz.2]
    have hdiff_seg : ∀ z ∈ Set.Icc y nMin,
        HasDerivAt (fun t ↦ φ t - φ nMin - c / 2 * (t - nMin) ^ 2)
          (deriv φ z - c * (z - nMin)) z := fun z hz ↦ by
      have hz_prop := hδ_prop (hseg z hz)
      have hhd : HasDerivAt φ (deriv φ z) z :=
        ((hasDerivWithinAt_customerSubproblemObj d q g hh hσ hz_prop.1.le).hasDerivAt
          (Ici_mem_nhds hz_prop.1)).differentiableAt.hasDerivAt
      have hquad : HasDerivAt (fun t ↦ c / 2 * (t - nMin) ^ 2) (c * (z - nMin)) z :=
        (((hasDerivAt_id' z).sub_const nMin).pow 2).const_mul (c / 2) |>.congr_deriv (by ring)
      exact (hhd.sub_const _).sub hquad
    have hcont1 : ContinuousOn (fun t ↦ φ t - φ nMin - c / 2 * (t - nMin) ^ 2) (Set.Icc y nMin) :=
      fun z hz ↦ (hdiff_seg z hz).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun t ↦ φ t - φ nMin - c / 2 * (t - nMin) ^ 2)
      (fun z ↦ deriv φ z - c * (z - nMin)) hlt hcont1
        fun z hz ↦ hdiff_seg z (Ioo_subset_Icc_self hz)
    have hξ_seg : ∀ z ∈ Set.Icc ξ nMin, z ∈ Metric.ball nMin δ := fun z hz ↦
      hseg z ⟨hξ.1.le.trans hz.1, hz.2⟩
    have hd2_ξ : ∀ z ∈ Set.Icc ξ nMin,
        HasDerivAt (fun t ↦ deriv φ t - c * (t - nMin)) (deriv (deriv φ) z - c) z := fun z hz ↦ by
      have hz_prop := hδ_prop (hξ_seg z hz)
      have hhd2 : HasDerivAt (deriv φ) (deriv (deriv φ) z) z :=
        (hasDerivAt_deriv_customerSubproblemObj d q g hh hσ hz_prop.1
          ((hz_prop.2.2.derivWithin (m := 1) (n := 2) le_rfl).differentiableAt
            one_ne_zero)).differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun t ↦ c * (t - nMin)) c z :=
        (((hasDerivAt_id' z).sub_const nMin).const_mul c).congr_deriv (by ring)
      exact hhd2.sub hlin
    have hcont2 : ContinuousOn (fun t ↦ deriv φ t - c * (t - nMin)) (Set.Icc ξ nMin) :=
      fun z hz ↦ (hd2_ξ z hz).continuousAt.continuousWithinAt
    obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope (fun t ↦ deriv φ t - c * (t - nMin))
      (fun z ↦ deriv (deriv φ) z - c) hξ.2 hcont2 fun z hz ↦ hd2_ξ z (Ioo_subset_Icc_self hz)
    have hη_pos : 0 < deriv (deriv φ) η - c :=
      sub_pos.2 (hδ_prop (hξ_seg η (Ioo_subset_Icc_self hη))).2.1
    have h1_eq : deriv (deriv φ) η - c = -(deriv φ ξ - c * (ξ - nMin)) / (nMin - ξ) := by
      simpa [hroot] using hslope2
    have hneg_ξ : deriv φ ξ - c * (ξ - nMin) < 0 := by
      have h1 := h1_eq.symm ▸ hη_pos
      rw [div_pos_iff] at h1
      rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith [hξ.2]
    have hslope_eq :
        (-(φ y - φ nMin - c / 2 * (y - nMin) ^ 2)) / (nMin - y) = deriv φ ξ - c * (ξ - nMin) := by
      rw [hslope]
      ring
    have hdiv_neg : -(φ y - φ nMin - c / 2 * (y - nMin) ^ 2) / (nMin - y) < 0 :=
      hslope_eq.symm ▸ hneg_ξ
    have hnum_le : (0 : ℝ) - (φ y - φ nMin - c / 2 * (y - nMin) ^ 2) ≤ 0 := by
      rw [div_neg_iff] at hdiv_neg
      rcases hdiv_neg with ⟨_, hden⟩ | ⟨hnum, _⟩
      · linarith
      · linarith
    linarith
  · simp
  · have hseg : ∀ z ∈ Set.Icc nMin y, z ∈ Metric.ball nMin δ := fun z hz ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hyb := Metric.mem_ball.1 hy.2
      rw [Real.dist_eq, abs_lt] at hyb
      constructor <;> linarith [hz.1, hz.2]
    have hdiff_seg : ∀ z ∈ Set.Icc nMin y,
        HasDerivAt (fun t ↦ φ t - φ nMin - c / 2 * (t - nMin) ^ 2)
          (deriv φ z - c * (z - nMin)) z := fun z hz ↦ by
      have hz_prop := hδ_prop (hseg z hz)
      have hhd : HasDerivAt φ (deriv φ z) z :=
        ((hasDerivWithinAt_customerSubproblemObj d q g hh hσ hz_prop.1.le).hasDerivAt
          (Ici_mem_nhds hz_prop.1)).differentiableAt.hasDerivAt
      have hquad : HasDerivAt (fun t ↦ c / 2 * (t - nMin) ^ 2) (c * (z - nMin)) z :=
        (((hasDerivAt_id' z).sub_const nMin).pow 2).const_mul (c / 2) |>.congr_deriv (by ring)
      exact (hhd.sub_const _).sub hquad
    have hcont1 : ContinuousOn (fun t ↦ φ t - φ nMin - c / 2 * (t - nMin) ^ 2) (Set.Icc nMin y) :=
      fun z hz ↦ (hdiff_seg z hz).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun t ↦ φ t - φ nMin - c / 2 * (t - nMin) ^ 2)
      (fun z ↦ deriv φ z - c * (z - nMin)) hgt hcont1
        fun z hz ↦ hdiff_seg z (Ioo_subset_Icc_self hz)
    have hξ_seg : ∀ z ∈ Set.Icc nMin ξ, z ∈ Metric.ball nMin δ := fun z hz ↦
      hseg z ⟨hz.1, hz.2.trans hξ.2.le⟩
    have hd2_ξ : ∀ z ∈ Set.Icc nMin ξ,
        HasDerivAt (fun t ↦ deriv φ t - c * (t - nMin)) (deriv (deriv φ) z - c) z := fun z hz ↦ by
      have hz_prop := hδ_prop (hξ_seg z hz)
      have hhd2 : HasDerivAt (deriv φ) (deriv (deriv φ) z) z :=
        (hasDerivAt_deriv_customerSubproblemObj d q g hh hσ hz_prop.1
          ((hz_prop.2.2.derivWithin (m := 1) (n := 2) le_rfl).differentiableAt
            one_ne_zero)).differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun t ↦ c * (t - nMin)) c z :=
        (((hasDerivAt_id' z).sub_const nMin).const_mul c).congr_deriv (by ring)
      exact hhd2.sub hlin
    have hcont2 : ContinuousOn (fun t ↦ deriv φ t - c * (t - nMin)) (Set.Icc nMin ξ) :=
      fun z hz ↦ (hd2_ξ z hz).continuousAt.continuousWithinAt
    obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope (fun t ↦ deriv φ t - c * (t - nMin))
      (fun z ↦ deriv (deriv φ) z - c) hξ.1 hcont2 fun z hz ↦ hd2_ξ z (Ioo_subset_Icc_self hz)
    have hη_pos : 0 < deriv (deriv φ) η - c :=
      sub_pos.2 (hδ_prop (hξ_seg η (Ioo_subset_Icc_self hη))).2.1
    have h1_eq : deriv (deriv φ) η - c = (deriv φ ξ - c * (ξ - nMin)) / (ξ - nMin) := by
      simpa [hroot] using hslope2
    have hpos_ξ : 0 < deriv φ ξ - c * (ξ - nMin) := by
      have h1 := h1_eq.symm ▸ hη_pos
      rw [div_pos_iff] at h1
      rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
      · exact hnum
      · linarith [hξ.1]
    have hslope_eq :
        (φ y - φ nMin - c / 2 * (y - nMin) ^ 2) / (y - nMin) = deriv φ ξ - c * (ξ - nMin) := by
      rw [hslope]
      ring
    have h1 : (φ y - φ nMin - c / 2 * (y - nMin) ^ 2) / (y - nMin) > 0 :=
      hslope_eq.symm ▸ hpos_ξ
    have hnum_pos : 0 ≤ φ y - φ nMin - c / 2 * (y - nMin) ^ 2 := by
      rcases div_pos_iff.1 h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
      · exact hnum.le
      · linarith
    linarith

/-- Flat-curvature smooth standard deviation function
`σ * (1 + (n ^ 2 + 2 * n + 3) * Real.exp (-n))`, which satisfies `IsLearningStdDev` and
`ContDiff ℝ 2` jointly in `(σ, n)`, yet has vanishing second `n`-derivative at `n = 1`. -/
@[expose] noncomputable def flatLearningStdDev (n σ : ℝ) : ℝ :=
  σ * (1 + (n ^ 2 + 2 * n + 3) * Real.exp (-n))

/-- Definitional unfolding of `flatLearningStdDev`. -/
theorem flatLearningStdDev_def (n σ : ℝ) :
    flatLearningStdDev n σ = σ * (1 + (n ^ 2 + 2 * n + 3) * Real.exp (-n)) := rfl

private lemma hasDerivAt_flatBase (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 2 * s + 3) * Real.exp (-s))
      (-(t ^ 2 + 1) * Real.exp (-t)) t := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 2 * s + 3) (2 * t + 2) t := by
    have h1 := ((hasDerivAt_id' t).fun_pow 2).add ((hasDerivAt_id' t).const_mul 2)
    simpa [add_assoc] using (h1.add_const 3).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  exact (hpoly.mul hexp).congr_deriv (by ring)

private lemma hasDerivAt_flatBase_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(s ^ 2 + 1) * Real.exp (-s)) ((t - 1) ^ 2 * Real.exp (-t)) t := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 + 1)) (-(2 * t)) t := by
    have h1 := (((hasDerivAt_id' t).fun_pow 2).add_const 1).neg
    exact h1.congr_deriv (by simp)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  exact (hpoly.mul hexp).congr_deriv (by ring)

private lemma strictMono_flatBase_deriv :
    StrictMono (fun s : ℝ ↦ -(s ^ 2 + 1) * Real.exp (-s)) := by
  have hleft : StrictMonoOn (fun s : ℝ ↦ -(s ^ 2 + 1) * Real.exp (-s)) (Set.Iic 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 1) ?_ ?_
    · exact fun x _ ↦ (hasDerivAt_flatBase_deriv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Iic] at hx
      rw [(hasDerivAt_flatBase_deriv x).deriv]
      exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hx.ne)) (Real.exp_pos _)
  have hright : StrictMonoOn (fun s : ℝ ↦ -(s ^ 2 + 1) * Real.exp (-s)) (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
    · exact fun x _ ↦ (hasDerivAt_flatBase_deriv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_flatBase_deriv x).deriv]
      exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hx.ne')) (Real.exp_pos _)
  intro x y hxy
  rcases le_or_gt y 1 with hy | hy
  · exact hleft (le_trans hxy.le hy) hy hxy
  · rcases le_or_gt 1 x with hx | hx
    · exact hright hx hy.le hxy
    · exact (hleft hx.le le_rfl hx).trans (hright le_rfl hy.le hy)

/-- Joint `C^2` smoothness of `(σ, n) ↦ flatLearningStdDev n σ`. -/
theorem contDiff_flatLearningStdDev :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ flatLearningStdDev p.2 p.1) := by
  change ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
    p.1 * (1 + (p.2 ^ 2 + 2 * p.2 + 3) * Real.exp (-p.2)))
  fun_prop

/-- `flatLearningStdDev` satisfies all structural properties of `IsLearningStdDev`. -/
theorem isLearningStdDev_flatLearningStdDev : IsLearningStdDev flatLearningStdDev := by
  have hbase_pos : ∀ n : ℝ, 0 ≤ n → 0 < 1 + (n ^ 2 + 2 * n + 3) * Real.exp (-n) := fun n hn ↦ by
    positivity
  have hderiv_n : ∀ σ n : ℝ,
      HasDerivAt (fun t ↦ flatLearningStdDev t σ) (σ * (-(n ^ 2 + 1) * Real.exp (-n))) n :=
    fun σ n ↦ (((hasDerivAt_flatBase n).const_add 1).const_mul σ).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ rfl)
  refine ⟨fun σ hσ n hn ↦ mul_pos hσ (hbase_pos n hn), ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) ?_ ?_
    · have hc : Continuous (fun t ↦ flatLearningStdDev t σ) :=
        (contDiff_flatLearningStdDev.continuous).comp (continuous_const.prodMk continuous_id)
      exact hc.continuousOn
    · intro x _ y _ hxy
      rw [(hderiv_n σ x).deriv, (hderiv_n σ y).deriv]
      exact mul_lt_mul_of_pos_left (strictMono_flatBase_deriv hxy) hσ
  · intro σ hσ
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · have hc : Continuous (fun t ↦ flatLearningStdDev t σ) :=
        (contDiff_flatLearningStdDev.continuous).comp (continuous_const.prodMk continuous_id)
      exact hc.continuousOn
    · exact fun x _ ↦ (hderiv_n σ x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hderiv_n σ x).deriv]
      have hnonpos : -(x ^ 2 + 1) * Real.exp (-x) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg x]) (Real.exp_pos _).le
      exact mul_nonpos_of_nonneg_of_nonpos hσ.le hnonpos
  · intro σ hσ
    have hcd : ContDiff ℝ 1 (fun t ↦ flatLearningStdDev t σ) :=
      (contDiff_flatLearningStdDev.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)
    exact hcd.contDiffOn
  · intro n hn σ hσ
    have hd : HasDerivAt (fun s ↦ flatLearningStdDev n s)
        (1 + (n ^ 2 + 2 * n + 3) * Real.exp (-n)) σ := by
      simpa [flatLearningStdDev_def] using
        (hasDerivAt_id σ).mul_const (1 + (n ^ 2 + 2 * n + 3) * Real.exp (-n))
    exact ⟨hd.differentiableAt, by rw [hd.deriv]; exact hbase_pos n hn⟩
  · intro n _ σ _
    have heq : (fun t ↦ deriv (fun s ↦ flatLearningStdDev t s) σ) =
        fun t ↦ 1 + (t ^ 2 + 2 * t + 3) * Real.exp (-t) := by
      ext t
      have hd : HasDerivAt (fun s ↦ flatLearningStdDev t s)
          (1 + (t ^ 2 + 2 * t + 3) * Real.exp (-t)) σ := by
        simpa [flatLearningStdDev_def] using
          (hasDerivAt_id σ).mul_const (1 + (t ^ 2 + 2 * t + 3) * Real.exp (-t))
      exact hd.deriv
    rw [heq]
    have hd := (hasDerivAt_flatBase n).const_add 1
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact mul_neg_of_neg_of_pos (by linarith [sq_nonneg n]) (Real.exp_pos _)

/-- Corollary 1 (`cor:min-g`) part (ii) counterexample: under `flatLearningStdDev` (which is
`ContDiff ℝ 2` and satisfies `IsLearningStdDev`) and `g = 0`, at `dStar = 2 e⁻¹ φ(0) ∈ (0, d₀)`,
`nMin = 1` is the unique global minimizer on `[0, ∞)` with `φ'(1) = 0`, yet `φ''(1) = 0` and
`HasQuadraticGrowthAt` fails. -/
theorem cor_min_g_flat_curvature_counterexample :
    let h := flatLearningStdDev
    let q : Fin 1 → ℝ := fun _ ↦ 1
    let g : Fin 1 → ℝ := fun _ ↦ 0
    let dStar : ℝ := 2 * Real.exp (-1) * gaussianPDFReal 0 1 0
    IsLearningStdDev h ∧
      ContDiff ℝ 2 (fun t ↦ h t 1) ∧
      0 < dStar ∧ dStar < criticalSamplingCost h q g 1 ∧
      IsMinOn (customerSubproblemObj dStar h q g 1) (Set.Ici 0) 1 ∧
      (∀ n ∈ Set.Ici 0, customerSubproblemObj dStar h q g 1 1 =
        customerSubproblemObj dStar h q g 1 n → n = 1) ∧
      deriv (customerSubproblemObj dStar h q g 1) 1 = 0 ∧
      deriv (deriv (customerSubproblemObj dStar h q g 1)) 1 = 0 ∧
      ¬ HasQuadraticGrowthAt (fun t ↦ (customerSubproblemObj dStar h q g 1 t : EReal))
        (Set.Ici 0) 1 := by
  intro h q g dStar
  have hh : IsLearningStdDev h := isLearningStdDev_flatLearningStdDev
  have hc2 : ContDiff ℝ 2 (fun t ↦ h t 1) :=
    contDiff_flatLearningStdDev.comp (contDiff_const.prodMk contDiff_id)
  have hc0_pos : 0 < gaussianPDFReal 0 1 0 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    positivity
  have hdStar_pos : 0 < dStar := by dsimp [dStar]; positivity
  have hd_n : ∀ t : ℝ,
      HasDerivAt (fun s ↦ h s 1) (-(t ^ 2 + 1) * Real.exp (-t)) t := fun t ↦ by
    refine (((hasDerivAt_flatBase t).const_add 1).const_mul 1).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv (by ring)
    simp [h, flatLearningStdDev_def]
  have hd0_val : derivWithin (fun t ↦ h t 1) (Set.Ici 0) 0 = -1 := by
    rw [(hd_n 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
    simp
  have hcrit_val : criticalSamplingCost h q g 1 = gaussianPDFReal 0 1 0 := by
    rw [criticalSamplingCost_def, hd0_val, customerSumA_def]
    simp [q, g]
  have hdStar_lt : dStar < criticalSamplingCost h q g 1 := by
    rw [hcrit_val]
    have h2_lt_e : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2e_lt : 2 * Real.exp (-1) < 1 := by
      rw [Real.exp_neg]
      calc 2 * (Real.exp 1)⁻¹ < Real.exp 1 * (Real.exp 1)⁻¹ :=
            mul_lt_mul_of_pos_right h2_lt_e (inv_pos.2 (Real.exp_pos 1))
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos 1).ne'
    dsimp [dStar]
    nlinarith [hc0_pos]
  have hroot : deriv (customerSubproblemObj dStar h q g 1) 1 = 0 := by
    rw [deriv_customerSubproblemObj_of_pos dStar q g hh one_pos one_pos,
      derivWithin_of_mem_nhds (Ici_mem_nhds one_pos), (hd_n 1).deriv, customerSumA_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, q, g, zero_div,
      one_mul, dStar]
    ring
  have hmin := (subproblem_root_uniqueMin_iff dStar g hh one_pos (fun _ ↦ one_pos)
    one_pos).2 ⟨hdStar_pos, hdStar_lt, hroot⟩
  have hderiv_1 : (fun t ↦ deriv (fun s ↦ h s 1) t) =
      fun t ↦ -(t ^ 2 + 1) * Real.exp (-t) := funext fun t ↦ (hd_n t).deriv
  have hd2_1 : deriv (fun t ↦ deriv (fun s ↦ h s 1) t) 1 = 0 := by
    rw [hderiv_1, (hasDerivAt_flatBase_deriv 1).deriv]
    ring
  have hh2_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun t' ↦ deriv (fun s ↦ h s 1) t') t := fun t ↦ by
    rw [hderiv_1]
    exact (hasDerivAt_flatBase_deriv t).differentiableAt
  have hd2_phi : ∀ t > (0 : ℝ),
      HasDerivAt (deriv (customerSubproblemObj dStar h q g 1))
        (gaussianPDFReal 0 1 0 * ((t - 1) ^ 2 * Real.exp (-t))) t := fun t ht ↦ by
    have hhd2 := hasDerivAt_deriv_customerSubproblemObj dStar q g hh one_pos ht (hh2_diff t)
    refine hhd2.congr_deriv ?_
    have hB0 : customerSumB h q g 1 t = 0 := by simp [customerSumB_def, g]
    have hA0 : customerSumA h q g 1 t = gaussianPDFReal 0 1 0 := by simp [customerSumA_def, q, g]
    rw [hB0, mul_zero, add_zero, hA0, hderiv_1, (hasDerivAt_flatBase_deriv t).deriv]
    ring
  have hd2_at_1 : deriv (deriv (customerSubproblemObj dStar h q g 1)) 1 = 0 := by
    rw [(hd2_phi 1 one_pos).deriv]
    ring
  refine ⟨hh, hc2, hdStar_pos, hdStar_lt, hmin.1, hmin.2, hroot, hd2_at_1, ?_⟩
  rintro ⟨_, _, _, ε, hε, c, hc, hquad⟩
  set φ := customerSubproblemObj dStar h q g 1
  set c₀ := gaussianPDFReal 0 1 0
  set t := min (ε / 2) (min (1 / 2 : ℝ) (c / (4 * c₀)))
  have ht_pos : 0 < t := lt_min (half_pos hε) (lt_min (by norm_num) (div_pos hc (by positivity)))
  have ht_le1 : t ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_lt_eps : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have ht_le_c : t ≤ c / (4 * c₀) := (min_le_right _ _).trans (min_le_right _ _)
  have hy_mem : 1 + t ∈ Set.Ici (0 : ℝ) ∩ Metric.ball (1 : ℝ) ε := by
    refine ⟨Set.mem_Ici.2 (by linarith), ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    simpa [abs_of_pos ht_pos] using ht_lt_eps
  have hq_le := hquad (1 + t) hy_mem
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs, sq_abs] at hq_le
  have hdiff1 : ∀ z ∈ Set.Icc (1 : ℝ) (1 + t),
      HasDerivAt φ (deriv φ z) z := fun z hz ↦
    ((hasDerivWithinAt_customerSubproblemObj dStar q g hh one_pos (by linarith [hz.1])).hasDerivAt
      (Ici_mem_nhds (by linarith [hz.1]))).differentiableAt.hasDerivAt
  have hcont1 : ContinuousOn φ (Set.Icc 1 (1 + t)) := fun z hz ↦
    (hdiff1 z hz).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) (by linarith : (1 : ℝ) < 1 + t)
    hcont1 fun z hz ↦ hdiff1 z (Ioo_subset_Icc_self hz)
  have hdiff2 : ∀ z ∈ Set.Icc 1 ξ,
      HasDerivAt (deriv φ) (c₀ * ((z - 1) ^ 2 * Real.exp (-z))) z := fun z hz ↦
    hd2_phi z (by linarith [hz.1])
  have hcont2 : ContinuousOn (deriv φ) (Set.Icc 1 ξ) := fun z hz ↦
    (hdiff2 z hz).continuousAt.continuousWithinAt
  obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope (deriv φ)
    (fun z ↦ c₀ * ((z - 1) ^ 2 * Real.exp (-z))) hξ.1 hcont2
    fun z hz ↦ hdiff2 z (Ioo_subset_Icc_self hz)
  have hderiv_ξ : deriv φ ξ = c₀ * ((η - 1) ^ 2 * Real.exp (-η)) * (ξ - 1) := by
    have h2 : (deriv φ ξ - deriv φ 1) / (ξ - 1) =
        c₀ * ((η - 1) ^ 2 * Real.exp (-η)) := hslope2.symm
    rw [hroot, sub_zero, div_eq_iff (sub_ne_zero.2 hξ.1.ne')] at h2
    exact h2
  have hη_exp : Real.exp (-η) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [hη.1]
  have hη_sq : (η - 1) ^ 2 ≤ t ^ 2 := by
    have h1 : 0 ≤ η - 1 := by linarith [hη.1]
    have h2 : η - 1 ≤ t := by linarith [hη.2, hξ.2]
    nlinarith
  have hξ_sub : ξ - 1 ≤ t := by linarith [hξ.2]
  have hφ_upper : φ (1 + t) - φ 1 ≤ c₀ * t ^ 3 := by
    have h1 : φ (1 + t) - φ 1 = deriv φ ξ * t := by
      have hs := hslope1.symm
      rw [show (1 + t - 1 : ℝ) = t by ring, div_eq_iff ht_pos.ne'] at hs
      exact hs
    rw [h1, hderiv_ξ]
    have hbound1 : c₀ * ((η - 1) ^ 2 * Real.exp (-η)) ≤ c₀ * t ^ 2 :=
      mul_le_mul_of_nonneg_left
        (calc (η - 1) ^ 2 * Real.exp (-η) ≤ t ^ 2 * 1 :=
              mul_le_mul hη_sq hη_exp (Real.exp_pos _).le (sq_nonneg t)
          _ = t ^ 2 := mul_one _) hc0_pos.le
    have hbound2 : c₀ * ((η - 1) ^ 2 * Real.exp (-η)) * (ξ - 1) ≤ c₀ * t ^ 2 * t :=
      mul_le_mul hbound1 hξ_sub (by linarith [hξ.1]) (by positivity)
    have ht_le_1 : t ≤ 1 := by linarith
    calc c₀ * ((η - 1) ^ 2 * Real.exp (-η)) * (ξ - 1) * t
        ≤ (c₀ * t ^ 2 * t) * t := mul_le_mul_of_nonneg_right hbound2 ht_pos.le
      _ = (c₀ * t ^ 3) * t := by ring
      _ ≤ (c₀ * t ^ 3) * 1 := mul_le_mul_of_nonneg_left ht_le_1 (by positivity)
      _ = c₀ * t ^ 3 := mul_one _
  have hlower : c / 2 * t ^ 2 ≤ φ (1 + t) - φ 1 := by
    have heq : ‖1 + t - 1‖ = t := by simp [abs_of_pos ht_pos]
    have hsub : 1 + t - 1 = t := by ring
    rw [hsub] at hq_le
    linarith
  have hcontra : c / 2 * t ^ 2 ≤ c₀ * t ^ 3 := hlower.trans hφ_upper
  have hmul_div : c / 2 ≤ c₀ * t := by
    have hsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    nlinarith
  have hct : c₀ * t ≤ c / 4 := by
    calc c₀ * t ≤ c₀ * (c / (4 * c₀)) := mul_le_mul_of_nonneg_left ht_le_c hc0_pos.le
      _ = c / 4 := by field_simp [hc0_pos.ne']
  linarith

/-! ### Lemma 3 (`lem:g-signs`): Signs of `∂φ/∂σ` and `∂²φ/(∂n ∂σ)` -/

/-- Exact `σ`-derivative of `customerSubproblemObj`:
`∂φ/∂σ = (∂h/∂σ) * A(n; σ)`. -/
theorem hasDerivAt_customerSubproblemObj_sigma {m : ℕ} (d : ℝ) {h : ℝ → ℝ → ℝ} (q : Fin m → ℝ)
    (g : Fin m → ℝ) {σ n : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ) (hn : 0 ≤ n) :
    HasDerivAt (fun s ↦ customerSubproblemObj d h q g s n)
      (deriv (fun s ↦ h n s) σ * customerSumA h q g σ n) σ := by
  have hhd := (hh.2.2.2.2.1 n hn σ hσ).1.hasDerivAt
  have hne : h n σ ≠ 0 := (hh.1 σ hσ n hn).ne'
  have hterm : ∀ i : Fin m, HasDerivAt (fun s ↦ h n s * normalLoss (g i / h n s))
      (deriv (fun s ↦ h n s) σ * gaussianPDFReal 0 1 (g i / h n σ)) σ := fun i ↦ by
    have hdiv : HasDerivAt (fun s ↦ g i / h n s)
        (-(g i * deriv (fun s ↦ h n s) σ) / (h n σ) ^ 2) σ :=
      ((hasDerivAt_const σ (g i)).div hhd hne).congr_deriv (by ring)
    have hcomp0 := (hasDerivAt_normalLoss (g i / h n σ)).comp σ hdiv
    have hcomp : HasDerivAt (fun s ↦ normalLoss (g i / h n s))
        (cdf (gaussianReal 0 1) (g i / h n σ) *
          (-(g i * deriv (fun s ↦ h n s) σ) / (h n σ) ^ 2)) σ := by
      simpa only [Function.comp_def] using hcomp0
    refine (hhd.mul hcomp).congr_deriv ?_
    have hpsi := normalLoss_sub_mul_cdf (g i / h n σ)
    calc deriv (fun s ↦ h n s) σ * normalLoss (g i / h n σ) +
          h n σ * (cdf (gaussianReal 0 1) (g i / h n σ) *
            (-(g i * deriv (fun s ↦ h n s) σ) / (h n σ) ^ 2))
        = deriv (fun s ↦ h n s) σ *
            (normalLoss (g i / h n σ) -
              g i / h n σ * cdf (gaussianReal 0 1) (g i / h n σ)) := by
          field_simp [hne]; ring
      _ = deriv (fun s ↦ h n s) σ * gaussianPDFReal 0 1 (g i / h n σ) := by rw [hpsi]
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin m, q i * (h n s * normalLoss (g i / h n s)))
      (∑ i : Fin m, q i *
        (deriv (fun s ↦ h n s) σ * gaussianPDFReal 0 1 (g i / h n σ))) σ :=
    HasDerivAt.fun_sum fun i _ ↦ (hterm i).const_mul (q i)
  have heq : (fun s ↦ d * n + ∑ i : Fin m, q i * (h n s * normalLoss (g i / h n s))) =
      fun s ↦ customerSubproblemObj d h q g s n := by
    ext s
    simp only [customerSubproblemObj_def, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [← heq]
  refine (hsum.const_add (d * n)).congr_deriv ?_
  rw [customerSumA_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Lemma 3 (`lem:g-signs`) part (i): `∂φ/∂σ(n; σ) > 0` for all `n ≥ 0` and `σ > 0`. -/
theorem deriv_customerSubproblemObj_sigma_pos {m : ℕ} [Nonempty (Fin m)] (d : ℝ) {h : ℝ → ℝ → ℝ}
    {q : Fin m → ℝ} (g : Fin m → ℝ) {σ n : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ)
    (hn : 0 ≤ n) (hq : ∀ i, 0 < q i) :
    0 < deriv (fun s ↦ customerSubproblemObj d h q g s n) σ := by
  rw [(hasDerivAt_customerSubproblemObj_sigma d q g hh hσ hn).deriv]
  exact mul_pos (hh.2.2.2.2.1 n hn σ hσ).2 (customerSumA_pos h hq g σ n)

/-- Exact mixed-partial derivative formula for `∂/∂n (∂φ/∂σ)` on `[0, ∞)`, proved unconditionally
without restricting the sign of `g i` (using `g i ^ 2 ≥ 0`). -/
theorem hasDerivWithinAt_derivSigma_n {m : ℕ} (d : ℝ) {h : ℝ → ℝ → ℝ} (q : Fin m → ℝ)
    (g : Fin m → ℝ) {σ n : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ) (hn : 0 ≤ n) :
    HasDerivWithinAt (fun t ↦ deriv (fun s ↦ customerSubproblemObj d h q g s t) σ)
      (deriv (fun t ↦ deriv (fun s ↦ h t s) σ) n * customerSumA h q g σ n +
        (deriv (fun s ↦ h n s) σ * derivWithin (fun t ↦ h t σ) (Set.Ici 0) n / h n σ) *
          customerSumB h q g σ n) (Set.Ici 0) n := by
  have hhd_mix : HasDerivWithinAt (fun t ↦ deriv (fun s ↦ h t s) σ)
      (deriv (fun t ↦ deriv (fun s ↦ h t s) σ) n) (Set.Ici 0) n :=
    (hh.2.2.2.2.2 n hn σ hσ).1.hasDerivAt.hasDerivWithinAt
  have hhd_n := hasDerivWithinAt_learningStdDev hh hσ hn
  have hne : h n σ ≠ 0 := (hh.1 σ hσ n hn).ne'
  have hA : HasDerivWithinAt (fun t ↦ customerSumA h q g σ t)
      ((derivWithin (fun t ↦ h t σ) (Set.Ici 0) n / h n σ) * customerSumB h q g σ n)
      (Set.Ici 0) n := by
    have hterm : ∀ i : Fin m, HasDerivWithinAt (fun t ↦ gaussianPDFReal 0 1 (g i / h t σ))
        (gaussianPDFReal 0 1 (g i / h n σ) * (g i / h n σ) ^ 2 *
          (derivWithin (fun t ↦ h t σ) (Set.Ici 0) n / h n σ)) (Set.Ici 0) n := fun i ↦ by
      have hdiv : HasDerivWithinAt (fun t ↦ g i / h t σ)
          (-(g i * derivWithin (fun t ↦ h t σ) (Set.Ici 0) n) / (h n σ) ^ 2) (Set.Ici 0) n :=
        ((hasDerivWithinAt_const n (Set.Ici 0) (g i)).div hhd_n hne).congr_deriv (by ring)
      have hpdf : HasDerivAt (gaussianPDFReal 0 1)
          (-(g i / h n σ) * gaussianPDFReal 0 1 (g i / h n σ)) (g i / h n σ) := by
        simpa [sub_zero, NNReal.coe_one, div_one] using
          TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (g i / h n σ)
      refine (hpdf.comp_hasDerivWithinAt n hdiv).congr_deriv ?_
      field_simp [hne]
    have hsum := HasDerivWithinAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦
      (hterm i).const_mul (q i)
    have heq : (fun t ↦ ∑ i : Fin m, q i * gaussianPDFReal 0 1 (g i / h t σ)) =
        fun t ↦ customerSumA h q g σ t := rfl
    rw [heq] at hsum
    refine hsum.congr_deriv ?_
    rw [customerSumB_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hprod := hhd_mix.mul hA
  refine (hprod.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun t ht ↦
      (hasDerivAt_customerSubproblemObj_sigma d q g hh hσ ht).deriv)
    (hasDerivAt_customerSubproblemObj_sigma d q g hh hσ hn).deriv).congr_deriv ?_
  ring

/-- Lemma 3 (`lem:g-signs`) part (ii): `∂/∂n (∂φ/∂σ)(n; σ) < 0` for all `n ≥ 0` and `σ > 0`. -/
theorem derivWithin_derivSigma_n_neg {m : ℕ} [Nonempty (Fin m)] (d : ℝ) {h : ℝ → ℝ → ℝ}
    {q : Fin m → ℝ} (g : Fin m → ℝ) {σ n : ℝ} (hh : IsLearningStdDev h) (hσ : 0 < σ)
    (hn : 0 ≤ n) (hq : ∀ i, 0 < q i) :
    derivWithin (fun t ↦ deriv (fun s ↦ customerSubproblemObj d h q g s t) σ) (Set.Ici 0) n <
      0 := by
  rw [(hasDerivWithinAt_derivSigma_n d q g hh hσ hn).derivWithin (uniqueDiffOn_Ici 0 n hn)]
  have h1 : deriv (fun t ↦ deriv (fun s ↦ h t s) σ) n * customerSumA h q g σ n < 0 :=
    mul_neg_of_neg_of_pos (hh.2.2.2.2.2 n hn σ hσ).2 (customerSumA_pos h hq g σ n)
  have h2 : (deriv (fun s ↦ h n s) σ * derivWithin (fun t ↦ h t σ) (Set.Ici 0) n / h n σ) *
      customerSumB h q g σ n ≤ 0 := by
    have hh'_neg := derivWithin_learningStdDev_neg hh hσ hn
    have hs_pos := (hh.2.2.2.2.1 n hn σ hσ).2
    have hh_pos := hh.1 σ hσ n hn
    have hB_nn := customerSumB_nonneg h (fun i ↦ (hq i).le) g σ n
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs_pos.le hh'_neg.le)
        hh_pos.le)
      hB_nn
  linarith

end Papers.arxiv_2609_37489
