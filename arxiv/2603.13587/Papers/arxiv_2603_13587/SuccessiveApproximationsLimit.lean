module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.SuccessiveApproximationsConvergence
public import Papers.arxiv_2603_13587.SufficientOptimality
public import Papers.arxiv_2603_13587.UniformOmegaBounds
public import Papers.arxiv_2603_13587.Witness

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Subsequence Convergence of Algorithm 1 and Global Optimality (Theorem 4.1, Corollary 5.1)

Completes Steps 4 and 5 of Theorem 4.1 (`main.tex:671-948`) —
Arzelà–Ascoli extraction of uniformly convergent subsequences `(u^{(k_j)}, x^{(k_j)}, p^{(k_j)})`
and passage to the limit in the maximum condition and forward-backward equations — wires
Corollary 5.1 (`main.tex:1077-1132`) directly to the limit triple of Algorithm 1, and proves
joint non-vacuity of Theorem 4.1 and Corollary 5.1 on a non-degenerate 2D SSM problem under
standard Lean axioms.

## Main declarations

* `exists_subseq_ssmIter_uniform`: Step 4 Arzelà–Ascoli extraction of uniformly convergent
  subsequences for controls, states, and adjoints.
* `thm_conv_max_prin`: Theorem 4.1, subsequence convergence of
  Algorithm 1 to a triple `(u*, x*, p*)` solving the forward-backward system and satisfying
  the maximum condition Eq. (3.5) for all `t ∈ [0, T]`.
* `cor_ssm_limit_isOptimalPair`, `cor_ssm_global_optimality`: Corollary 5.1
  (`main.tex:1077-1083`), global optimality of the limit pair produced by Theorem 4.1.
* `exists_nondegenerate_cor_ssm_global_optimality`: joint non-vacuity witness for Theorem 4.1
  and Corollary 5.1 on a concrete 2D SSM problem.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`):
Theorem 4.1 (Steps 4–5, `main.tex:671-678, 881-948`) and Corollary 5.1 (`main.tex:1077-1132`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal Interval InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Step 4: Arzelà–Ascoli Subsequence Extraction (`main.tex:881-907`) -/

section SubsequenceExtraction

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

private lemma exists_subseq_uniform_of_equicont_compact {K E : Type*} [MetricSpace K]
    [CompactSpace K] [MetricSpace E] (f : ℕ → C(K, E))
    (heq : Equicontinuous fun k ↦ ⇑(f k))
    (hpt : ∀ x : K, ∃ Q : Set E, IsCompact Q ∧ ∀ k : ℕ, f k x ∈ Q) :
    ∃ (φ : ℕ → ℕ) (g : C(K, E)), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 g) := by
  have hcomp : IsCompact (closure (Set.range f)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous heq hpt
  obtain ⟨g, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure (Set.mem_range_self k)
  exact ⟨φ, g, hφ, hlim⟩

private lemma equicontinuous_of_metric_eps_delta {K E : Type*} [MetricSpace K] [MetricSpace E]
    (f : ℕ → K → E)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ k x y, dist x y < δ → dist (f k x) (f k y) < ε) :
    Equicontinuous f := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h ε hε
  exact ⟨δ, hδ, fun y hy k ↦ hbound k x y (dist_comm y x ▸ hy)⟩

private lemma tendsto_continuousMap_iff_uniform {K E : Type*} [TopologicalSpace K]
    [CompactSpace K] [MetricSpace E] {f : ℕ → C(K, E)} {g : C(K, E)}
    (h : Tendsto f atTop (𝓝 g)) :
    ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ x : K, dist (f j x) (g x) < ε := by
  intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp h ε hε
  refine ⟨J, fun j hj x ↦ ?_⟩
  exact (ContinuousMap.dist_apply_le_dist x).trans_lt (hJ j hj)

/-- Uniform convergence of a strictly increasing subsequence `(u^{(φ j)}, x^{(φ j)}, p^{(φ j)})` of
Algorithm 1 to `(u_star, x_star, p_star)` on `[0, T]` and `[0, T] × Ω`, with continuous
`U`-valued limit control `u_star`. -/
def IsSSMUniformSubseq (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B)
    (φ : ℕ → ℕ) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) : Prop :=
  StrictMono φ ∧
  ContinuousOn u_star (Icc 0 S.T) ∧
  (∀ t ∈ Icc 0 S.T, u_star t ∈ S.U) ∧
  (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 S.T,
    ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j) t - u_star t‖ < ε) ∧
  (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet,
    ‖ssmIterState S h u₀ hu₀_cont hu₀_U hlam (φ j) t ω - x_star t ω‖ < ε) ∧
  (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet,
    ‖ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam (φ j) t ω - p_star t ω‖ < ε)

theorem isSSMUniformSubseq_def (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hlam : 0 < constLambda S M_out M_A M_B)
    (φ : ℕ → ℕ) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) :
    IsSSMUniformSubseq S h u₀ hu₀_cont hu₀_U hlam φ u_star x_star p_star ↔
      StrictMono φ ∧
      ContinuousOn u_star (Icc 0 S.T) ∧
      (∀ t ∈ Icc 0 S.T, u_star t ∈ S.U) ∧
      (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 S.T,
        ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j) t - u_star t‖ < ε) ∧
      (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet,
        ‖ssmIterState S h u₀ hu₀_cont hu₀_U hlam (φ j) t ω - x_star t ω‖ < ε) ∧
      (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet,
        ‖ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam (φ j) t ω - p_star t ω‖ < ε) := by rfl

/-- Step 4 of Theorem 4.1 (`main.tex:881-907`): extract a strictly increasing subsequence `φ`
such that `u^{(φ j)}`, `u^{(φ j + 1)}`, `x^{(φ j)}`, and `p^{(φ j)}` converge uniformly on
`[0, T]` and `[0, T] × Ω` to continuous limits `u_star`, `x_star`, and `p_star`. -/
theorem exists_subseq_ssmIter_uniform_repaired (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hβ : constBeta0 S M_out M_A M_B < S.β) :
    let hlam := constLambda_pos_of_constBeta0_lt S h hβ
    ∃ (φ : ℕ → ℕ) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
      (x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)),
      IsSSMUniformSubseq S h u₀ hu₀_cont hu₀_U hlam φ u_star x_star p_star ∧
      ContinuousOn (Function.uncurry x_star) (Icc 0 S.T ×ˢ univ) ∧
      ContinuousOn (Function.uncurry p_star) (Icc 0 S.T ×ˢ univ) ∧
      (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 S.T,
        ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j + 1) t - u_star t‖ < ε) := by
  intro hlam
  have : CompactSpace (Icc (0 : ℝ) S.T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace ↥S.ΩSet := isCompact_iff_compactSpace.mp h.isCompact_omega
  let uSeq : ℕ → C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin m)) := fun k ↦
    ⟨fun t ↦ ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t.1,
      (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k).comp_continuous
        continuous_subtype_val fun t ↦ t.2⟩
  have hu_eq : Equicontinuous fun k ↦ ⇑(uSeq k) := by
    refine equicontinuous_of_metric_eps_delta (fun k ↦ ⇑(uSeq k)) fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hbd⟩ := equicont_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam ε hε
    exact ⟨δ, hδ, fun k t s hts ↦ by
      rw [dist_eq_norm]
      exact hbd k t.1 t.2 s.1 s.2 (by simpa only [Subtype.dist_eq, Real.dist_eq] using hts)⟩
  obtain ⟨φ₁, uC, hφ₁, huC_lim⟩ := exists_subseq_uniform_of_equicont_compact uSeq hu_eq
    fun t ↦ ⟨S.U, h.isCompact_U, fun k ↦ mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam k t.1 t.2⟩
  obtain ⟨L_X, hL_X_nn, hX_lip⟩ := norm_ssmForwardSol_sub_prod_le S h
  let xSeq : ℕ → C(Icc (0 : ℝ) S.T × ↥S.ΩSet, EuclideanSpace ℝ (Fin n)) := fun j ↦
    ⟨fun q ↦ ssmForwardSol S h (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ₁ j))
        (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ₁ j)) q.2.1 q.1.1,
      (continuousOn_ssmForwardSol_prod S h
        (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ₁ j))).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
        fun q ↦ ⟨q.1.2, S.hΩ_sub q.2.2⟩⟩
  have hx_eq : Equicontinuous fun j ↦ ⇑(xSeq j) := by
    refine equicontinuous_of_metric_eps_delta (fun j ↦ ⇑(xSeq j)) fun ε hε ↦
      ⟨ε / (L_X + 1), by positivity, fun j q₁ q₂ hq ↦ ?_⟩
    rw [dist_eq_norm]
    have hlip := hX_lip _ (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ₁ j))
      (q₁.1.1, q₁.2.1) ⟨q₁.1.2, q₁.2.2⟩ (q₂.1.1, q₂.2.1) ⟨q₂.1.2, q₂.2.2⟩
    have hdist_eq : dist (q₁.1.1, q₁.2.1) (q₂.1.1, q₂.2.1) = dist q₁ q₂ := rfl
    rw [hdist_eq] at hlip
    calc ‖xSeq j q₁ - xSeq j q₂‖ ≤ L_X * dist q₁ q₂ := hlip
      _ ≤ L_X * (ε / (L_X + 1)) := mul_le_mul_of_nonneg_left hq.le hL_X_nn
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  obtain ⟨φ₂, xC, hφ₂, hxC_lim⟩ := exists_subseq_uniform_of_equicont_compact xSeq hx_eq
    fun q ↦ ⟨Metric.closedBall 0 (constMX S M_A M_B), isCompact_closedBall _ _, fun j ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_ssmForwardSol_le_constMX S h
        (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ₁ j)) q.2.2 q.1.1 q.1.2⟩
  obtain ⟨L_P, hL_P_nn, hP_lip⟩ := norm_ssmAdjointSol_sub_prod_le S h
  let pSeq : ℕ → C(Icc (0 : ℝ) S.T × ↥S.ΩSet, EuclideanSpace ℝ (Fin n)) := fun j ↦
    ⟨fun q ↦ ssmAdjointSol S h (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ₁ (φ₂ j)))
        (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ₁ (φ₂ j))) q.2.1 q.1.1,
      (continuousOn_ssmAdjointSol_prod S h
        (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ₁ (φ₂ j)))).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
        fun q ↦ ⟨q.1.2, S.hΩ_sub q.2.2⟩⟩
  have hp_eq : Equicontinuous fun j ↦ ⇑(pSeq j) := by
    refine equicontinuous_of_metric_eps_delta (fun j ↦ ⇑(pSeq j)) fun ε hε ↦
      ⟨ε / (L_P + 1), by positivity, fun j q₁ q₂ hq ↦ ?_⟩
    rw [dist_eq_norm]
    have hlip := hP_lip _
      (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ₁ (φ₂ j)))
      (q₁.1.1, q₁.2.1) ⟨q₁.1.2, q₁.2.2⟩ (q₂.1.1, q₂.2.1) ⟨q₂.1.2, q₂.2.2⟩
    have hdist_eq : dist (q₁.1.1, q₁.2.1) (q₂.1.1, q₂.2.1) = dist q₁ q₂ := rfl
    rw [hdist_eq] at hlip
    calc ‖pSeq j q₁ - pSeq j q₂‖ ≤ L_P * dist q₁ q₂ := hlip
      _ ≤ L_P * (ε / (L_P + 1)) := mul_le_mul_of_nonneg_left hq.le hL_P_nn
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  obtain ⟨φ₃, pC, hφ₃, hpC_lim⟩ := exists_subseq_uniform_of_equicont_compact pSeq hp_eq
    fun q ↦ ⟨Metric.closedBall 0 (constMP S M_out M_A M_B), isCompact_closedBall _ _, fun j ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_ssmAdjointSol_le_constMP S h
        (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ₁ (φ₂ j)))
        q.2.2 q.1.1 q.1.2⟩
  let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  let proj := Set.projIcc (0 : ℝ) S.T S.hT.le
  let u_star : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ uC (proj t)
  let x_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n) := fun t ω ↦ xC (proj t, ω)
  let p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n) := fun t ω ↦ pC (proj t, ω)
  have hu_lim : Tendsto (uSeq ∘ φ) atTop (𝓝 uC) :=
    huC_lim.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hx_lim : Tendsto (xSeq ∘ φ₂ ∘ φ₃) atTop (𝓝 xC) := hxC_lim.comp hφ₃.tendsto_atTop
  have hu_unif : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 S.T,
      ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j) t - u_star t‖ < ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := tendsto_continuousMap_iff_uniform hu_lim ε hε
    refine ⟨J, fun j hj t ht ↦ ?_⟩
    simpa only [u_star, proj, Set.projIcc_of_mem S.hT.le ht, Function.comp_apply, uSeq,
      ContinuousMap.coe_mk, dist_eq_norm] using hJ j hj ⟨t, ht⟩
  have hu_succ_unif : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 S.T,
      ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j + 1) t - u_star t‖ < ε := by
    intro ε hε
    obtain ⟨J₁, hJ₁⟩ := hu_unif (ε / 2) (by linarith)
    obtain ⟨K, hK⟩ := tendsto_uniform_ssmIterControl_diff S h u₀ hu₀_cont hu₀_U hlam hβ
      (ε / 2) (by linarith)
    refine ⟨max J₁ K, fun j hj t ht ↦ ?_⟩
    have hj1 : J₁ ≤ j := (le_max_left _ _).trans hj
    have hjk : K ≤ φ j := ((le_max_right _ _).trans hj).trans (hφ.id_le j)
    calc ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j + 1) t - u_star t‖
        ≤ ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j + 1) t -
            ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j) t‖ +
          ‖ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j) t - u_star t‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hK (φ j) hjk t ht) (hJ₁ j hj1 t ht)
      _ = ε := add_halves ε
  have hx_unif : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet,
      ‖ssmIterState S h u₀ hu₀_cont hu₀_U hlam (φ j) t ω - x_star t ω‖ < ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := tendsto_continuousMap_iff_uniform hx_lim ε hε
    refine ⟨J, fun j hj t ht ω ↦ ?_⟩
    rw [ssmIterState_apply]
    simpa only [x_star, proj, Set.projIcc_of_mem S.hT.le ht, Function.comp_apply, xSeq,
      ContinuousMap.coe_mk, dist_eq_norm, φ] using hJ j hj (⟨t, ht⟩, ω)
  have hp_unif : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet,
      ‖ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam (φ j) t ω - p_star t ω‖ < ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := tendsto_continuousMap_iff_uniform hpC_lim ε hε
    refine ⟨J, fun j hj t ht ω ↦ ?_⟩
    rw [ssmIterAdjoint_apply]
    simpa only [p_star, proj, Set.projIcc_of_mem S.hT.le ht, Function.comp_apply, pSeq,
      ContinuousMap.coe_mk, dist_eq_norm, φ] using hJ j hj (⟨t, ht⟩, ω)
  have hu_mem : ∀ t ∈ Icc 0 S.T, u_star t ∈ S.U := fun t ht ↦ by
    have hpt_lim : Tendsto (fun j ↦ ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j) t)
        atTop (𝓝 (u_star t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨J, hJ⟩ := hu_unif ε hε
      exact ⟨J, fun j hj ↦ by rw [dist_eq_norm]; exact hJ j hj t ht⟩
    exact h.isCompact_U.isClosed.mem_of_tendsto hpt_lim
      (Eventually.of_forall fun j ↦ mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j) t ht)
  refine ⟨φ, u_star, x_star, p_star,
    ⟨hφ, (uC.continuous.comp continuous_projIcc).continuousOn, hu_mem, hu_unif, hx_unif, hp_unif⟩,
    (xC.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)).continuousOn,
    (pC.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)).continuousOn,
    hu_succ_unif⟩

/-- Step 4 of Theorem 4.1 (`main.tex:881-907`): `SSMMainAssumption` specialization of
`exists_subseq_ssmIter_uniform_repaired`. -/
theorem exists_subseq_ssmIter_uniform (h : SSMMainAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hβ : constBeta0 S M_out M_A M_B < S.β) :
    let hlam := constLambda_pos_of_constBeta0_lt S h.toRepaired hβ
    ∃ (φ : ℕ → ℕ) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
      (x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)),
      IsSSMUniformSubseq S h.toRepaired u₀ hu₀_cont hu₀_U hlam φ u_star x_star p_star ∧
      ContinuousOn (Function.uncurry x_star) (Icc 0 S.T ×ˢ univ) ∧
      ContinuousOn (Function.uncurry p_star) (Icc 0 S.T ×ˢ univ) ∧
      (∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Icc 0 S.T,
        ‖ssmIterControl S h.toRepaired u₀ hu₀_cont hu₀_U hlam (φ j + 1) t - u_star t‖ < ε) :=
  exists_subseq_ssmIter_uniform_repaired S h.toRepaired u₀ hu₀_cont hu₀_U hβ

end SubsequenceExtraction

/-! ### 2. Step 5: Passing to the Limit & Theorem 4.1 (`main.tex:671-678, 909-948`) -/

section LimitPassage

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

private lemma tendsto_ssmHamiltonian_of_pointwise (h : SSMRepairedAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T)
    {x_seq p_seq : ℕ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    {x_lim p_lim : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    {u_seq : ℕ → EuclideanSpace ℝ (Fin m)} {u_lim : EuclideanSpace ℝ (Fin m)}
    (hx_c : ∀ j, Continuous (x_seq j))
    (hp_c : ∀ j, Continuous (p_seq j))
    (hx_bd : ∀ j ω, ‖x_seq j ω‖ ≤ constMX S M_A M_B)
    (hp_bd : ∀ j ω, ‖p_seq j ω‖ ≤ constMP S M_out M_A M_B)
    (hu_mem : ∀ j, u_seq j ∈ S.U) (hu_lim_mem : u_lim ∈ S.U)
    (hx_lim : ∀ ω, Tendsto (fun j ↦ x_seq j ω) atTop (𝓝 (x_lim ω)))
    (hp_lim : ∀ ω, Tendsto (fun j ↦ p_seq j ω) atTop (𝓝 (p_lim ω)))
    (hu_lim : Tendsto u_seq atTop (𝓝 u_lim)) :
    Tendsto (fun j ↦ ssmHamiltonian S (x_seq j) (p_seq j) (u_seq j) t) atTop
      (𝓝 (ssmHamiltonian S x_lim p_lim u_lim t)) := by
  have : IsProbabilityMeasure S.μ := S.isProb
  obtain ⟨R_U, hR_U⟩ := h.isCompact_U.exists_bound_of_continuousOn continuousOn_id
  let R_U' := max R_U 0
  let B : ℝ := constMP S M_out M_A M_B * (M_A * constMX S M_A M_B + M_B) +
    S.α * (‖S.C‖ * constMX S M_A M_B + M_out) ^ 2 + S.β * R_U' ^ 2
  have hmeas : ∀ j, AEStronglyMeasurable (fun ω : ↥S.ΩSet ↦
      ⟪p_seq j ω, matVec (S.A t ω.val (u_seq j)) (x_seq j ω) + S.B t ω.val (u_seq j)⟫_ℝ -
        S.α * ‖matVec S.C (x_seq j ω) - ssmTargetAt S ω.val t‖ ^ 2 -
        S.β * ‖u_seq j‖ ^ 2) S.μ := fun j ↦ by
    have hA_c : Continuous (fun ω : ↥S.ΩSet ↦ S.A t ω.val (u_seq j)) :=
      h.continuous_A.comp_continuous
        (continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const))
        fun ω ↦ ⟨ht, S.hΩ_sub ω.prop, hu_mem j⟩
    have hB_c : Continuous (fun ω : ↥S.ΩSet ↦ S.B t ω.val (u_seq j)) :=
      h.continuous_B.comp_continuous
        (continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const))
        fun ω ↦ ⟨ht, S.hΩ_sub ω.prop, hu_mem j⟩
    have hF_c : Continuous (fun ω : ↥S.ΩSet ↦ ssmTargetAt S ω.val t) :=
      (continuousOn_ssmTargetAt_prod h).comp_continuous
        (continuous_const.prodMk continuous_subtype_val) fun ω ↦ ⟨ht, S.hΩ_sub ω.prop⟩
    have hcont : Continuous (fun ω : ↥S.ΩSet ↦
        ⟪p_seq j ω, matVec (S.A t ω.val (u_seq j)) (x_seq j ω) + S.B t ω.val (u_seq j)⟫_ℝ -
          S.α * ‖matVec S.C (x_seq j ω) - ssmTargetAt S ω.val t‖ ^ 2 - S.β * ‖u_seq j‖ ^ 2) :=
      ((continuous_inner.comp ((hp_c j).prodMk
        ((continuous_matVec.comp (hA_c.prodMk (hx_c j))).add hB_c))).sub
        (continuous_const.mul
          (((continuous_matVec.comp (continuous_const.prodMk (hx_c j))).sub hF_c).norm.pow 2))).sub
        continuous_const
    exact hcont.aestronglyMeasurable
  have hbound : ∀ j, ∀ᵐ ω ∂S.μ,
      ‖⟪p_seq j ω, matVec (S.A t ω.val (u_seq j)) (x_seq j ω) + S.B t ω.val (u_seq j)⟫_ℝ -
        S.α * ‖matVec S.C (x_seq j ω) - ssmTargetAt S ω.val t‖ ^ 2 -
        S.β * ‖u_seq j‖ ^ 2‖ ≤ B := fun j ↦ Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, show
      ⟪p_seq j ω, matVec (S.A t ω.val (u_seq j)) (x_seq j ω) + S.B t ω.val (u_seq j)⟫_ℝ -
        S.α * ‖matVec S.C (x_seq j ω) - ssmTargetAt S ω.val t‖ ^ 2 - S.β * ‖u_seq j‖ ^ 2 =
      ⟪p_seq j ω, matVec (S.A t ω.val (u_seq j)) (x_seq j ω) + S.B t ω.val (u_seq j)⟫_ℝ -
        (S.α * ‖matVec S.C (x_seq j ω) - ssmTargetAt S ω.val t‖ ^ 2 + S.β * ‖u_seq j‖ ^ 2) by ring]
    have h1 : |⟪p_seq j ω, matVec (S.A t ω.val (u_seq j)) (x_seq j ω) +
        S.B t ω.val (u_seq j)⟫_ℝ| ≤
        constMP S M_out M_A M_B * (M_A * constMX S M_A M_B + M_B) := by
      refine (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hp_bd j ω) ?_ (norm_nonneg _) h.constMP_nonneg)
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_matVec_le _ _).trans (mul_le_mul
          (h.bound_A t ht ω.val (S.hΩ_sub ω.prop) (u_seq j) (hu_mem j))
          (hx_bd j ω) (norm_nonneg _) h.hM_A_pos.le))
        (h.bound_B t ht ω.val (S.hΩ_sub ω.prop) (u_seq j) (hu_mem j)))
    have hF_le : ‖ssmTargetAt S ω.val t‖ ≤ M_out := by
      rw [ssmTargetAt_of_mem S ω.val ht]
      exact (ContinuousMap.norm_coe_le_norm _ _).trans
        (h.bound_out _ (S.hF_maps (S.hΩ_sub ω.prop)))
    have h2 : |S.α * ‖matVec S.C (x_seq j ω) - ssmTargetAt S ω.val t‖ ^ 2 +
        S.β * ‖u_seq j‖ ^ 2| ≤
        S.α * (‖S.C‖ * constMX S M_A M_B + M_out) ^ 2 + S.β * R_U' ^ 2 := by
      rw [abs_of_nonneg (by have := S.hα.le; have := S.hβ.le; positivity)]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ S.hα.le)
        (mul_le_mul_of_nonneg_left ?_ S.hβ.le)
      · exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
          ((norm_matVec_le _ _).trans (mul_le_mul_of_nonneg_left (hx_bd j ω) (norm_nonneg _)))
          hF_le)) 2
      · exact pow_le_pow_left₀ (norm_nonneg _)
          ((hR_U (u_seq j) (hu_mem j)).trans (le_max_left _ _)) 2
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [B]; ring))
  have hpt : ∀ᵐ ω ∂S.μ, Tendsto (fun j ↦
      ⟪p_seq j ω, matVec (S.A t ω.val (u_seq j)) (x_seq j ω) + S.B t ω.val (u_seq j)⟫_ℝ -
        S.α * ‖matVec S.C (x_seq j ω) - ssmTargetAt S ω.val t‖ ^ 2 - S.β * ‖u_seq j‖ ^ 2)
      atTop (𝓝 (⟪p_lim ω, matVec (S.A t ω.val u_lim) (x_lim ω) + S.B t ω.val u_lim⟫_ℝ -
        S.α * ‖matVec S.C (x_lim ω) - ssmTargetAt S ω.val t‖ ^ 2 - S.β * ‖u_lim‖ ^ 2)) :=
    Eventually.of_forall fun ω ↦ by
      have hu_w : Tendsto (fun j ↦ (t, ω.val, u_seq j)) atTop
          (𝓝[Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U] (t, ω.val, u_lim)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hu_lim),
            Eventually.of_forall fun j ↦ ⟨ht, S.hΩ_sub ω.prop, hu_mem j⟩⟩
      have hA_lim : Tendsto (fun j ↦ S.A t ω.val (u_seq j)) atTop (𝓝 (S.A t ω.val u_lim)) :=
        (h.continuous_A (t, ω.val, u_lim) ⟨ht, S.hΩ_sub ω.prop, hu_lim_mem⟩).tendsto.comp hu_w
      have hB_lim : Tendsto (fun j ↦ S.B t ω.val (u_seq j)) atTop (𝓝 (S.B t ω.val u_lim)) :=
        (h.continuous_B (t, ω.val, u_lim) ⟨ht, S.hΩ_sub ω.prop, hu_lim_mem⟩).tendsto.comp hu_w
      have h1 := (hp_lim ω).inner (𝕜 := ℝ)
        (((continuous_matVec.tendsto _).comp (hA_lim.prodMk_nhds (hx_lim ω))).add hB_lim)
      have h2 : Tendsto (fun j ↦
          S.α * ‖matVec S.C (x_seq j ω) - ssmTargetAt S ω.val t‖ ^ 2) atTop
          (𝓝 (S.α * ‖matVec S.C (x_lim ω) - ssmTargetAt S ω.val t‖ ^ 2)) := by
        simpa only [Function.comp_def] using
          ((((continuous_matVec.tendsto (S.C, x_lim ω)).comp
            (tendsto_const_nhds.prodMk_nhds (hx_lim ω))).sub
              tendsto_const_nhds).norm.pow 2).const_mul S.α
      simpa only [Function.comp_def] using (h1.sub h2).sub ((hu_lim.norm.pow 2).const_mul S.β)
  simp_rw [ssmHamiltonian_apply]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ B) hmeas (integrable_const B) hbound hpt

private lemma eqOn_ssmForwardSol_of_limit (h : SSMRepairedAssumption S M_out M_A M_B)
    {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_seq_cont : ∀ j, ContinuousOn (u_seq j) (Icc 0 S.T))
    (hu_seq_U : ∀ j, ∀ t ∈ Icc 0 S.T, u_seq j t ∈ S.U)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u_star (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u_star t ∈ S.U)
    {x_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hu_lim : ∀ t ∈ Icc 0 S.T, Tendsto (fun j ↦ u_seq j t) atTop (𝓝 (u_star t)))
    (hx_lim : ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet,
      Tendsto (fun j ↦ ssmForwardSol S h (u_seq j)
        (isAdmissibleControl_of_continuousOn (hu_seq_cont j) (hu_seq_U j)) ω.val t)
        atTop (𝓝 (x_star t ω))) :
    let hu_star := isAdmissibleControl_of_continuousOn hu_cont hu_U
    ∀ ω : ↥S.ΩSet, ∀ t ∈ Icc 0 S.T,
      x_star t ω = ssmForwardSol S h u_star hu_star ω.val t := by
  intro hu_star ω
  have hω := S.hΩ_sub ω.prop
  let hu_seq : ∀ j, IsAdmissibleControl S.toEnsembleProblem (u_seq j) :=
    fun j ↦ isAdmissibleControl_of_continuousOn (hu_seq_cont j) (hu_seq_U j)
  have hint_eq : ∀ t ∈ Icc 0 S.T, x_star t ω = S.x₀ ω.val + ∫ s in (0 : ℝ)..t,
      (matVec (S.A s ω.val (u_star s)) (x_star s ω) + S.B s ω.val (u_star s)) := fun t ht ↦ by
    have hseq_eq : ∀ j, ssmForwardSol S h (u_seq j) (hu_seq j) ω.val t =
        S.x₀ ω.val + ∫ s in (0 : ℝ)..t,
          (matVec (S.A s ω.val (u_seq j s)) (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) +
            S.B s ω.val (u_seq j s)) :=
      fun j ↦ ssmForwardSol_eq_add_intervalIntegral S h (hu_seq j) hω t ht
    have hbound : ∀ j, ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) t →
        ‖matVec (S.A s ω.val (u_seq j s)) (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) +
          S.B s ω.val (u_seq j s)‖ ≤ M_A * constMX S M_A M_B + M_B := fun j ↦
      Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        have hsI : s ∈ Icc 0 S.T := ⟨hs.1.le, hs.2.trans ht.2⟩
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_matVec_le _ _).trans (mul_le_mul (h.bound_A s hsI ω.val hω _ (hu_seq_U j s hsI))
            (norm_ssmForwardSol_le_constMX S h (hu_seq j) ω.prop s hsI)
            (norm_nonneg _) h.hM_A_pos.le))
          (h.bound_B s hsI ω.val hω _ (hu_seq_U j s hsI)))
    have hmeas : ∀ j, AEStronglyMeasurable (fun s ↦
        matVec (S.A s ω.val (u_seq j s)) (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) +
          S.B s ω.val (u_seq j s)) (volume.restrict (uIoc (0 : ℝ) t)) := fun j ↦ by
      have hcont : ContinuousOn (fun s ↦
          matVec (S.A s ω.val (u_seq j s)) (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) +
            S.B s ω.val (u_seq j s)) (Icc 0 S.T) :=
        (continuous_matVec.comp_continuousOn
          ((h.continuous_A.comp (continuousOn_id.prodMk (continuousOn_const.prodMk (hu_seq_cont j)))
            fun s hs ↦ ⟨hs, hω, hu_seq_U j s hs⟩).prodMk
            (continuousOn_ssmForwardSol S h (hu_seq j) hω))).add
          (h.continuous_B.comp (continuousOn_id.prodMk (continuousOn_const.prodMk (hu_seq_cont j)))
            fun s hs ↦ ⟨hs, hω, hu_seq_U j s hs⟩)
      exact (hcont.mono (by
        rw [uIoc_of_le ht.1]; exact fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩)).aestronglyMeasurable
        measurableSet_uIoc
    have hpt : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) t →
        Tendsto (fun j ↦ matVec (S.A s ω.val (u_seq j s))
          (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) + S.B s ω.val (u_seq j s)) atTop
          (𝓝 (matVec (S.A s ω.val (u_star s)) (x_star s ω) + S.B s ω.val (u_star s))) :=
      Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        have hsI : s ∈ Icc 0 S.T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hu_w : Tendsto (fun j ↦ (s, ω.val, u_seq j s)) atTop
            (𝓝[Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U] (s, ω.val, u_star s)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hu_lim s hsI)),
              Eventually.of_forall fun j ↦ ⟨hsI, hω, hu_seq_U j s hsI⟩⟩
        have hA_l := (h.continuous_A (s, ω.val, u_star s) ⟨hsI, hω, hu_U s hsI⟩).tendsto.comp hu_w
        have hB_l := (h.continuous_B (s, ω.val, u_star s) ⟨hsI, hω, hu_U s hsI⟩).tendsto.comp hu_w
        exact ((continuous_matVec.tendsto _).comp (hA_l.prodMk_nhds (hx_lim s hsI ω))).add hB_l
    have hint_lim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M_A * constMX S M_A M_B + M_B) (Eventually.of_forall hmeas)
      (Eventually.of_forall hbound) intervalIntegrable_const hpt
    have hrhs_lim := hint_lim.const_add (S.x₀ ω.val)
    simp_rw [← hseq_eq] at hrhs_lim
    exact tendsto_nhds_unique (hx_lim t ht ω) hrhs_lim
  have hx_cont : ContinuousOn (fun t ↦ x_star t ω) (Icc 0 S.T) := by
    let L := M_A * constMX S M_A M_B + M_B
    have hL_nn : 0 ≤ L := add_nonneg (mul_nonneg h.hM_A_pos.le h.constMX_pos.le) h.hM_B_pos.le
    have hlip : ∀ t₁ ∈ Icc 0 S.T, ∀ t₂ ∈ Icc 0 S.T, ‖x_star t₁ ω - x_star t₂ ω‖ ≤ L * |t₁ - t₂| :=
      fun t₁ ht₁ t₂ ht₂ ↦ le_of_tendsto ((hx_lim t₁ ht₁ ω).sub (hx_lim t₂ ht₂ ω)).norm
        (Eventually.of_forall fun j ↦ norm_ssmForwardSol_sub_le S h (hu_seq j) ω.prop ht₁ ht₂)
    exact Metric.continuousOn_iff.mpr fun t ht ε hε ↦ ⟨ε / (L + 1), by positivity,
      fun s hs hst ↦ by
        rw [dist_eq_norm]; rw [Real.dist_eq] at hst
        calc ‖x_star s ω - x_star t ω‖ ≤ L * |s - t| := hlip s hs t ht
          _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hst.le hL_nn
          _ < ε := by
              rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
              nlinarith⟩
  have hf := ssmForwardField_caratheodory S h hu_star hω
  rw [ssmForwardSol_eq_forwardSol S h hu_star hω]
  exact hf.eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont hint_eq

private lemma eqOn_ssmAdjointSol_of_limit (h : SSMRepairedAssumption S M_out M_A M_B)
    {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_seq_cont : ∀ j, ContinuousOn (u_seq j) (Icc 0 S.T))
    (hu_seq_U : ∀ j, ∀ t ∈ Icc 0 S.T, u_seq j t ∈ S.U)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u_star (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u_star t ∈ S.U)
    {x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hu_lim : ∀ t ∈ Icc 0 S.T, Tendsto (fun j ↦ u_seq j t) atTop (𝓝 (u_star t)))
    (hx_lim : ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet,
      Tendsto (fun j ↦ ssmForwardSol S h (u_seq j)
        (isAdmissibleControl_of_continuousOn (hu_seq_cont j) (hu_seq_U j)) ω.val t)
        atTop (𝓝 (x_star t ω)))
    (hp_lim : ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet,
      Tendsto (fun j ↦ ssmAdjointSol S h (u_seq j)
        (isAdmissibleControl_of_continuousOn (hu_seq_cont j) (hu_seq_U j)) ω.val t)
        atTop (𝓝 (p_star t ω))) :
    let hu_star := isAdmissibleControl_of_continuousOn hu_cont hu_U
    ∀ ω : ↥S.ΩSet, ∀ t ∈ Icc 0 S.T,
      p_star t ω = ssmAdjointSol S h u_star hu_star ω.val t := by
  intro hu_star ω
  have hω := S.hΩ_sub ω.prop
  let hu_seq : ∀ j, IsAdmissibleControl S.toEnsembleProblem (u_seq j) :=
    fun j ↦ isAdmissibleControl_of_continuousOn (hu_seq_cont j) (hu_seq_U j)
  have hx_eq := eqOn_ssmForwardSol_of_limit S h hu_seq_cont hu_seq_U hu_cont hu_U hu_lim hx_lim ω
  let K_P : ℝ := M_A * constMP S M_out M_A M_B +
    2 * S.α * ‖S.C‖ * (‖S.C‖ * constMX S M_A M_B + M_out)
  have hKP_nn : 0 ≤ K_P := by
    have := h.hM_A_pos.le; have := h.constMP_nonneg; have := S.hα.le
    have := h.constMX_pos.le; have := h.hM_out_pos.le; positivity
  have hint_eq : ∀ t ∈ Icc 0 S.T, p_star t ω = 0 - ∫ s in t..S.T,
      (-matVec (S.A s ω.val (u_star s))ᵀ (p_star s ω) +
        (2 * S.α) • matVec S.Cᵀ
          (matVec S.C (ssmForwardSol S h u_star hu_star ω.val s) - ssmTargetAt S ω.val s)) :=
    fun t ht ↦ by
      have hseq_eq : ∀ j, ssmAdjointSol S h (u_seq j) (hu_seq j) ω.val t =
          0 - ∫ s in t..S.T, (-matVec (S.A s ω.val (u_seq j s))ᵀ
              (ssmAdjointSol S h (u_seq j) (hu_seq j) ω.val s) +
            (2 * S.α) • matVec S.Cᵀ
              (matVec S.C (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) -
                ssmTargetAt S ω.val s)) := fun j ↦ by
        rw [zero_sub]; exact ssmAdjointSol_eq_sub_intervalIntegral S h (hu_seq j) hω t ht
      have hbound : ∀ j, ∀ᵐ s ∂volume, s ∈ uIoc t S.T →
          ‖-matVec (S.A s ω.val (u_seq j s))ᵀ (ssmAdjointSol S h (u_seq j) (hu_seq j) ω.val s) +
            (2 * S.α) • matVec S.Cᵀ
              (matVec S.C (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) -
                ssmTargetAt S ω.val s)‖ ≤ K_P := fun j ↦
        Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le ht.2] at hs
          have hsI : s ∈ Icc 0 S.T := ⟨ht.1.trans hs.1.le, hs.2⟩
          have h1 : ‖-matVec (S.A s ω.val (u_seq j s))ᵀ
              (ssmAdjointSol S h (u_seq j) (hu_seq j) ω.val s)‖ ≤
              M_A * constMP S M_out M_A M_B := by
            rw [norm_neg]
            refine (norm_matVec_le _ _).trans ?_
            rw [norm_transpose_eq]
            exact mul_le_mul (h.bound_A s hsI ω.val hω _ (hu_seq_U j s hsI))
              (norm_ssmAdjointSol_le_constMP S h (hu_seq j) ω.prop s hsI)
              (norm_nonneg _) h.hM_A_pos.le
          have hF_le : ‖ssmTargetAt S ω.val s‖ ≤ M_out := by
            rw [ssmTargetAt_of_mem S ω.val hsI]
            exact (ContinuousMap.norm_coe_le_norm _ _).trans (h.bound_out _ (S.hF_maps hω))
          have h2 : ‖(2 * S.α) • matVec S.Cᵀ
              (matVec S.C (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) -
                ssmTargetAt S ω.val s)‖ ≤
              2 * S.α * ‖S.C‖ * (‖S.C‖ * constMX S M_A M_B + M_out) := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hα]), mul_assoc (2 * S.α)]
            refine mul_le_mul_of_nonneg_left ((norm_matVec_le _ _).trans ?_) (by linarith [S.hα])
            rw [norm_transpose_eq]
            exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
              ((norm_matVec_le _ _).trans (mul_le_mul_of_nonneg_left
                (norm_ssmForwardSol_le_constMX S h (hu_seq j) ω.prop s hsI) (norm_nonneg _)))
              hF_le)) (norm_nonneg _)
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
      have hmeas : ∀ j, AEStronglyMeasurable (fun s ↦
          -matVec (S.A s ω.val (u_seq j s))ᵀ (ssmAdjointSol S h (u_seq j) (hu_seq j) ω.val s) +
            (2 * S.α) • matVec S.Cᵀ
              (matVec S.C (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) -
                ssmTargetAt S ω.val s)) (volume.restrict (uIoc t S.T)) := fun j ↦ by
        have hAt_c : ContinuousOn (fun s ↦ (S.A s ω.val (u_seq j s))ᵀ) (Icc 0 S.T) := by
          have hc := transposeCLM.continuous.comp_continuousOn
            (h.continuous_A.comp
              (continuousOn_id.prodMk (continuousOn_const.prodMk (hu_seq_cont j)))
              fun s hs ↦ ⟨hs, hω, hu_seq_U j s hs⟩)
          simpa only [Function.comp_def, id_eq, transposeCLM_apply] using hc
        have hF_c : ContinuousOn (fun s ↦ ssmTargetAt S ω.val s) (Icc 0 S.T) :=
          (continuousOn_ssmTargetAt_prod h).comp
            (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hω⟩
        have hcont : ContinuousOn (fun s ↦
            -matVec (S.A s ω.val (u_seq j s))ᵀ (ssmAdjointSol S h (u_seq j) (hu_seq j) ω.val s) +
              (2 * S.α) • matVec S.Cᵀ
                (matVec S.C (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) -
                  ssmTargetAt S ω.val s)) (Icc 0 S.T) :=
          ((continuous_matVec.comp_continuousOn
            (hAt_c.prodMk (continuousOn_ssmAdjointSol S h (hu_seq j) hω))).neg).add
            ((continuous_matVec.comp_continuousOn (continuousOn_const.prodMk
              ((continuous_matVec.comp_continuousOn
                (continuousOn_const.prodMk (continuousOn_ssmForwardSol S h (hu_seq j) hω))).sub
                hF_c))).const_smul (2 * S.α))
        exact (hcont.mono (by
          rw [uIoc_of_le ht.2]; exact fun s hs ↦ ⟨ht.1.trans hs.1.le, hs.2⟩)).aestronglyMeasurable
          measurableSet_uIoc
      have hpt : ∀ᵐ s ∂volume, s ∈ uIoc t S.T →
          Tendsto (fun j ↦ -matVec (S.A s ω.val (u_seq j s))ᵀ
              (ssmAdjointSol S h (u_seq j) (hu_seq j) ω.val s) +
            (2 * S.α) • matVec S.Cᵀ
              (matVec S.C (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) -
                ssmTargetAt S ω.val s)) atTop
            (𝓝 (-matVec (S.A s ω.val (u_star s))ᵀ (p_star s ω) +
              (2 * S.α) • matVec S.Cᵀ
                (matVec S.C (ssmForwardSol S h u_star hu_star ω.val s) -
                  ssmTargetAt S ω.val s))) :=
        Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le ht.2] at hs
          have hsI : s ∈ Icc 0 S.T := ⟨ht.1.trans hs.1.le, hs.2⟩
          have hu_w : Tendsto (fun j ↦ (s, ω.val, u_seq j s)) atTop
              (𝓝[Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U] (s, ω.val, u_star s)) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hu_lim s hsI)),
                Eventually.of_forall fun j ↦ ⟨hsI, hω, hu_seq_U j s hsI⟩⟩
          have hA_l := (h.continuous_A (s, ω.val, u_star s) ⟨hsI, hω, hu_U s hsI⟩).tendsto.comp hu_w
          have hAt_l : Tendsto (fun j ↦ (S.A s ω.val (u_seq j s))ᵀ) atTop
              (𝓝 (S.A s ω.val (u_star s))ᵀ) := by
            simpa only [Function.comp_def, transposeCLM_apply] using
              (transposeCLM.continuous.tendsto _).comp hA_l
          have h1 : Tendsto (fun j ↦
              -matVec (S.A s ω.val (u_seq j s))ᵀ (ssmAdjointSol S h (u_seq j) (hu_seq j) ω.val s))
              atTop (𝓝 (-matVec (S.A s ω.val (u_star s))ᵀ (p_star s ω))) := by
            simpa only [Function.comp_def] using
              ((continuous_matVec.tendsto _).comp (hAt_l.prodMk_nhds (hp_lim s hsI ω))).neg
          have hx_s : Tendsto (fun j ↦ ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) atTop
              (𝓝 (ssmForwardSol S h u_star hu_star ω.val s)) := by
            rw [← hx_eq s hsI]; exact hx_lim s hsI ω
          have hCx : Tendsto (fun j ↦ matVec S.C
              (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) - ssmTargetAt S ω.val s) atTop
              (𝓝 (matVec S.C (ssmForwardSol S h u_star hu_star ω.val s) -
                ssmTargetAt S ω.val s)) := by
            simpa only [Function.comp_def] using
              ((continuous_matVec.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hx_s)).sub
                tendsto_const_nhds
          have h2 : Tendsto (fun j ↦ (2 * S.α) • matVec S.Cᵀ
              (matVec S.C (ssmForwardSol S h (u_seq j) (hu_seq j) ω.val s) -
                ssmTargetAt S ω.val s)) atTop
              (𝓝 ((2 * S.α) • matVec S.Cᵀ
                (matVec S.C (ssmForwardSol S h u_star hu_star ω.val s) -
                  ssmTargetAt S ω.val s))) := by
            simpa only [Function.comp_def] using
              ((continuous_matVec.tendsto _).comp
                (tendsto_const_nhds.prodMk_nhds hCx)).const_smul (2 * S.α)
          exact h1.add h2
      have hint_lim := (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ K_P) (Eventually.of_forall hmeas)
        (Eventually.of_forall hbound) intervalIntegrable_const hpt).const_sub 0
      simp_rw [← hseq_eq] at hint_lim
      exact tendsto_nhds_unique (hp_lim t ht ω) hint_lim
  have hp_cont : ContinuousOn (fun t ↦ p_star t ω) (Icc 0 S.T) := by
    have hlip : ∀ t₁ ∈ Icc 0 S.T, ∀ t₂ ∈ Icc 0 S.T, ‖p_star t₁ ω - p_star t₂ ω‖ ≤ K_P * |t₁ - t₂| :=
      fun t₁ ht₁ t₂ ht₂ ↦ le_of_tendsto ((hp_lim t₁ ht₁ ω).sub (hp_lim t₂ ht₂ ω)).norm
        (Eventually.of_forall fun j ↦ norm_ssmAdjointSol_sub_le S h (hu_seq j) ω.prop ht₁ ht₂)
    exact Metric.continuousOn_iff.mpr fun t ht ε hε ↦ ⟨ε / (K_P + 1), by positivity,
      fun s hs hst ↦ by
        rw [dist_eq_norm]; rw [Real.dist_eq] at hst
        calc ‖p_star s ω - p_star t ω‖ ≤ K_P * |s - t| := hlip s hs t ht
          _ ≤ K_P * (ε / (K_P + 1)) := mul_le_mul_of_nonneg_left hst.le hKP_nn
          _ < ε := by
              rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
              nlinarith⟩
  have hf := ssmAdjointField_caratheodory S h hu_star hω
    (continuousOn_ssmForwardSol S h hu_star hω)
  rw [ssmAdjointSol_eq_backwardSol S h hu_star hω]
  exact hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hp_cont hint_eq

/-- **Theorem 4.1 (Convergence of the Method of Successive Approximations, `main.tex:671-678`).**
Under repaired Assumption 2.1 (`SSMRepairedAssumption`), if `β > β₀`, then for any continuous
initial control `u₀ : [0, T] → U`, Algorithm 1 generates sequences `{u^{(k)}}`, `{x^{(k)}}`,
`{p^{(k)}}` admitting a subsequence `{k_j}` (`StrictMono φ`) converging uniformly on `[0, T]`
and `[0, T] × Ω` to `(u*, x*, p*)` where `(u*, x*)` is admissible, `p*` is the corresponding
adjoint ensemble, and `(x*, p*, u*)` satisfies the Pontryagin maximum condition
Eq. (3.5) for every `t ∈ [0, T]`. -/
theorem thm_conv_max_prin_repaired (h : SSMRepairedAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hβ : constBeta0 S M_out M_A M_B < S.β) :
    let hlam := constLambda_pos_of_constBeta0_lt S h hβ
    ∃ (φ : ℕ → ℕ) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
      (x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)),
      IsSSMUniformSubseq S h u₀ hu₀_cont hu₀_U hlam φ u_star x_star p_star ∧
      IsAdmissiblePair S.toEnsembleProblem u_star x_star ∧
      IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star ∧
      (∀ ω : ↥S.ΩSet, IsSSMStateTrajectory S u_star ω.val (fun t ↦ x_star t ω)) ∧
      (∀ ω : ↥S.ΩSet,
        IsSSMAdjointTrajectory S u_star ω.val (fun t ↦ x_star t ω) (fun t ↦ p_star t ω)) ∧
      (∀ t ∈ Icc 0 S.T,
        IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t)) := by
  intro hlam
  obtain ⟨φ, u_star, x_raw, p_raw, ⟨hφ, hu_cont, hu_U, hu_unif, hx_unif, hp_unif⟩,
    _, _, hu_succ_unif⟩ := exists_subseq_ssmIter_uniform_repaired S h u₀ hu₀_cont hu₀_U hβ
  have hu_star : IsAdmissibleControl S.toEnsembleProblem u_star :=
    isAdmissibleControl_of_continuousOn hu_cont hu_U
  have hu_pt : ∀ t ∈ Icc 0 S.T,
      Tendsto (fun j ↦ ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j) t) atTop (𝓝 (u_star t)) :=
    fun t ht ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨J, hJ⟩ := hu_unif ε hε
      exact ⟨J, fun j hj ↦ by rw [dist_eq_norm]; exact hJ j hj t ht⟩
  have hu_succ_pt : ∀ t ∈ Icc 0 S.T,
      Tendsto (fun j ↦ ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j + 1) t)
        atTop (𝓝 (u_star t)) :=
    fun t ht ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨J, hJ⟩ := hu_succ_unif ε hε
      exact ⟨J, fun j hj ↦ by rw [dist_eq_norm]; exact hJ j hj t ht⟩
  have hx_pt : ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet,
      Tendsto (fun j ↦ ssmForwardSol S h (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j))
        (isAdmissibleControl_of_continuousOn
          (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j))
          (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j))) ω.val t)
        atTop (𝓝 (x_raw t ω)) :=
    fun t ht ω ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨J, hJ⟩ := hx_unif ε hε
      exact ⟨J, fun j hj ↦ by
        rw [dist_eq_norm]
        simpa only [ssmIterState_apply] using hJ j hj t ht ω⟩
  have hp_pt : ∀ t ∈ Icc 0 S.T, ∀ ω : ↥S.ΩSet,
      Tendsto (fun j ↦ ssmAdjointSol S h (ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j))
        (isAdmissibleControl_of_continuousOn
          (continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j))
          (mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j))) ω.val t)
        atTop (𝓝 (p_raw t ω)) :=
    fun t ht ω ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨J, hJ⟩ := hp_unif ε hε
      exact ⟨J, fun j hj ↦ by
        rw [dist_eq_norm]
        simpa only [ssmIterAdjoint_apply] using hJ j hj t ht ω⟩
  let x_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n) :=
    fun t ω ↦ ssmForwardSol S h u_star hu_star ω.val t
  let p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n) :=
    fun t ω ↦ ssmAdjointSol S h u_star hu_star ω.val t
  have hx_eq : ∀ ω : ↥S.ΩSet, ∀ t ∈ Icc 0 S.T, x_raw t ω = x_star t ω :=
    eqOn_ssmForwardSol_of_limit S h
      (fun j ↦ continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j))
      (fun j ↦ mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j))
      hu_cont hu_U hu_pt hx_pt
  have hp_eq : ∀ ω : ↥S.ΩSet, ∀ t ∈ Icc 0 S.T, p_raw t ω = p_star t ω :=
    eqOn_ssmAdjointSol_of_limit S h
      (fun j ↦ continuousOn_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j))
      (fun j ↦ mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j))
      hu_cont hu_U hu_pt hx_pt hp_pt
  have hx_sol : IsEnsembleSolution S.toEnsembleProblem u_star x_star := by
    rw [isEnsembleSolution_iff, SSMProblem.toEnsembleProblem_T]
    exact ⟨fun ω ↦ absolutelyContinuousOnInterval_ssmForwardSol S h hu_star (S.hΩ_sub ω.prop),
      fun ω ↦ by
        rw [SSMProblem.toEnsembleProblem_x₀]
        exact ssmForwardSol_initial S h hu_star (S.hΩ_sub ω.prop),
      fun ω ↦ by
        simpa only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply, x_star] using
          (isSSMStateTrajectory_iff.mp
            (isSSMStateTrajectory_ssmForwardSol S h hu_star (S.hΩ_sub ω.prop))).2.2⟩
  have hp_adj : IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star := by
    rw [isEnsembleAdjoint_iff, SSMProblem.toEnsembleProblem_T]
    refine ⟨fun ω ↦ absolutelyContinuousOnInterval_ssmAdjointSol S h hu_star (S.hΩ_sub ω.prop),
      fun ω ↦ ?_, fun ω ↦ ?_⟩
    · simp only [SSMProblem.toEnsembleProblem_g, p_star,
        ssmAdjointSol_terminal S h hu_star (S.hΩ_sub ω.prop)]
      have hg : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) 0
          (x_star S.T ω) := by
        simpa only [hasGradientAt_iff_hasFDerivAt, map_zero] using
          hasFDerivAt_const (0 : ℝ) (x_star S.T ω)
      rw [hg.gradient, neg_zero]
    · filter_upwards [(isSSMAdjointTrajectory_iff.mp
          (isSSMAdjointTrajectory_ssmAdjointSol S h hu_star (S.hΩ_sub ω.prop))).2.2] with t ht
      simp only [SSMProblem.toEnsembleProblem_b, SSMProblem.toEnsembleProblem_L, ssmDrift_apply,
        ssmRunningCost_apply, x_star, p_star]
      set x_t := ssmForwardSol S h u_star hu_star ω.val t
      have hfb : HasFDerivAt (fun y ↦ matVec (S.A t ω.val (u_star t)) y + S.B t ω.val (u_star t))
          (matVecLI (S.A t ω.val (u_star t))) x_t := by
        simpa only [← matVecLI_apply] using
          (matVecLI (S.A t ω.val (u_star t))).hasFDerivAt.add_const _
      have hL_diff : HasFDerivAt
          (fun y ↦ S.α * ‖matVec S.C y - ssmTargetAt S ω.val t‖ ^ 2 + S.β * ‖u_star t‖ ^ 2)
          (S.α • (2 • (innerSL ℝ (matVec S.C x_t - ssmTargetAt S ω.val t)).comp
            (matVecLI S.C))) x_t := by
        simpa only [← matVecLI_apply] using
          ((((matVecLI S.C).hasFDerivAt.sub_const _).norm_sq).const_mul S.α).add_const _
      have hL_eq : S.α • (2 • (innerSL ℝ (matVec S.C x_t - ssmTargetAt S ω.val t)).comp
          (matVecLI S.C)) = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            ((2 * S.α) • matVec S.Cᵀ (matVec S.C x_t - ssmTargetAt S ω.val t)) := by
        ext v
        simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply,
          InnerProductSpace.toDual_apply_apply, matVecLI_apply, inner_matVec_right,
          real_inner_smul_left]
        ring
      have hgrad : gradient
          (fun y ↦ S.α * ‖matVec S.C y - ssmTargetAt S ω.val t‖ ^ 2 + S.β * ‖u_star t‖ ^ 2) x_t =
          (2 * S.α) • matVec S.Cᵀ (matVec S.C x_t - ssmTargetAt S ω.val t) := by
        rw [hL_diff.hasGradientAt.gradient, hL_eq, LinearIsometryEquiv.symm_apply_apply]
      rwa [hfb.fderiv, adjoint_matVecLI, matVecLI_apply, hgrad]
  have hx_adm : IsAdmissiblePair S.toEnsembleProblem u_star x_star := by
    rw [isAdmissiblePair_iff, SSMProblem.toEnsembleProblem_T]
    refine ⟨hu_star, fun t ht ↦ ?_, hx_sol, ?_⟩
    · exact ((continuousOn_ssmForwardSol_prod S h hu_star).comp_continuous
        (continuous_const.prodMk continuous_subtype_val) fun ω ↦ ⟨ht, S.hΩ_sub ω.prop⟩).measurable
    · intro ω y hy_ac hy0 hy_deriv
      refine eqOn_ssmForwardSol_of_isSSMStateTrajectory S h hu_star (S.hΩ_sub ω.prop) ?_
      rw [isSSMStateTrajectory_iff]
      refine ⟨hy_ac, by simpa only [SSMProblem.toEnsembleProblem_x₀] using hy0, ?_⟩
      simpa only [SSMProblem.toEnsembleProblem_b, ssmDrift_apply] using hy_deriv
  have hmax : ∀ t ∈ Icc 0 S.T,
      IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t) := by
    intro t ht u hu
    have hx_pt' : ∀ ω : ↥S.ΩSet,
        Tendsto (fun j ↦ ssmIterState S h u₀ hu₀_cont hu₀_U hlam (φ j) t ω)
          atTop (𝓝 (x_star t ω)) := fun ω ↦ by
      simp_rw [ssmIterState_apply]
      rw [← hx_eq ω t ht]; exact hx_pt t ht ω
    have hp_pt' : ∀ ω : ↥S.ΩSet,
        Tendsto (fun j ↦ ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam (φ j) t ω)
          atTop (𝓝 (p_star t ω)) := fun ω ↦ by
      simp_rw [ssmIterAdjoint_apply]
      rw [← hp_eq ω t ht]; exact hp_pt t ht ω
    have hx_c : ∀ j, Continuous (ssmIterState S h u₀ hu₀_cont hu₀_U hlam (φ j) t) := fun j ↦ by
      have hc := (continuousOn_ssmForwardSol_prod S h
        (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j))).comp_continuous
        (continuous_const.prodMk continuous_subtype_val) fun ω ↦ ⟨ht, S.hΩ_sub ω.prop⟩
      exact hc.congr fun ω ↦ (ssmIterState_apply S h u₀ hu₀_cont hu₀_U hlam (φ j) t ω).symm
    have hp_c : ∀ j, Continuous (ssmIterAdjoint S h u₀ hu₀_cont hu₀_U hlam (φ j) t) := fun j ↦ by
      have hc := (continuousOn_ssmAdjointSol_prod S h
        (isAdmissibleControl_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j))).comp_continuous
        (continuous_const.prodMk continuous_subtype_val) fun ω ↦ ⟨ht, S.hΩ_sub ω.prop⟩
      exact hc.congr fun ω ↦ (ssmIterAdjoint_apply S h u₀ hu₀_cont hu₀_U hlam (φ j) t ω).symm
    have hlhs := tendsto_ssmHamiltonian_of_pointwise S h ht hx_c hp_c
      (fun j ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam (φ j) ht ω)
      (fun j ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam (φ j) ht ω)
      (fun _ ↦ hu) hu hx_pt' hp_pt' tendsto_const_nhds
    have hrhs := tendsto_ssmHamiltonian_of_pointwise S h ht hx_c hp_c
      (fun j ω ↦ norm_ssmIterState_le_constMX S h u₀ hu₀_cont hu₀_U hlam (φ j) ht ω)
      (fun j ω ↦ norm_ssmIterAdjoint_le_constMP S h u₀ hu₀_cont hu₀_U hlam (φ j) ht ω)
      (fun j ↦ mem_U_ssmIterControl S h u₀ hu₀_cont hu₀_U hlam (φ j + 1) t ht) (hu_U t ht)
      hx_pt' hp_pt' (hu_succ_pt t ht)
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun j ↦ isMaxOn_ssmIterControl_succ S h u₀ hu₀_cont hu₀_U hlam
        (φ j) ht hu)
  refine ⟨φ, u_star, x_star, p_star, ⟨hφ, hu_cont, hu_U, hu_unif, ?_, ?_⟩, hx_adm, hp_adj,
    fun ω ↦ isSSMStateTrajectory_ssmForwardSol S h hu_star (S.hΩ_sub ω.prop),
    fun ω ↦ isSSMAdjointTrajectory_ssmAdjointSol S h hu_star (S.hΩ_sub ω.prop),
    hmax⟩
  · intro ε hε; obtain ⟨J, hJ⟩ := hx_unif ε hε
    exact ⟨J, fun j hj t ht ω ↦ by rw [← hx_eq ω t ht]; exact hJ j hj t ht ω⟩
  · intro ε hε; obtain ⟨J, hJ⟩ := hp_unif ε hε
    exact ⟨J, fun j hj t ht ω ↦ by rw [← hp_eq ω t ht]; exact hJ j hj t ht ω⟩

/-- **Theorem 4.1 (`main.tex:671-678`)**, specialized to literal `SSMMainAssumption`. -/
theorem thm_conv_max_prin (h : SSMMainAssumption S M_out M_A M_B)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U)
    (hβ : constBeta0 S M_out M_A M_B < S.β) :
    let hlam := constLambda_pos_of_constBeta0_lt S h.toRepaired hβ
    ∃ (φ : ℕ → ℕ) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
      (x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)),
      IsSSMUniformSubseq S h.toRepaired u₀ hu₀_cont hu₀_U hlam φ u_star x_star p_star ∧
      IsAdmissiblePair S.toEnsembleProblem u_star x_star ∧
      IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star ∧
      (∀ ω : ↥S.ΩSet, IsSSMStateTrajectory S u_star ω.val (fun t ↦ x_star t ω)) ∧
      (∀ ω : ↥S.ΩSet,
        IsSSMAdjointTrajectory S u_star ω.val (fun t ↦ x_star t ω) (fun t ↦ p_star t ω)) ∧
      (∀ t ∈ Icc 0 S.T,
        IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t)) :=
  thm_conv_max_prin_repaired S h.toRepaired u₀ hu₀_cont hu₀_U hβ

end LimitPassage

/-! ### 3. Corollary 5.1: Global Optimality of the Algorithm 1 Limit (`main.tex:1077-1132`) -/

section CorollaryOptimality

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

/-- **Corollary 5.1 (global optimality of any Theorem 4.1 limit triple, repaired assumptions).** -/
theorem cor_ssm_limit_isOptimalPair_repaired (h : SSMRepairedAssumption S M_out M_A M_B)
    (hn : 0 < n) (hα : 1 / (2 * minEigCtC S.C) < S.α)
    (hβ : (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
      max (constCE S M_out M_A M_B) ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2) < S.β)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_adm : IsAdmissiblePair S.toEnsembleProblem u_star x_star)
    (hp_adj : IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star)
    (hmax : ∀ t ∈ Icc 0 S.T,
      IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t)) :
    IsOptimalPair S.toEnsembleProblem u_star x_star := by
  have hβ' : (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
      (1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2 < S.β := by
    have hm := le_max_right (constCE S M_out M_A M_B)
      ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2)
    linarith
  exact ssm_sufficient_optimality_repaired S h hn hα hβ' hx_adm hp_adj
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hmax))

/-- **Corollary 5.1 (global optimality of any Theorem 4.1 limit triple, `SSMMainAssumption`).** -/
theorem cor_ssm_limit_isOptimalPair (h : SSMMainAssumption S M_out M_A M_B) (hn : 0 < n)
    (hα : 1 / (2 * minEigCtC S.C) < S.α)
    (hβ : (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
      max (constCE S M_out M_A M_B) ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2) < S.β)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)}
    (hx_adm : IsAdmissiblePair S.toEnsembleProblem u_star x_star)
    (hp_adj : IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star)
    (hmax : ∀ t ∈ Icc 0 S.T,
      IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t)) :
    IsOptimalPair S.toEnsembleProblem u_star x_star :=
  cor_ssm_limit_isOptimalPair_repaired S h.toRepaired hn hα hβ hx_adm hp_adj hmax

/-- **Corollary 5.1 (`main.tex:1077-1083`), wired end-to-end to Theorem 4.1 under repaired
assumptions.**
Under repaired Assumption 2.1 (`SSMRepairedAssumption`) with `n > 0`, `α > 1 / (2 λ_min(Cᵀ C))`,
and `β > (1/2) M_P (H_A M_X + H_B) + max {C_E, (1/2) M_P² G_A²}`, for any continuous initial
control `u₀`, Algorithm 1 produces a uniformly convergent subsequence
`(u^{(φ j)}, x^{(φ j)}, p^{(φ j)})` whose limit `(u*, x*)` is a global minimizer (`IsOptimalPair`)
for problem $(\mathbf{PS})$. -/
theorem cor_ssm_global_optimality_repaired (h : SSMRepairedAssumption S M_out M_A M_B)
    (hn : 0 < n) (hα : 1 / (2 * minEigCtC S.C) < S.α)
    (hβ : (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
      max (constCE S M_out M_A M_B) ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2) < S.β)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U) :
    let hβ₀ : constBeta0 S M_out M_A M_B < S.β := by
      rw [constBeta0_def]
      have hm := le_max_left (constCE S M_out M_A M_B)
        ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2)
      linarith
    let hlam := constLambda_pos_of_constBeta0_lt S h hβ₀
    ∃ (φ : ℕ → ℕ) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
      (x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)),
      IsSSMUniformSubseq S h u₀ hu₀_cont hu₀_U hlam φ u_star x_star p_star ∧
      IsAdmissiblePair S.toEnsembleProblem u_star x_star ∧
      IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star ∧
      (∀ t ∈ Icc 0 S.T,
        IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t)) ∧
      IsOptimalPair S.toEnsembleProblem u_star x_star := by
  intro hβ₀ hlam
  obtain ⟨φ, u_star, x_star, p_star, hsub, hx_adm, hp_adj, _, _, hmax⟩ :=
    thm_conv_max_prin_repaired S h u₀ hu₀_cont hu₀_U hβ₀
  exact ⟨φ, u_star, x_star, p_star, hsub, hx_adm, hp_adj, hmax,
    cor_ssm_limit_isOptimalPair_repaired S h hn hα hβ hx_adm hp_adj hmax⟩

/-- **Corollary 5.1 (`main.tex:1077-1083`), wired end-to-end to Theorem 4.1 under
`SSMMainAssumption`.** -/
theorem cor_ssm_global_optimality (h : SSMMainAssumption S M_out M_A M_B) (hn : 0 < n)
    (hα : 1 / (2 * minEigCtC S.C) < S.α)
    (hβ : (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
      max (constCE S M_out M_A M_B) ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2) < S.β)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (hu₀_cont : ContinuousOn u₀ (Icc 0 S.T)) (hu₀_U : ∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U) :
    let hβ₀ : constBeta0 S M_out M_A M_B < S.β := by
      rw [constBeta0_def]
      have hm := le_max_left (constCE S M_out M_A M_B)
        ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2)
      linarith
    let hlam := constLambda_pos_of_constBeta0_lt S h.toRepaired hβ₀
    ∃ (φ : ℕ → ℕ) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
      (x_star p_star : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)),
      IsSSMUniformSubseq S h.toRepaired u₀ hu₀_cont hu₀_U hlam φ u_star x_star p_star ∧
      IsAdmissiblePair S.toEnsembleProblem u_star x_star ∧
      IsEnsembleAdjoint S.toEnsembleProblem u_star x_star p_star ∧
      (∀ t ∈ Icc 0 S.T,
        IsMaxOn (fun u ↦ ssmHamiltonian S (x_star t) (p_star t) u t) S.U (u_star t)) ∧
      IsOptimalPair S.toEnsembleProblem u_star x_star :=
  cor_ssm_global_optimality_repaired S h.toRepaired hn hα hβ u₀ hu₀_cont hu₀_U

end CorollaryOptimality

/-! ### 4. Joint Non-Vacuity of Theorem 4.1 and Corollary 5.1 -/

section JointNonVacuity

private def ssmWithWeights {n m d d' : ℕ} (S : SSMProblem n m d d') (α : ℝ) (hα : 0 < α)
    (β : ℝ) (hβ : 0 < β) : SSMProblem n m d d' :=
  { S with α := α, hα := hα, β := β, hβ := hβ }

private lemma ssmWithWeights_mainAssumption {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMMainAssumption S M_out M_A M_B) (α : ℝ) (hα : 0 < α)
    (β : ℝ) (hβ : 0 < β) :
    SSMMainAssumption (ssmWithWeights S α hα β hβ) M_out M_A M_B :=
  { isOpen_tilde := h.isOpen_tilde, isBounded_tilde := h.isBounded_tilde
    isCompact_omega := h.isCompact_omega, convex_omega := h.convex_omega
    isCompact_out := h.isCompact_out, hM_out_pos := h.hM_out_pos, bound_out := h.bound_out
    contDiff_F := h.contDiff_F, contDiff_x0 := h.contDiff_x0
    nonempty_U := h.nonempty_U, convex_U := h.convex_U, isCompact_U := h.isCompact_U
    continuous_A := h.continuous_A, continuous_B := h.continuous_B
    hM_A_pos := h.hM_A_pos, hM_B_pos := h.hM_B_pos
    bound_A := h.bound_A, bound_B := h.bound_B
    exists_open_contDiff_u := h.exists_open_contDiff_u
    continuous_duA := h.continuous_duA, continuous_duB := h.continuous_duB
    continuous_d2uA := h.continuous_d2uA, continuous_d2uB := h.continuous_d2uB
    bddAbove_duA := h.bddAbove_duA, bddAbove_duB := h.bddAbove_duB
    bddAbove_d2uA := h.bddAbove_d2uA, bddAbove_d2uB := h.bddAbove_d2uB
    equicont_du := h.equicont_du
    differentiable_omega_A := h.differentiable_omega_A
    differentiable_omega_B := h.differentiable_omega_B
    continuous_domega_A := h.continuous_domega_A
    continuous_domega_B := h.continuous_domega_B
    dim_le_out := h.dim_le_out, injective_C := h.injective_C }

/-- **Joint non-vacuity witness for Theorem 4.1 and Corollary 5.1**: there exists a concrete
non-degenerate 2D SSM problem (`2 ≤ n`, `n ≤ d'`, nontrivial compact convex `U`, distinct
ensemble trajectories) and continuous initial control `u₀` jointly satisfying Assumption 2.1,
`α > 1 / (2 λ_min(Cᵀ C))`, `β > β₀`, and the full Corollary 5.1 `β` threshold. -/
theorem exists_nondegenerate_cor_ssm_global_optimality :
    ∃ (n m d d' : ℕ) (S : SSMProblem n m d d') (M_out M_A M_B : ℝ)
      (u₀ : ℝ → EuclideanSpace ℝ (Fin m)),
      2 ≤ n ∧ n ≤ d' ∧
      SSMMainAssumption S M_out M_A M_B ∧
      1 / (2 * minEigCtC S.C) < S.α ∧
      constBeta0 S M_out M_A M_B < S.β ∧
      (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
        max (constCE S M_out M_A M_B)
          ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2) < S.β ∧
      ContinuousOn u₀ (Icc 0 S.T) ∧
      (∀ t ∈ Icc 0 S.T, u₀ t ∈ S.U) ∧
      (∃ u₁ u₂, u₁ ∈ S.U ∧ u₂ ∈ S.U ∧ u₁ ≠ u₂) ∧
      (∃ ω₁ ω₂, ω₁ ∈ S.ΩSet ∧ ω₂ ∈ S.ΩSet ∧ ω₁ ≠ ω₂ ∧
        S.FTarget ω₁ ≠ S.FTarget ω₂) := by
  obtain ⟨n, m, d, d', S₀, M_out, M_A, M_B, hn2, hnd', h₀, hu_pair, hω_pair⟩ :=
    exists_nondegenerate_ssmMainAssumption
  have hn : 0 < n := by omega
  have hlamC : 0 < minEigCtC S₀.C := minEigCtC_pos_of_injective hn h₀.injective_C
  let α_val : ℝ := 1 / (2 * minEigCtC S₀.C) + 1
  have hα_pos : 0 < α_val := by positivity
  let S₁ := ssmWithWeights S₀ α_val hα_pos 1 one_pos
  have h₁ : SSMMainAssumption S₁ M_out M_A M_B :=
    ssmWithWeights_mainAssumption h₀ α_val hα_pos 1 one_pos
  let β_thresh : ℝ :=
    (1 / 2) * constMP S₁ M_out M_A M_B * (constHA S₁ * constMX S₁ M_A M_B + constHB S₁) +
      max (constCE S₁ M_out M_A M_B) ((1 / 2) * (constMP S₁ M_out M_A M_B * constGA S₁) ^ 2)
  have hβ_thresh_nn : 0 ≤ β_thresh := by
    have h1 := h₁.constMP_nonneg; have h2 := h₁.constHA_nonneg; have h3 := h₁.constMX_pos.le
    have h4 := h₁.constHB_nonneg; have h5 := h₁.constCE_nonneg
    have hmax : 0 ≤ max (constCE S₁ M_out M_A M_B)
        ((1 / 2) * (constMP S₁ M_out M_A M_B * constGA S₁) ^ 2) :=
      h5.trans (le_max_left _ _)
    dsimp only [β_thresh]; positivity
  let β_val : ℝ := β_thresh + 1
  have hβ_pos : 0 < β_val := by linarith
  let S := ssmWithWeights S₀ α_val hα_pos β_val hβ_pos
  have hS : SSMMainAssumption S M_out M_A M_B :=
    ssmWithWeights_mainAssumption h₀ α_val hα_pos β_val hβ_pos
  have hα_gt : 1 / (2 * minEigCtC S.C) < S.α := by
    change 1 / (2 * minEigCtC S₀.C) < 1 / (2 * minEigCtC S₀.C) + 1; linarith
  have hconst_eq :
      (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
        max (constCE S M_out M_A M_B)
          ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2) = β_thresh := by
    simp only [β_thresh, constMP_def, constCE_def, constCX_def, constMX_def, supNormX0_def,
      constGA_def, constGB_def, constHA_def, constHB_def, S, S₁, ssmWithWeights]
  have hβ_gt : (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
      max (constCE S M_out M_A M_B)
        ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2) < S.β := by
    rw [hconst_eq]; change β_thresh < β_thresh + 1; linarith
  have hβ₀_gt : constBeta0 S M_out M_A M_B < S.β := by
    rw [constBeta0_def]
    have hm := le_max_left (constCE S M_out M_A M_B)
      ((1 / 2) * (constMP S M_out M_A M_B * constGA S) ^ 2)
    linarith
  obtain ⟨u₁, u₂, hu₁, hu₂, hune⟩ := hu_pair
  exact ⟨n, m, d, d', S, M_out, M_A, M_B, fun _ ↦ u₁, hn2, hnd', hS, hα_gt, hβ₀_gt, hβ_gt,
    continuousOn_const, fun _ _ ↦ hu₁, ⟨u₁, u₂, hu₁, hu₂, hune⟩, hω_pair⟩

end JointNonVacuity

end Papers.arxiv_2603_13587
