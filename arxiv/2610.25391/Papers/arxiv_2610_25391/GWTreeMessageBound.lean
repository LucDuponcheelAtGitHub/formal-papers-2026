module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.GWBlockMessageMajorant
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Independence.InfinitePi

/-!
# Exponential Moment Bounds for Block-Tree Messages (`prop:block-message-bound`)

Formalizes the finite-truncation power-series evaluation bounds (`psEvalE_resTerm1_le`,
`psEvalE_resTermGen_le`) and positive exponential moment integrability of `blockTreeMsgX` and
`blockTreeMsgY` (`block_message_bound`, `prop:block-message-bound` part 3) for `arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.block_message_bound` (`prop:block-message-bound`, part 3).

## Source correspondence

`appendix/Poisson-estimation.tex` (`arXiv:2610.25391v2`, lines
540–688).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology Matrix

/-! ### 1. Power-Series Truncation Bounds and `block_message_bound` -/

section BlockExponentialFiniteness

private lemma psEvalE_trunc_eq {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) {P N : ℕ}
    (hf_low : ∀ k ≤ P, f k = 0) {s : ℝ} (hs : 0 ≤ s) :
    psEvalE (fun k ↦ if k ≤ N then ENNReal.ofReal (f k) else 0) (ENNReal.ofReal s) =
      ENNReal.ofReal (∑ k ∈ Finset.Icc (P + 1) N, f k * s ^ k) := by
  have hsum : ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (f k) * (ENNReal.ofReal s) ^ k =
      ENNReal.ofReal (∑ k ∈ Finset.Icc (P + 1) N, f k * s ^ k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hf0 k) (pow_nonneg hs k)]
    have hsplit : Finset.range (N + 1) =
        (Finset.range (N + 1)).filter (· ≤ P) ∪ Finset.Icc (P + 1) N := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    have hdisj : Disjoint ((Finset.range (N + 1)).filter (· ≤ P)) (Finset.Icc (P + 1) N) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2; omega
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_eq_zero (fun k hk ↦ by
        simp [hf_low k (Finset.mem_filter.mp hk).2]), zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (hf0 k)]
  rw [psEvalE_def, tsum_eq_sum (s := Finset.range (N + 1)) fun k hk ↦ by
    have hk' : ¬ k ≤ N := by rw [Finset.mem_range] at hk; omega
    simp [hk']]
  rw [← hsum]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]

private lemma psEvalE_poly_eq {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (P : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    psEvalE (fun j ↦ if j ≤ P then ENNReal.ofReal (f j) else 0) (ENNReal.ofReal s) =
      ENNReal.ofReal (∑ j ∈ Finset.range (P + 1), f j * s ^ j) := by
  rw [psEvalE_def, tsum_eq_sum (s := Finset.range (P + 1)) fun j hj ↦ by
    have hj' : ¬ j ≤ P := by rw [Finset.mem_range] at hj; omega
    simp [hj'], ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hf0 j) (pow_nonneg hs j)]
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ← ENNReal.ofReal_pow hs,
      ← ENNReal.ofReal_mul (hf0 j)]

private lemma psEvalE_resTerm1_le (μ_Z : Measure ℕ) (δ : unitInterval)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b P : ℕ)
    {F₀ U : ℕ → ℝ≥0∞} (hF0 : F₀ 0 = 1) (hU0 : U 0 = 0)
    {s f_val u_val : ℝ} (hs : 0 ≤ s) (hf1 : 1 ≤ f_val)
    (hFs : psEvalE F₀ (ENNReal.ofReal s) = ENNReal.ofReal f_val)
    (hUs : psEvalE U (ENNReal.ofReal s) = ENNReal.ofReal u_val) (N : ℕ) :
    let a := blockCostScale α D R
    let se := ENNReal.ofReal s
    ∑ n ∈ Finset.Icc (P + 1) N, resTerm1 μ_Z δ α D R L_b F₀ U n * se ^ n ≤
      (∫⁻ p, ENNReal.ofReal (Real.exp (s * a * (1 + (p.1 [] : ℝ))) - 1)
          ∂markedBlockTreeMeasure μ_Z δ) +
        (∫⁻ p, (p.1 [] : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (s * a * (1 + (p.1 [] : ℝ))) - 1)
            ∂markedBlockTreeMeasure μ_Z δ) *
          (ENNReal.ofReal (f_val - 1) + ENNReal.ofReal u_val) := by
  intro a se
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let β := blockDecay α L_b
  have ha : 0 ≤ a := (blockCostScale_pos hα1 D R).le
  have hβ0 : 0 ≤ β := pow_nonneg hα0 L_b
  have hβ1 : β ≤ 1 := pow_le_one₀ hα0 hα1.le
  have hm_cost (r : ℕ) : Measurable (fun p : MarkedBlockTree ↦
      psExpE (a * (1 + (p.1 [] : ℝ))) r) :=
    measurable_psExpE (measurable_const.mul (measurable_const.add
      ((measurable_of_countable _).comp ((measurable_pi_apply []).comp measurable_fst)))) r
  have hm_zcost (r : ℕ) : Measurable (fun p : MarkedBlockTree ↦
      psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞)) :=
    (hm_cost r).mul
      ((measurable_of_countable _).comp ((measurable_pi_apply []).comp measurable_fst))
  have hsum_le : ∑ n ∈ Finset.Icc (P + 1) N, resTerm1 μ_Z δ α D R L_b F₀ U n * se ^ n ≤
      ∑' n : ℕ, psTail1 (resTerm1 μ_Z δ α D R L_b F₀ U) n * se ^ n := by
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (sum_le_tsum _)
    have hn1 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
    simp [psTail1_def, hn1]
  refine hsum_le.trans ?_
  let A_root : ℕ → ℝ≥0∞ := fun r ↦ ∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r ∂P_blk
  let B_root : ℕ → ℝ≥0∞ := fun r ↦ ∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk
  let F_β : ℕ → ℝ≥0∞ := fun m ↦ (ENNReal.ofReal β) ^ m * F₀ m
  let U_β : ℕ → ℝ≥0∞ := fun m ↦ (ENNReal.ofReal β) ^ m * U m
  have hrew : (fun n : ℕ ↦ psTail1 (resTerm1 μ_Z δ α D R L_b F₀ U) n * se ^ n) =
      fun n ↦ (psTail1 A_root n * se ^ n) +
        (psMulE (psTail1 B_root) (psTail1 F_β) n * se ^ n) +
        (psMulE (psTail1 B_root) U_β n * se ^ n) := by
    ext n; cases n with
    | zero => simp [psTail1_def, psMulE_def, U_β, hU0]
    | succ n =>
      simp only [psTail1_def, Nat.succ_ne_zero, ↓reduceIte, resTerm1_def, add_mul, A_root, B_root,
        P_blk, a]
      congr 1
      · congr 1
        rw [psMulE_def, Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [psTail1_zero, Nat.sub_self, zero_mul, mul_zero, add_zero]
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        refine congrArg (· * se ^ (n + 1)) (Finset.sum_congr rfl fun r hr ↦ ?_)
        have hr' : r < n := Finset.mem_range.mp hr
        have hnr : n - r ≠ 0 := by omega
        simp only [psTail1_def, show r + 1 ≠ 0 by omega, ↓reduceIte,
          show n + 1 - (r + 1) = n - r by omega, hnr, add_comm 1 r, F_β, β, mul_assoc]
      · rw [psMulE_def, Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [psTail1_zero, zero_mul, Nat.sub_self, U_β, hU0, mul_zero, add_zero]
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        refine congrArg (· * se ^ (n + 1)) (Finset.sum_congr rfl fun r hr ↦ ?_)
        have hr' : r < n := Finset.mem_range.mp hr
        simp only [psTail1_def, show r + 1 ≠ 0 by omega, ↓reduceIte,
          show n + 1 - (r + 1) = n - r by omega, add_comm 1 r, β, mul_assoc]
  rw [hrew, tsum_add, tsum_add]
  have h1a : (∑' n : ℕ, psTail1 A_root n * se ^ n) =
      ∫⁻ p, ENNReal.ofReal (Real.exp (s * a * (1 + (p.1 [] : ℝ))) - 1) ∂P_blk := by
    have hpt (n : ℕ) : psTail1 A_root n * se ^ n =
        ∫⁻ p, psTail1 (psExpE (a * (1 + (p.1 [] : ℝ)))) n * se ^ n ∂P_blk := by
      cases n with
      | zero => simp
      | succ n =>
        simp only [psTail1_def, Nat.succ_ne_zero, ↓reduceIte, A_root]
        exact (lintegral_mul_const _ (hm_cost (n + 1))).symm
    have hm_pt (n : ℕ) : Measurable (fun p : MarkedBlockTree ↦
        psTail1 (psExpE (a * (1 + (p.1 [] : ℝ)))) n * se ^ n) := by
      cases n with
      | zero => simp only [psTail1_zero, zero_mul]; exact measurable_const
      | succ n =>
        simp only [psTail1_def, Nat.succ_ne_zero, ↓reduceIte]
        exact (hm_cost (n + 1)).mul_const _
    simp_rw [hpt]
    rw [← lintegral_tsum fun n ↦ (hm_pt n).aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    rw [← psEvalE_def]
    simpa [mul_assoc] using psEvalE_psTail1_exp (mul_nonneg ha (by positivity)) hs
  have hB_eval : psEvalE (psTail1 B_root) se =
      ∫⁻ p, (p.1 [] : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (s * a * (1 + (p.1 [] : ℝ))) - 1) ∂P_blk := by
    have hpt (n : ℕ) : psTail1 B_root n * se ^ n =
        ∫⁻ p, (p.1 [] : ℝ≥0∞) * (psTail1 (psExpE (a * (1 + (p.1 [] : ℝ)))) n * se ^ n) ∂P_blk := by
      cases n with
      | zero => simp
      | succ n =>
        simp only [psTail1_def, Nat.succ_ne_zero, ↓reduceIte, B_root]
        rw [← lintegral_mul_const _ (hm_zcost (n + 1))]
        exact lintegral_congr fun p ↦ by ring
    have hm_pt (n : ℕ) : Measurable (fun p : MarkedBlockTree ↦
        (p.1 [] : ℝ≥0∞) * (psTail1 (psExpE (a * (1 + (p.1 [] : ℝ)))) n * se ^ n)) := by
      cases n with
      | zero => simp only [psTail1_zero, zero_mul, mul_zero]; exact measurable_const
      | succ n =>
        simp only [psTail1_def, Nat.succ_ne_zero, ↓reduceIte]
        exact ((measurable_of_countable _).comp ((measurable_pi_apply []).comp measurable_fst)).mul
          ((hm_cost (n + 1)).mul_const _)
    simp_rw [psEvalE_def, hpt]
    rw [← lintegral_tsum fun n ↦ (hm_pt n).aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    rw [ENNReal.tsum_mul_left, ← psEvalE_def]
    congr 1; simpa [mul_assoc] using psEvalE_psTail1_exp (mul_nonneg ha (by positivity)) hs
  have hF_eval : psEvalE (psTail1 F_β) se ≤ ENNReal.ofReal (f_val - 1) := by
    have hle : ∀ n, psTail1 F_β n ≤ psTail1 F₀ n := fun n ↦ by
      rw [psTail1_def, psTail1_def]; dsimp only [F_β]; split_ifs
      · exact le_rfl
      · exact mul_le_of_le_one_left' (pow_le_one' (ENNReal.ofReal_le_one.mpr hβ1) n)
    calc psEvalE (psTail1 F_β) se
        ≤ psEvalE (psTail1 F₀) se := by
          rw [psEvalE_def, psEvalE_def]
          exact tsum_le_tsum fun n ↦ mul_le_mul' (hle n) le_rfl
      _ = ENNReal.ofReal (f_val - 1) := psEvalE_psTail1_of_one hF0 hf1 hFs
  have hU_eval : psEvalE U_β se ≤ ENNReal.ofReal u_val := by
    have hle : ∀ n, U_β n ≤ U n := fun n ↦
      mul_le_of_le_one_left' (pow_le_one' (ENNReal.ofReal_le_one.mpr hβ1) n)
    rw [psEvalE_def]; rw [psEvalE_def] at hUs
    exact (tsum_le_tsum fun n ↦ mul_le_mul' (hle n) le_rfl).trans hUs.le
  rw [h1a, mul_add, add_assoc]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · rw [← psEvalE_def, psEvalE_psMulE, hB_eval]; exact mul_le_mul' le_rfl hF_eval
  · rw [← psEvalE_def, psEvalE_psMulE, hB_eval]; exact mul_le_mul' le_rfl hU_eval

private lemma psEvalE_resTermGen_le (μ_Z : Measure ℕ)
    (δ : unitInterval) {α : ℝ} (hα1 : α < 1) (D R k : ℕ) (E : Set MarkedBlockTree)
    (hEm : MeasurableSet E) {G₀ V : ℕ → ℝ≥0∞} (hG0 : G₀ 0 = 1) (hV0 : V 0 = 0)
    {s g_val v_val : ℝ} (hs : 0 ≤ s) (hg1 : 1 ≤ g_val) (hv0 : 0 ≤ v_val)
    (hGs : psEvalE G₀ (ENNReal.ofReal s) = ENNReal.ofReal g_val)
    (hVs : psEvalE V (ENNReal.ofReal s) = ENNReal.ofReal v_val) (N P : ℕ) :
    let a := blockCostScale α D R
    let se := ENNReal.ofReal s
    ∑ n ∈ Finset.Icc (P + 1) N, resTermGen μ_Z δ α D R k E G₀ V n * se ^ n ≤
      (∫⁻ p, E.indicator (fun q ↦
          ENNReal.ofReal (Real.exp (s * blockCumCost a k q.1) *
            g_val ^ ulamHarrisGenSize q.1 k - 1)) p ∂markedBlockTreeMeasure μ_Z δ) +
        (∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
            ENNReal.ofReal ((Real.exp (s * blockCumCost a k q.1) - 1) *
              (g_val + v_val) ^ (ulamHarrisGenSize q.1 k - 1))) p
            ∂markedBlockTreeMeasure μ_Z δ) * ENNReal.ofReal v_val +
        (∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
            ENNReal.ofReal ((g_val + v_val) ^ (ulamHarrisGenSize q.1 k - 1) - 1)) p
            ∂markedBlockTreeMeasure μ_Z δ) * ENNReal.ofReal v_val := by
  intro a se
  let P_blk := markedBlockTreeMeasure μ_Z δ
  have ha : 0 ≤ a := (blockCostScale_pos hα1 D R).le
  have hsum_le : ∑ n ∈ Finset.Icc (P + 1) N, resTermGen μ_Z δ α D R k E G₀ V n * se ^ n ≤
      ∑' n : ℕ, psTail1 (resTermGen μ_Z δ α D R k E G₀ V) n * se ^ n := by
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (sum_le_tsum _)
    have hn1 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
    simp [psTail1_def, hn1]
  refine hsum_le.trans ?_
  let tA (n : ℕ) : ℝ≥0∞ := ∑ r ∈ Finset.range (n + 1),
    ∫⁻ p, E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) r *
      psPowE G₀ (ulamHarrisGenSize q.1 k) (n - r)) p ∂P_blk
  let tB (n : ℕ) : ℝ≥0∞ := ∑ r ∈ Finset.Ico 1 (n + 1),
    ∫⁻ p, E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) r *
      ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
        psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1)) (n - r))) p ∂P_blk
  let tC (n : ℕ) : ℝ≥0∞ := ∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
    psMulE V (psTail1 (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1))) n) p ∂P_blk
  have hrew : (fun n : ℕ ↦ psTail1 (resTermGen μ_Z δ α D R k E G₀ V) n * se ^ n) =
      fun n ↦ psTail1 tA n * se ^ n + tB n * se ^ n + tC n * se ^ n := by
    ext n; cases n with
    | zero => simp [psTail1_def, tB, tC, psMulE_def, hV0]
    | succ n =>
      simp only [psTail1_def, Nat.succ_ne_zero, ↓reduceIte, resTermGen_def, add_mul, tA, tB, tC,
        a, P_blk]
  rw [hrew, tsum_add, tsum_add]
  have hm_cost (r : ℕ) : Measurable (fun p : MarkedBlockTree ↦
      psExpE (blockCumCost a k p.1) r) :=
    measurable_psExpE ((measurable_blockCumCost a k).comp measurable_fst) r
  have hm_gen : Measurable (fun p : MarkedBlockTree ↦ (ulamHarrisGenSize p.1 k : ℝ≥0∞)) :=
    (measurable_of_countable _).comp ((measurable_ulamHarrisGenSize k).comp measurable_fst)
  have hm_pow (f : ℕ → ℝ≥0∞) (m : ℕ) : Measurable (fun p : MarkedBlockTree ↦
      psPowE f (ulamHarrisGenSize p.1 k) m) :=
    (measurable_of_countable (fun d ↦ psPowE f d m)).comp
      ((measurable_ulamHarrisGenSize k).comp measurable_fst)
  have hm_mulV (m : ℕ) : Measurable (fun p : MarkedBlockTree ↦
      psMulE V (psPowE (fun j ↦ G₀ j + V j) (ulamHarrisGenSize p.1 k - 1)) m) :=
    (measurable_of_countable (fun d ↦ psMulE V (psPowE (fun j ↦ G₀ j + V j) (d - 1)) m)).comp
      ((measurable_ulamHarrisGenSize k).comp measurable_fst)
  have hm_tailV (n : ℕ) : Measurable (fun p : MarkedBlockTree ↦
      psMulE V (psTail1 (psPowE (fun j ↦ G₀ j + V j) (ulamHarrisGenSize p.1 k - 1))) n) :=
    (measurable_of_countable (fun d ↦
      psMulE V (psTail1 (psPowE (fun j ↦ G₀ j + V j) (d - 1))) n)).comp
      ((measurable_ulamHarrisGenSize k).comp measurable_fst)
  have hA_eq : (∑' n : ℕ, psTail1 tA n * se ^ n) =
      ∫⁻ p, E.indicator (fun q ↦ ENNReal.ofReal
        (Real.exp (s * blockCumCost a k q.1) * g_val ^ ulamHarrisGenSize q.1 k - 1)) p ∂P_blk := by
    have hpt (n : ℕ) : psTail1 tA n * se ^ n = ∫⁻ p, E.indicator (fun q ↦
        psTail1 (psMulE (psExpE (blockCumCost a k q.1))
          (psPowE G₀ (ulamHarrisGenSize q.1 k))) n * se ^ n) p ∂P_blk := by
      cases n with
      | zero => simp
      | succ n =>
        simp only [psTail1_def, Nat.succ_ne_zero, ↓reduceIte, tA]
        have hfA (r : ℕ) : Measurable (fun p : MarkedBlockTree ↦
            E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) r *
              psPowE G₀ (ulamHarrisGenSize q.1 k) (n + 1 - r)) p) :=
          ((hm_cost r).mul (hm_pow G₀ (n + 1 - r))).indicator hEm
        rw [(lintegral_finsetSum (Finset.range (n + 1 + 1)) fun r _ ↦ hfA r).symm,
          ← lintegral_mul_const _ (Finset.measurable_sum _ fun r _ ↦ hfA r)]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : p ∈ E <;> simp [hp, psMulE_def, Finset.sum_mul]
    have hm_A (n : ℕ) : Measurable (fun p : MarkedBlockTree ↦
        E.indicator (fun q ↦ psTail1 (psMulE (psExpE (blockCumCost a k q.1))
          (psPowE G₀ (ulamHarrisGenSize q.1 k))) n * se ^ n) p) := by
      cases n with
      | zero => simp only [psTail1_zero, zero_mul]; exact measurable_const.indicator hEm
      | succ n =>
        simp only [psTail1_def, Nat.succ_ne_zero, ↓reduceIte, psMulE_def]
        exact ((Finset.measurable_sum (Finset.range (n + 1 + 1)) fun r _ ↦
          (hm_cost r).mul (hm_pow G₀ (n + 1 - r))).mul_const _).indicator hEm
    simp_rw [hpt]
    rw [← lintegral_tsum fun n ↦ (hm_A n).aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ E
    · simp only [hp, Set.indicator_of_mem]
      rw [← psEvalE_def]
      refine psEvalE_psTail1_of_one ?_ ?_ ?_
      · simp [psMulE_def, psExpE_def, psPowE_zero_eq_one hG0]
      · exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hs
          (blockCumCost_nonneg ha k p.1))) (one_le_pow₀ hg1)
      · rw [psEvalE_psMulE, psEvalE_psExpE (blockCumCost_nonneg ha k p.1) hs,
          psEvalE_psPowE, hGs, ← ENNReal.ofReal_pow (zero_le_one.trans hg1),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    · simp [hp]
  have hB_eq : (∑' n : ℕ, tB n * se ^ n) =
      (∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          ENNReal.ofReal ((Real.exp (s * blockCumCost a k q.1) - 1) *
            (g_val + v_val) ^ (ulamHarrisGenSize q.1 k - 1))) p ∂P_blk) * ENNReal.ofReal v_val := by
    have hpt (n : ℕ) : tB n * se ^ n = ∫⁻ p, E.indicator (fun q ↦
        ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          psMulE (psTail1 (psExpE (blockCumCost a k q.1)))
            (psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1))) n) * se ^ n)
        p ∂P_blk := by
      dsimp only [tB]
      have hfB (r : ℕ) : Measurable (fun p : MarkedBlockTree ↦
          E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) r *
            ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
              psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1)) (n - r))) p) :=
        ((hm_cost r).mul (hm_gen.mul (hm_mulV (n - r)))).indicator hEm
      rw [(lintegral_finsetSum (Finset.Ico 1 (n + 1)) fun r _ ↦ hfB r).symm,
        ← lintegral_mul_const _ (Finset.measurable_sum _ fun r _ ↦ hfB r)]
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : p ∈ E
      · simp only [hp, Set.indicator_of_mem, psMulE_def, Finset.sum_mul, Finset.mul_sum]
        have hrng : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
          ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have h0_not : (0 : ℕ) ∉ Finset.Ico 1 (n + 1) := by simp
        rw [hrng, Finset.sum_insert h0_not]
        simp only [psTail1_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr1 : r ≠ 0 := by have := (Finset.mem_Ico.mp hr).1; omega
        simp only [psTail1_def, hr1, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      · simp [hp]
    have hm_B (n : ℕ) : Measurable (fun p : MarkedBlockTree ↦
        E.indicator (fun q ↦ ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          psMulE (psTail1 (psExpE (blockCumCost a k q.1)))
            (psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1))) n) * se ^ n)
          p) := by
      have hm_in : Measurable (fun p : MarkedBlockTree ↦ ∑ r ∈ Finset.Ico 1 (n + 1),
          psExpE (blockCumCost a k p.1) r *
            ((ulamHarrisGenSize p.1 k : ℝ≥0∞) *
              psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize p.1 k - 1)) (n - r))) :=
        Finset.measurable_sum _ fun r _ ↦ (hm_cost r).mul (hm_gen.mul (hm_mulV (n - r)))
      have heq_in : (fun p : MarkedBlockTree ↦ E.indicator (fun q ↦
          ((ulamHarrisGenSize q.1 k : ℝ≥0∞) * psMulE (psTail1 (psExpE (blockCumCost a k q.1)))
            (psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1))) n) * se ^ n)
          p) = fun p ↦ E.indicator (fun q ↦ ∑ r ∈ Finset.Ico 1 (n + 1),
            psExpE (blockCumCost a k q.1) r * ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
              psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1)) (n - r)))
            p * se ^ n := funext fun p ↦ by
        by_cases hp : p ∈ E
        · simp only [hp, Set.indicator_of_mem, psMulE_def, Finset.sum_mul, Finset.mul_sum]
          have hrng : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
            ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          have h0_not : (0 : ℕ) ∉ Finset.Ico 1 (n + 1) := by simp
          rw [hrng, Finset.sum_insert h0_not]
          simp only [psTail1_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr1 : r ≠ 0 := by have := (Finset.mem_Ico.mp hr).1; omega
          simp only [psTail1_def, hr1, ↓reduceIte]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        · simp [hp]
      rw [heq_in]; exact (hm_in.indicator hEm).mul_const _
    simp_rw [hpt]
    rw [← lintegral_tsum fun n ↦ (hm_B n).aemeasurable]
    have hm_rhs_B : Measurable (fun p : MarkedBlockTree ↦
        E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          ENNReal.ofReal ((Real.exp (s * blockCumCost a k q.1) - 1) *
            (g_val + v_val) ^ (ulamHarrisGenSize q.1 k - 1))) p) := by
      refine (hm_gen.mul (ENNReal.measurable_ofReal.comp ?_)).indicator hEm
      exact ((Real.continuous_exp.measurable.comp (measurable_const.mul
        ((measurable_blockCumCost a k).comp measurable_fst))).sub measurable_const).mul
        (measurable_const.pow (Measurable.sub ((measurable_ulamHarrisGenSize k).comp
          measurable_fst) measurable_const))
    rw [← lintegral_mul_const _ hm_rhs_B]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ E
    · simp only [hp, Set.indicator_of_mem, mul_assoc, ENNReal.tsum_mul_left]
      congr 1
      rw [← psEvalE_def, psEvalE_psMulE, psEvalE_psMulE,
        psEvalE_psTail1_exp (blockCumCost_nonneg ha k p.1) hs,
        psEvalE_psPowE, psEvalE_add, hGs, hVs, ← ENNReal.ofReal_add (zero_le_one.trans hg1) hv0,
        ← ENNReal.ofReal_pow (by linarith),
        mul_comm (ENNReal.ofReal v_val), ← mul_assoc,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hs
          (blockCumCost_nonneg ha k p.1))))]
    · simp [hp]
  have hC_eq : (∑' n : ℕ, tC n * se ^ n) =
      (∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          ENNReal.ofReal ((g_val + v_val) ^ (ulamHarrisGenSize q.1 k - 1) - 1)) p ∂P_blk) *
        ENNReal.ofReal v_val := by
    have hm_c (n : ℕ) : Measurable (fun p : MarkedBlockTree ↦
        E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          psMulE V (psTail1 (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1))) n) p) :=
      (hm_gen.mul (hm_tailV n)).indicator hEm
    have hpt (n : ℕ) : tC n * se ^ n = ∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
        psMulE V (psTail1 (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1))) n) p *
        se ^ n ∂P_blk := by
      dsimp only [tC]
      exact (lintegral_mul_const _ (hm_c n)).symm
    have hm_rhs_C : Measurable (fun p : MarkedBlockTree ↦
        E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          ENNReal.ofReal ((g_val + v_val) ^ (ulamHarrisGenSize q.1 k - 1) - 1)) p) :=
      (hm_gen.mul (ENNReal.measurable_ofReal.comp
        ((measurable_const.pow (Measurable.sub ((measurable_ulamHarrisGenSize k).comp
          measurable_fst) measurable_const)).sub measurable_const))).indicator hEm
    simp_rw [hpt]
    rw [← lintegral_tsum fun n ↦ ((hm_c n).mul_const _).aemeasurable,
      ← lintegral_mul_const _ hm_rhs_C]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ E
    · simp only [hp, Set.indicator_of_mem, mul_assoc, ENNReal.tsum_mul_left]
      congr 1
      rw [← psEvalE_def, psEvalE_psMulE, hVs,
        psEvalE_psTail1_pow (y := g_val + v_val) (by simp [hG0, hV0]) (by linarith)
          (by rw [psEvalE_add, hGs, hVs, ← ENNReal.ofReal_add (zero_le_one.trans hg1) hv0]) _,
        mul_comm]
    · simp [hp]
  rw [hA_eq, hB_eq, hC_eq]

private lemma exp_sub_one_le_mul_exp {x : ℝ} : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at h
  linarith

private lemma x_exp_half_le {θ x : ℝ} (hθ : 0 < θ) :
    x * Real.exp ((θ / 2) * x) ≤ (2 / θ) * Real.exp (θ * x) := by
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((θ / 2) * x))
    (Real.exp_pos ((θ / 2) * x)).le
  have hexp : Real.exp ((θ / 2) * x) * Real.exp ((θ / 2) * x) = Real.exp (θ * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at h1
  have h2 : (θ / 2) * (x * Real.exp ((θ / 2) * x)) ≤ Real.exp (θ * x) := by
    calc (θ / 2) * (x * Real.exp ((θ / 2) * x))
        = (θ / 2) * x * Real.exp ((θ / 2) * x) := by ring
      _ ≤ ((θ / 2) * x + 1) * Real.exp ((θ / 2) * x) := by
          gcongr; linarith
      _ ≤ Real.exp (θ * x) := h1
  calc x * Real.exp ((θ / 2) * x)
      = (2 / θ) * ((θ / 2) * (x * Real.exp ((θ / 2) * x))) := by field_simp [hθ.ne']
    _ ≤ (2 / θ) * Real.exp (θ * x) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma x_sq_exp_half_le {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp ((θ / 2) * x) ≤ (8 / θ ^ 2) * Real.exp (θ * x) := by
  have h1 := Real.pow_div_factorial_le_exp ((θ / 2) * x) (mul_nonneg (by positivity) hx) 2
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((θ / 2) * x)).le
  have hexp : Real.exp ((θ / 2) * x) * Real.exp ((θ / 2) * x) = Real.exp (θ * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at h2
  have h3 : (θ ^ 2 / 8) * (x ^ 2 * Real.exp ((θ / 2) * x)) ≤ Real.exp (θ * x) := by
    refine h2.trans_eq' ?_
    simp only [Nat.factorial_two, Nat.cast_ofNat]; ring
  calc x ^ 2 * Real.exp ((θ / 2) * x)
      = (8 / θ ^ 2) * ((θ ^ 2 / 8) * (x ^ 2 * Real.exp ((θ / 2) * x))) := by
        field_simp [hθ.ne']
    _ ≤ (8 / θ ^ 2) * Real.exp (θ * x) := mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma one_add_pow_sub_one_le {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    (1 + y) ^ m - 1 ≤ (m : ℝ) * y * Real.exp ((m : ℝ) * y) := by
  have h1 : (1 + y) ^ m ≤ Real.exp ((m : ℝ) * y) := by
    calc (1 + y) ^ m ≤ (Real.exp y) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) m
      _ = Real.exp ((m : ℝ) * y) := by rw [← Real.exp_nat_mul]
  exact (sub_le_sub_right h1 1).trans exp_sub_one_le_mul_exp

private lemma psEvalE_resTerm1_contraction_aux (μ_Z : Measure ℕ) (δ : unitInterval)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b P : ℕ) {θ M ε s u η_δ : ℝ}
    (hθ : 0 < θ) (hM : 0 ≤ M) (hε : 0 < ε) (hs0 : 0 ≤ s) (hu0 : 0 ≤ u) (hue : u ≤ ε)
    (hη_δ : 0 < η_δ) (hM_int : ∫⁻ p : MarkedBlockTree,
      ENNReal.ofReal (Real.exp (θ * (ulamHarrisBallSize p.1 3 : ℝ)))
        ∂markedBlockTreeMeasure μ_Z δ ≤ ENNReal.ofReal M)
    {F₀ U : ℕ → ℝ≥0∞} (hF0 : F₀ 0 = 1) (hU0 : U 0 = 0)
    {f_val : ℝ} (hf1 : 1 ≤ f_val) (hf_le : f_val - 1 ≤ η_δ)
    (hFs : psEvalE F₀ (ENNReal.ofReal s) = ENNReal.ofReal f_val)
    (hUs : psEvalE U (ENNReal.ofReal s) = ENNReal.ofReal u)
    (hs_2a : s * (2 * blockCostScale α D R) + η_δ ≤ θ / 2)
    (hs_C1 : s * (2 * blockCostScale α D R) * ((2 / θ) * M) ≤ ε / 48)
    (hs_C2_1 : s * (2 * blockCostScale α D R) * ((8 / θ ^ 2) * M) * (η_δ + ε) ≤ ε / 48) (N : ℕ) :
    ∑ n ∈ Finset.Icc (P + 1) N, resTerm1 μ_Z δ α D R L_b F₀ U n *
      (ENNReal.ofReal s) ^ n ≤ ENNReal.ofReal (ε / 12) := by
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  have ha : 0 ≤ a := (blockCostScale_pos hα1 D R).le
  have hT3_gen {k : ℕ} (hk : k ≤ 3) (q : MarkedBlockTree) :
      (ulamHarrisGenSize q.1 k : ℝ) ≤ ulamHarrisBallSize q.1 3 :=
    Nat.cast_le.mpr <| by
      rw [ulamHarrisBallSize_eq_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hT3_int_mul {c : ℝ} (hc : 0 ≤ c) :
      ∫⁻ p, ENNReal.ofReal (c * Real.exp (θ * (ulamHarrisBallSize p.1 3 : ℝ))) ∂P_blk ≤
        ENNReal.ofReal (c * M) := by
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl hM_int
  refine (psEvalE_resTerm1_le μ_Z δ hα0 hα1 D R L_b P hF0 hU0 hs0 hf1 hFs hUs N).trans ?_
  have h1_pt (q : MarkedBlockTree) :
      Real.exp (s * a * (1 + (q.1 [] : ℝ))) - 1 ≤
        (s * (2 * a) * (2 / θ)) * Real.exp (θ * (ulamHarrisBallSize q.1 3 : ℝ)) := by
    have hc1 : a * (1 + (q.1 [] : ℝ)) ≤ 2 * a * (ulamHarrisBallSize q.1 3 : ℝ) := by
      simpa [blockCumCost_def, ulamHarrisGenSize_zero, ulamHarrisGenSize_one] using
        blockCumCost_le_two_mul_ballSize ha (by omega : 1 ≤ 3) q.1
    set T : ℝ := (ulamHarrisBallSize q.1 3 : ℝ)
    have hT : 0 ≤ T := Nat.cast_nonneg _
    have harg : s * a * (1 + (q.1 [] : ℝ)) ≤ (s * (2 * a)) * T := by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hc1 hs0).trans_eq (by ring)
    calc Real.exp (s * a * (1 + (q.1 [] : ℝ))) - 1
        ≤ Real.exp ((s * (2 * a)) * T) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr harg) 1
      _ ≤ (s * (2 * a) * T) * Real.exp ((s * (2 * a)) * T) := exp_sub_one_le_mul_exp
      _ ≤ (s * (2 * a) * T) * Real.exp ((θ / 2) * T) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by linarith [hη_δ]) hT)) (by positivity)
      _ = (s * (2 * a)) * (T * Real.exp ((θ / 2) * T)) := by ring
      _ ≤ (s * (2 * a)) * ((2 / θ) * Real.exp (θ * T)) :=
          mul_le_mul_of_nonneg_left (x_exp_half_le hθ) (by positivity)
      _ = (s * (2 * a) * (2 / θ)) * Real.exp (θ * T) := by ring
  have h2_pt (q : MarkedBlockTree) :
      (q.1 [] : ℝ≥0∞) * ENNReal.ofReal (Real.exp (s * a * (1 + (q.1 [] : ℝ))) - 1) ≤
        ENNReal.ofReal ((s * (2 * a) * (8 / θ ^ 2)) *
          Real.exp (θ * (ulamHarrisBallSize q.1 3 : ℝ))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc1 : a * (1 + (q.1 [] : ℝ)) ≤ 2 * a * (ulamHarrisBallSize q.1 3 : ℝ) := by
      simpa [blockCumCost_def, ulamHarrisGenSize_zero, ulamHarrisGenSize_one] using
        blockCumCost_le_two_mul_ballSize ha (by omega : 1 ≤ 3) q.1
    set T : ℝ := (ulamHarrisBallSize q.1 3 : ℝ)
    have hT : 0 ≤ T := Nat.cast_nonneg _
    have hq1 : (q.1 [] : ℝ) ≤ T := by
      simpa only [ulamHarrisGenSize_one] using hT3_gen (by omega : 1 ≤ 3) q
    have harg : s * a * (1 + (q.1 [] : ℝ)) ≤ (s * (2 * a)) * T := by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hc1 hs0).trans_eq (by ring)
    calc (q.1 [] : ℝ) * (Real.exp (s * a * (1 + (q.1 [] : ℝ))) - 1)
        ≤ T * (Real.exp ((s * (2 * a)) * T) - 1) := mul_le_mul hq1
            (sub_le_sub_right (Real.exp_le_exp.mpr harg) 1)
            (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hT
      _ ≤ T * ((s * (2 * a) * T) * Real.exp ((s * (2 * a)) * T)) :=
          mul_le_mul_of_nonneg_left exp_sub_one_le_mul_exp hT
      _ ≤ T * ((s * (2 * a) * T) * Real.exp ((θ / 2) * T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by linarith [hη_δ]) hT)) (by positivity)) hT
      _ = (s * (2 * a)) * (T ^ 2 * Real.exp ((θ / 2) * T)) := by ring
      _ ≤ (s * (2 * a)) * ((8 / θ ^ 2) * Real.exp (θ * T)) :=
          mul_le_mul_of_nonneg_left (x_sq_exp_half_le hθ hT) (by positivity)
      _ = (s * (2 * a) * (8 / θ ^ 2)) * Real.exp (θ * T) := by ring
  have ht1 : ∫⁻ p, ENNReal.ofReal (Real.exp (s * a * (1 + (p.1 [] : ℝ))) - 1) ∂P_blk ≤
      ENNReal.ofReal (ε / 48) :=
    (lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal (h1_pt q)).trans
      ((hT3_int_mul (by positivity)).trans (ENNReal.ofReal_le_ofReal
        (by simpa [a, mul_assoc] using hs_C1)))
  have ht2 : (∫⁻ p, (p.1 [] : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (s * a * (1 + (p.1 [] : ℝ))) - 1) ∂P_blk) *
        (ENNReal.ofReal (f_val - 1) + ENNReal.ofReal u) ≤ ENNReal.ofReal (ε / 48) := by
    have hfu : ENNReal.ofReal (f_val - 1) + ENNReal.ofReal u ≤ ENNReal.ofReal (η_δ + ε) := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hf1) hu0]
      exact ENNReal.ofReal_le_ofReal (add_le_add hf_le hue)
    refine (mul_le_mul' ((lintegral_mono h2_pt).trans (hT3_int_mul (by positivity))) hfu).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa [a, mul_assoc] using hs_C2_1)
  refine (add_le_add ht1 ht2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma psEvalE_resTermGen_contraction_aux (μ_Z : Measure ℕ) (δ : unitInterval)
    {α : ℝ} (hα1 : α < 1) (D R k P : ℕ) (hk : k ≤ 3) (E : Set MarkedBlockTree)
    (hEm : MeasurableSet E) {θ M ε s w₂ δ_s w_val : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hw₂ : 1 ≤ w₂) (hs0 : 0 ≤ s) (hδ_s : 0 ≤ δ_s) (hw0 : 0 ≤ w_val) (hw_le : w_val ≤ w₂ * ε)
    (hM_int : ∫⁻ p : MarkedBlockTree,
      ENNReal.ofReal (Real.exp (θ * (ulamHarrisBallSize p.1 3 : ℝ)))
        ∂markedBlockTreeMeasure μ_Z δ ≤ ENNReal.ofReal M)
    {H₀ W : ℕ → ℝ≥0∞} (hH0 : H₀ 0 = 1) (hW0 : W 0 = 0) {h_val : ℝ}
    (hh1 : 1 ≤ h_val) (hh_del : h_val - 1 ≤ δ_s)
    (hHs : psEvalE H₀ (ENNReal.ofReal s) = ENNReal.ofReal h_val)
    (hWs : psEvalE W (ENNReal.ofReal s) = ENNReal.ofReal w_val)
    (hsum_θ : s * (2 * blockCostScale α D R) + δ_s + w₂ * ε ≤ θ / 2)
    (hs_C1 : s * (2 * blockCostScale α D R) * ((2 / θ) * M) ≤ ε / 48)
    (hδ_C1 : δ_s * ((2 / θ) * M) ≤ ε / 48)
    (hs_C2_2 : s * (2 * blockCostScale α D R) * ((8 / θ ^ 2) * M) * w₂ ≤ 1 / 48)
    (hδ_C2 : δ_s * ((8 / θ ^ 2) * M) * w₂ ≤ 1 / 48)
    (he_C2 : w₂ * ε * ((8 / θ ^ 2) * M) * w₂ ≤ 1 / 48) (N : ℕ) :
    ∑ n ∈ Finset.Icc (P + 1) N, resTermGen μ_Z δ α D R k E H₀ W n *
      (ENNReal.ofReal s) ^ n ≤ ENNReal.ofReal (ε / 8) := by
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  have ha : 0 ≤ a := (blockCostScale_pos hα1 D R).le
  have hT3_gen (q : MarkedBlockTree) :
      (ulamHarrisGenSize q.1 k : ℝ) ≤ ulamHarrisBallSize q.1 3 :=
    Nat.cast_le.mpr <| by
      rw [ulamHarrisBallSize_eq_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hT3_int_mul {c : ℝ} (hc : 0 ≤ c) :
      ∫⁻ p, ENNReal.ofReal (c * Real.exp (θ * (ulamHarrisBallSize p.1 3 : ℝ))) ∂P_blk ≤
        ENNReal.ofReal (c * M) := by
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl hM_int
  refine (psEvalE_resTermGen_le μ_Z δ hα1 D R k E hEm hH0 hW0 hs0 hh1 hw0 hHs hWs N P).trans ?_
  have hA : ∫⁻ p, E.indicator (fun q ↦ ENNReal.ofReal (Real.exp (s * blockCumCost a k q.1) *
      h_val ^ ulamHarrisGenSize q.1 k - 1)) p ∂P_blk ≤ ENNReal.ofReal (ε / 24) := by
    have hpt (q : MarkedBlockTree) :
        E.indicator (fun r ↦ ENNReal.ofReal (Real.exp (s * blockCumCost a k r.1) *
          h_val ^ ulamHarrisGenSize r.1 k - 1)) q ≤
          ENNReal.ofReal (((s * (2 * a) + δ_s) * (2 / θ)) *
            Real.exp (θ * (ulamHarrisBallSize q.1 3 : ℝ))) := by
      refine (Set.indicator_le_self _ _ q).trans (ENNReal.ofReal_le_ofReal ?_)
      set T : ℝ := (ulamHarrisBallSize q.1 3 : ℝ)
      have hT : 0 ≤ T := Nat.cast_nonneg _
      have hc : blockCumCost a k q.1 ≤ 2 * a * T := blockCumCost_le_two_mul_ballSize ha hk q.1
      have hN : (ulamHarrisGenSize q.1 k : ℝ) ≤ T := hT3_gen q
      have hpow : h_val ^ ulamHarrisGenSize q.1 k ≤ Real.exp (δ_s * T) := by
        calc h_val ^ ulamHarrisGenSize q.1 k
            = (1 + (h_val - 1)) ^ ulamHarrisGenSize q.1 k := by ring_nf
          _ ≤ (Real.exp (h_val - 1)) ^ ulamHarrisGenSize q.1 k :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (h_val - 1)]) _
          _ = Real.exp ((ulamHarrisGenSize q.1 k : ℝ) * (h_val - 1)) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (T * δ_s) := Real.exp_le_exp.mpr
              (mul_le_mul hN hh_del (sub_nonneg.mpr hh1) hT)
          _ = Real.exp (δ_s * T) := by rw [mul_comm]
      have hmul : Real.exp (s * blockCumCost a k q.1) * h_val ^ ulamHarrisGenSize q.1 k ≤
          Real.exp ((s * (2 * a) + δ_s) * T) := by
        calc Real.exp (s * blockCumCost a k q.1) * h_val ^ ulamHarrisGenSize q.1 k
            ≤ Real.exp (s * (2 * a * T)) * Real.exp (δ_s * T) := mul_le_mul
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hs0)) hpow
                (by positivity) (by positivity)
          _ = Real.exp ((s * (2 * a) + δ_s) * T) := by rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (s * blockCumCost a k q.1) * h_val ^ ulamHarrisGenSize q.1 k - 1
          ≤ Real.exp ((s * (2 * a) + δ_s) * T) - 1 := sub_le_sub_right hmul 1
        _ ≤ ((s * (2 * a) + δ_s) * T) * Real.exp ((s * (2 * a) + δ_s) * T) :=
            exp_sub_one_le_mul_exp
        _ ≤ ((s * (2 * a) + δ_s) * T) * Real.exp ((θ / 2) * T) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (by linarith [mul_nonneg (zero_le_one.trans hw₂) hε.le]) hT)) (by positivity)
        _ = (s * (2 * a) + δ_s) * (T * Real.exp ((θ / 2) * T)) := by ring
        _ ≤ (s * (2 * a) + δ_s) * ((2 / θ) * Real.exp (θ * T)) :=
            mul_le_mul_of_nonneg_left (x_exp_half_le hθ) (by positivity)
        _ = ((s * (2 * a) + δ_s) * (2 / θ)) * Real.exp (θ * T) := by ring
    refine (lintegral_mono hpt).trans ((hT3_int_mul (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have hcalc : (s * (2 * a) + δ_s) * (2 / θ) * M =
        s * (2 * a) * ((2 / θ) * M) + δ_s * ((2 / θ) * M) := by ring
    linarith
  have hB : (∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
        ENNReal.ofReal ((Real.exp (s * blockCumCost a k q.1) - 1) *
          (h_val + w_val) ^ (ulamHarrisGenSize q.1 k - 1))) p ∂P_blk) *
        ENNReal.ofReal w_val ≤ ENNReal.ofReal (ε / 24) := by
    have hpt (q : MarkedBlockTree) :
        E.indicator (fun r ↦ (ulamHarrisGenSize r.1 k : ℝ≥0∞) *
          ENNReal.ofReal ((Real.exp (s * blockCumCost a k r.1) - 1) *
            (h_val + w_val) ^ (ulamHarrisGenSize r.1 k - 1))) q ≤
          ENNReal.ofReal ((s * (2 * a) * (8 / θ ^ 2)) *
            Real.exp (θ * (ulamHarrisBallSize q.1 3 : ℝ))) := by
      refine (Set.indicator_le_self _ _ q).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      set T : ℝ := (ulamHarrisBallSize q.1 3 : ℝ)
      have hT : 0 ≤ T := Nat.cast_nonneg _
      have hc : blockCumCost a k q.1 ≤ 2 * a * T := blockCumCost_le_two_mul_ballSize ha hk q.1
      have hN : (ulamHarrisGenSize q.1 k : ℝ) ≤ T := hT3_gen q
      have hN1 : ((ulamHarrisGenSize q.1 k - 1 : ℕ) : ℝ) ≤ T :=
        (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans hN
      have hpow : (h_val + w_val) ^ (ulamHarrisGenSize q.1 k - 1) ≤
          Real.exp ((δ_s + w₂ * ε) * T) := by
        calc (h_val + w_val) ^ (ulamHarrisGenSize q.1 k - 1)
            = (1 + ((h_val - 1) + w_val)) ^ (ulamHarrisGenSize q.1 k - 1) := by ring_nf
          _ ≤ (Real.exp ((h_val - 1) + w_val)) ^ (ulamHarrisGenSize q.1 k - 1) :=
              pow_le_pow_left₀ (by linarith)
                (by linarith [Real.add_one_le_exp ((h_val - 1) + w_val)]) _
          _ = Real.exp (((ulamHarrisGenSize q.1 k - 1 : ℕ) : ℝ) * ((h_val - 1) + w_val)) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (T * (δ_s + w₂ * ε)) := Real.exp_le_exp.mpr
              (mul_le_mul hN1 (add_le_add hh_del hw_le) (by linarith) hT)
          _ = Real.exp ((δ_s + w₂ * ε) * T) := by rw [mul_comm]
      have hexp : Real.exp (s * blockCumCost a k q.1) - 1 ≤
          (s * (2 * a) * T) * Real.exp ((s * (2 * a)) * T) :=
        (sub_le_sub_right (Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_left hc hs0).trans_eq (by ring))) 1).trans
          exp_sub_one_le_mul_exp
      calc (ulamHarrisGenSize q.1 k : ℝ) *
            ((Real.exp (s * blockCumCost a k q.1) - 1) *
              (h_val + w_val) ^ (ulamHarrisGenSize q.1 k - 1))
          ≤ T * (((s * (2 * a) * T) * Real.exp ((s * (2 * a)) * T)) *
              Real.exp ((δ_s + w₂ * ε) * T)) :=
            mul_le_mul hN (mul_le_mul hexp hpow (by positivity) (by positivity))
              (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp
                (mul_nonneg hs0 (blockCumCost_nonneg ha k q.1)))) (by positivity)) hT
        _ = (s * (2 * a)) * (T ^ 2 * Real.exp ((s * (2 * a) + δ_s + w₂ * ε) * T)) := by
            rw [mul_assoc (s * (2 * a) * T), ← Real.exp_add]; ring
        _ ≤ (s * (2 * a)) * (T ^ 2 * Real.exp ((θ / 2) * T)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum_θ hT)) (sq_nonneg T))
              (by positivity)
        _ ≤ (s * (2 * a)) * ((8 / θ ^ 2) * Real.exp (θ * T)) :=
            mul_le_mul_of_nonneg_left (x_sq_exp_half_le hθ hT) (by positivity)
        _ = (s * (2 * a) * (8 / θ ^ 2)) * Real.exp (θ * T) := by ring
    have hB_int : ∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          ENNReal.ofReal ((Real.exp (s * blockCumCost a k q.1) - 1) *
            (h_val + w_val) ^ (ulamHarrisGenSize q.1 k - 1))) p ∂P_blk ≤
          ENNReal.ofReal ((s * (2 * a) * (8 / θ ^ 2)) * M) :=
      (lintegral_mono hpt).trans (hT3_int_mul (by positivity))
    refine (mul_le_mul' hB_int (ENNReal.ofReal_le_ofReal hw_le)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc s * (2 * a) * (8 / θ ^ 2) * M * (w₂ * ε)
        = (s * (2 * a) * ((8 / θ ^ 2) * M) * w₂) * ε := by ring
      _ ≤ (1 / 48) * ε := mul_le_mul_of_nonneg_right hs_C2_2 hε.le
      _ ≤ ε / 24 := by linarith
  have hC : (∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
        ENNReal.ofReal ((h_val + w_val) ^ (ulamHarrisGenSize q.1 k - 1) - 1)) p ∂P_blk) *
        ENNReal.ofReal w_val ≤ ENNReal.ofReal (ε / 24) := by
    have hpt (q : MarkedBlockTree) :
        E.indicator (fun r ↦ (ulamHarrisGenSize r.1 k : ℝ≥0∞) *
          ENNReal.ofReal ((h_val + w_val) ^ (ulamHarrisGenSize r.1 k - 1) - 1)) q ≤
          ENNReal.ofReal (((δ_s + w₂ * ε) * (8 / θ ^ 2)) *
            Real.exp (θ * (ulamHarrisBallSize q.1 3 : ℝ))) := by
      refine (Set.indicator_le_self _ _ q).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      set T : ℝ := (ulamHarrisBallSize q.1 3 : ℝ)
      have hT : 0 ≤ T := Nat.cast_nonneg _
      have hN : (ulamHarrisGenSize q.1 k : ℝ) ≤ T := hT3_gen q
      have hN1 : ((ulamHarrisGenSize q.1 k - 1 : ℕ) : ℝ) ≤ T :=
        (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans hN
      have hsub : (h_val + w_val) ^ (ulamHarrisGenSize q.1 k - 1) - 1 ≤
          (T * (δ_s + w₂ * ε)) * Real.exp ((δ_s + w₂ * ε) * T) := by
        have ho := one_add_pow_sub_one_le (by linarith : 0 ≤ (h_val - 1) + w_val)
          (ulamHarrisGenSize q.1 k - 1)
        rw [show (1 + ((h_val - 1) + w_val)) = h_val + w_val by ring] at ho
        refine ho.trans (mul_le_mul (mul_le_mul hN1 (add_le_add hh_del hw_le) (by linarith) hT)
          (Real.exp_le_exp.mpr
            ((mul_le_mul hN1 (add_le_add hh_del hw_le) (by linarith) hT).trans_eq
              (mul_comm _ _))) (by positivity) (by positivity))
      calc (ulamHarrisGenSize q.1 k : ℝ) *
            ((h_val + w_val) ^ (ulamHarrisGenSize q.1 k - 1) - 1)
          ≤ T * ((T * (δ_s + w₂ * ε)) * Real.exp ((δ_s + w₂ * ε) * T)) :=
            mul_le_mul hN hsub (sub_nonneg.mpr (one_le_pow₀ (by linarith))) hT
        _ ≤ (δ_s + w₂ * ε) * (T ^ 2 * Real.exp ((θ / 2) * T)) := by
            have h1 : (δ_s + w₂ * ε) * T ≤ (θ / 2) * T :=
              mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hs0 ha]) hT
            have h2 := Real.exp_le_exp.mpr h1
            calc T * ((T * (δ_s + w₂ * ε)) * Real.exp ((δ_s + w₂ * ε) * T))
                = (δ_s + w₂ * ε) * (T ^ 2 * Real.exp ((δ_s + w₂ * ε) * T)) := by ring
              _ ≤ (δ_s + w₂ * ε) * (T ^ 2 * Real.exp ((θ / 2) * T)) := by gcongr
        _ ≤ (δ_s + w₂ * ε) * ((8 / θ ^ 2) * Real.exp (θ * T)) :=
            mul_le_mul_of_nonneg_left (x_sq_exp_half_le hθ hT) (by positivity)
        _ = ((δ_s + w₂ * ε) * (8 / θ ^ 2)) * Real.exp (θ * T) := by ring
    have hC_int : ∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          ENNReal.ofReal ((h_val + w_val) ^ (ulamHarrisGenSize q.1 k - 1) - 1)) p ∂P_blk ≤
          ENNReal.ofReal (((δ_s + w₂ * ε) * (8 / θ ^ 2)) * M) :=
      (lintegral_mono hpt).trans (hT3_int_mul (by positivity))
    refine (mul_le_mul' hC_int (ENNReal.ofReal_le_ofReal hw_le)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (δ_s + w₂ * ε) * (8 / θ ^ 2) * M * (w₂ * ε)
        = (δ_s * ((8 / θ ^ 2) * M) * w₂ + w₂ * ε * ((8 / θ ^ 2) * M) * w₂) * ε := by ring
      _ ≤ (1 / 48 + 1 / 48) * ε := mul_le_mul_of_nonneg_right (add_le_add hδ_C2 he_C2) hε.le
      _ = ε / 24 := by ring
  refine (add_le_add (add_le_add hA hB) hC).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma psEvalE_resTerms_contraction (μ_Z : Measure ℕ) (δ : unitInterval)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b P : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * (ulamHarrisBallSize ω 3 : ℝ))) (gwTreeMeasure μ_Z))
    {F₀ G₀ : ℕ → ℝ≥0∞} (hF0 : F₀ 0 = 1) (hG0 : G₀ 0 = 1)
    {f₀_fun g₀_fun : ℝ → ℝ} (hf_cont : Continuous f₀_fun) (hg_cont : Continuous g₀_fun)
    (hf_zero : f₀_fun 0 = 1) (hg_zero : g₀_fun 0 = 1)
    (hf_ge1 : ∀ s, 0 ≤ s → 1 ≤ f₀_fun s) (hg_ge1 : ∀ s, 0 ≤ s → 1 ≤ g₀_fun s)
    (hFs : ∀ s, 0 ≤ s → psEvalE F₀ (ENNReal.ofReal s) = ENNReal.ofReal (f₀_fun s))
    (hGs : ∀ s, 0 ≤ s → psEvalE G₀ (ENNReal.ofReal s) = ENNReal.ofReal (g₀_fun s))
    {w₂ : ℝ} (hw₂ : 1 ≤ w₂) :
    ∃ ε > 0, ∃ s₀ > 0, ∀ {s u v : ℝ} {U V : ℕ → ℝ≥0∞},
      0 ≤ s → s ≤ s₀ → 0 ≤ u → u ≤ ε → 0 ≤ v → v ≤ w₂ * ε →
      U 0 = 0 → V 0 = 0 →
      psEvalE U (ENNReal.ofReal s) = ENNReal.ofReal u →
      psEvalE V (ENNReal.ofReal s) = ENNReal.ofReal v →
      ∀ N : ℕ,
        ∑ n ∈ Finset.Icc (P + 1) N,
          (resTerm1 μ_Z δ α D R L_b F₀ U n +
            resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V n) * (ENNReal.ofReal s) ^ n ≤
          ENNReal.ofReal (ε / 4) ∧
        ∑ n ∈ Finset.Icc (P + 1) N,
          (resTermGen μ_Z δ α D R 2 Set.univ F₀ U n +
            resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V n) * (ENNReal.ofReal s) ^ n ≤
          ENNReal.ofReal (ε / 4) := by
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  have ha : 0 ≤ a := (blockCostScale_pos hα1 D R).le
  have hint_blk : Integrable
      (fun p : MarkedBlockTree ↦ Real.exp (θ * (ulamHarrisBallSize p.1 3 : ℝ))) P_blk := by
    rw [show P_blk = (gwTreeMeasure μ_Z).prod
      (Measure.infinitePi fun _ : List ℕ ↦ bernoulliMeasure true false δ) from
        markedBlockTreeMeasure_def μ_Z δ]
    exact hint.comp_fst (ν := Measure.infinitePi fun _ : List ℕ ↦ bernoulliMeasure true false δ)
  let M_θ : ℝ := ∫ p : MarkedBlockTree, Real.exp (θ * (ulamHarrisBallSize p.1 3 : ℝ)) ∂P_blk
  let M : ℝ := max M_θ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_int : ∫⁻ p, ENNReal.ofReal (Real.exp (θ * (ulamHarrisBallSize p.1 3 : ℝ))) ∂P_blk ≤
      ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_blk
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  let C₁ : ℝ := (2 / θ) * M
  let C₂ : ℝ := (8 / θ ^ 2) * M
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  let ε : ℝ := min (θ / (6 * w₂)) (1 / (48 * C₂ * w₂ ^ 2))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let δ_f : ℝ → ℝ := fun s ↦ max (f₀_fun s - 1) (g₀_fun s - 1)
  have hδ_cont : Continuous δ_f := (hf_cont.sub continuous_const).max (hg_cont.sub continuous_const)
  have hδ_zero : δ_f 0 = 0 := by simp [δ_f, hf_zero, hg_zero]
  let η_δ : ℝ := min (θ / 6) (min (1 / (48 * C₂ * w₂)) (ε / (48 * C₁)))
  have hη_δ : 0 < η_δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨s₁, hs₁_pos, hs₁⟩ := Metric.continuousAt_iff.mp hδ_cont.continuousAt η_δ hη_δ
  let s₀ : ℝ := min (s₁ / 2) (min (θ / (12 * a + 1)) (min (ε / (48 * (2 * a + 1) * C₁))
    (min (ε / (48 * (2 * a + 1) * C₂ * (η_δ + ε + 1))) (1 / (48 * (2 * a + 1) * C₂ * w₂)))))
  have hs₀ : 0 < s₀ := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  refine ⟨ε, hε, s₀, hs₀, fun {s u v U V} hs0 hss0 hu0 hue hv0 hve hU0 hV0 hUs hVs N ↦ ?_⟩
  have hδ_nn : 0 ≤ δ_f s := le_max_of_le_left (sub_nonneg.mpr (hf_ge1 s hs0))
  have hδ_le : δ_f s ≤ η_δ := by
    have hlt : dist s 0 < s₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
      exact hss0.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs₁_pos))
    have hd := hs₁ hlt
    rw [Real.dist_eq, hδ_zero, sub_zero, abs_of_nonneg hδ_nn] at hd
    exact hd.le
  have hs_s1 : s ≤ θ / (12 * a + 1) :=
    hss0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs_2a : s * (2 * a) ≤ θ / 6 := by
    have h1 : s * (12 * a + 1) ≤ θ := (le_div_iff₀ (by positivity)).mp hs_s1
    nlinarith [hs0, ha]
  have hδ_θ : δ_f s ≤ θ / 6 := hδ_le.trans (min_le_left _ _)
  have hw2_ε_θ : w₂ * ε ≤ θ / 6 := by
    have h1 : ε ≤ θ / (6 * w₂) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hsum_θ : s * (2 * a) + δ_f s + w₂ * ε ≤ θ / 2 := by linarith
  have hs_C1 : s * (2 * a) * C₁ ≤ ε / 48 := by
    have h1 : s ≤ ε / (48 * (2 * a + 1) * C₁) :=
      hss0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : s * (48 * (2 * a + 1) * C₁) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [hs0, ha, hC₁]
  have hδ_C1 : δ_f s * C₁ ≤ ε / 48 := by
    have h1 : δ_f s ≤ ε / (48 * C₁) := hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : δ_f s * (48 * C₁) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hs_C2_1 : s * (2 * a) * C₂ * (η_δ + ε) ≤ ε / 48 := by
    have h1 : s ≤ ε / (48 * (2 * a + 1) * C₂ * (η_δ + ε + 1)) :=
      hss0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have h2 : s * (48 * (2 * a + 1) * C₂ * (η_δ + ε + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp h1
    have hmul : (2 * a) * C₂ * (η_δ + ε) ≤ (2 * a + 1) * C₂ * (η_δ + ε + 1) := by
      nlinarith [ha, hC₂, hη_δ, hε]
    calc s * (2 * a) * C₂ * (η_δ + ε)
        = s * ((2 * a) * C₂ * (η_δ + ε)) := by ring
      _ ≤ s * ((2 * a + 1) * C₂ * (η_δ + ε + 1)) := mul_le_mul_of_nonneg_left hmul hs0
      _ ≤ ε / 48 := by linarith
  have hs_C2_2 : s * (2 * a) * C₂ * w₂ ≤ 1 / 48 := by
    have h1 : s ≤ 1 / (48 * (2 * a + 1) * C₂ * w₂) :=
      hss0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have h2 : s * (48 * (2 * a + 1) * C₂ * w₂) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    have hmul : (2 * a) * C₂ * w₂ ≤ (2 * a + 1) * C₂ * w₂ := by nlinarith [ha, hC₂, hw₂]
    calc s * (2 * a) * C₂ * w₂
        = s * ((2 * a) * C₂ * w₂) := by ring
      _ ≤ s * ((2 * a + 1) * C₂ * w₂) := mul_le_mul_of_nonneg_left hmul hs0
      _ ≤ 1 / 48 := by linarith
  have hδ_C2 : δ_f s * C₂ * w₂ ≤ 1 / 48 := by
    have h1 : δ_f s ≤ 1 / (48 * C₂ * w₂) :=
      hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : δ_f s * (48 * C₂ * w₂) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have he_C2 : w₂ * ε * C₂ * w₂ ≤ 1 / 48 := by
    have h1 : ε ≤ 1 / (48 * C₂ * w₂ ^ 2) := min_le_right _ _
    have h2 : ε * (48 * C₂ * w₂ ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith [show w₂ * ε * C₂ * w₂ * 48 = ε * (48 * C₂ * w₂ ^ 2) by ring]
  have hη_δ_θ : η_δ ≤ θ / 6 := min_le_left _ _
  have hres1 := psEvalE_resTerm1_contraction_aux μ_Z δ hα0 hα1 D R L_b P hθ hM_pos.le hε hs0 hu0
    hue hη_δ hM_int hF0 hU0 (hf_ge1 s hs0) ((le_max_left _ _).trans hδ_le) (hFs s hs0) hUs
    (by change s * (2 * a) + η_δ ≤ θ / 2; linarith) hs_C1 hs_C2_1 N
  have hres2 := psEvalE_resTermGen_contraction_aux μ_Z δ hα1 D R 2 P (by omega) Set.univ
    MeasurableSet.univ hθ hM_pos.le hε hw₂ hs0 hδ_nn hu0
    (hue.trans (le_mul_of_one_le_left hε.le hw₂)) hM_int hF0 hU0 (hf_ge1 s hs0)
    (le_max_left _ _) (hFs s hs0) hUs hsum_θ hs_C1 hδ_C1 hs_C2_2 hδ_C2 he_C2 N
  have hres3 := psEvalE_resTermGen_contraction_aux μ_Z δ hα1 D R 3 P le_rfl blockNearMarkEvent
    measurableSet_blockNearMarkEvent hθ hM_pos.le hε hw₂ hs0 hδ_nn hv0 hve hM_int hG0 hV0
    (hg_ge1 s hs0) (le_max_right _ _) (hGs s hs0) hVs hsum_θ hs_C1 hδ_C1 hs_C2_2 hδ_C2 he_C2 N
  simp_rw [add_mul, Finset.sum_add_distrib]
  refine ⟨(add_le_add hres1 hres3).trans ?_, (add_le_add hres2 hres3).trans ?_⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Exponential moment integrability of the infinite-horizon block-tree messages
$\mathsf{X}^{\mathrm{block}}$ and $\mathsf{Y}^{\mathrm{block}}$ (`prop:block-message-bound`,
part 3). -/
theorem block_message_bound (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (D R L_b : ℕ) {P : ℕ} (hP : 2 ≤ P)
    (hexpZ : ∃ t_Z > 0, Integrable (fun z : ℕ ↦ Real.exp (t_Z * (z : ℝ))) μ_Z)
    (hmom1 : blockDecay α L_b * (offspringMean μ_Z) ^ (1 / (P : ℝ)) ≤ 1 / 4)
    (hmom2 : ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
        1 / 4)
    (hmom3 : ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ)) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
        1 / 16) :
    (∀ᵐ p ∂markedBlockTreeMeasure μ_Z δ,
      blockTreeMsgX α D R L_b p.1 p.2 ≠ ⊤ ∧ blockTreeMsgY α D R L_b p.1 p.2 ≠ ⊤) ∧
    ∃ s > 0,
      Integrable (fun p : MarkedBlockTree ↦
        Real.exp (s * (blockTreeMsgX α D R L_b p.1 p.2).toReal))
        (markedBlockTreeMeasure μ_Z δ) ∧
      Integrable (fun p : MarkedBlockTree ↦
        Real.exp (s * (blockTreeMsgY α D R L_b p.1 p.2).toReal))
        (markedBlockTreeMeasure μ_Z δ) := by
  obtain ⟨t_Z, ht_Z, hint_Z⟩ := hexpZ
  have := hasFiniteOffspringMean_of_integrable_exp μ_Z ht_Z hint_Z
  obtain ⟨θ, hθ, hint⟩ := population_exp_moment_exists μ_Z ht_Z hint_Z 3
  obtain ⟨H_ub, hH0, K_ub, hK0, hlp⟩ :=
    blockTreeMsgCut_lp_le μ_Z δ hα0 hα1 D R L_b hP ⟨t_Z, ht_Z, hint_Z⟩ hmom1 hmom2 hmom3
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let F₀ : ℕ → ℝ≥0∞ := fun j ↦ if j ≤ P then ENNReal.ofReal (H_ub ^ j / (j ! : ℝ)) else 0
  let G₀ : ℕ → ℝ≥0∞ := fun j ↦ if j ≤ P then ENNReal.ofReal (K_ub ^ j / (j ! : ℝ)) else 0
  let f₀_fun : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range (P + 1), (H_ub ^ j / (j ! : ℝ)) * s ^ j
  let g₀_fun : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range (P + 1), (K_ub ^ j / (j ! : ℝ)) * s ^ j
  have hF0 : F₀ 0 = 1 := by simp [F₀]
  have hG0 : G₀ 0 = 1 := by simp [G₀]
  have hF_top : ∀ j, F₀ j ≠ ⊤ := fun j ↦ by dsimp only [F₀]; split_ifs <;> simp
  have hG_top : ∀ j, G₀ j ≠ ⊤ := fun j ↦ by dsimp only [G₀]; split_ifs <;> simp
  have hf_cont : Continuous f₀_fun := by fun_prop
  have hg_cont : Continuous g₀_fun := by fun_prop
  have hf_zero : f₀_fun 0 = 1 := by
    dsimp only [f₀_fun]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [zero_pow hj])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos P)) h)]
    simp
  have hg_zero : g₀_fun 0 = 1 := by
    dsimp only [g₀_fun]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [zero_pow hj])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos P)) h)]
    simp
  have hf_ge1 (s : ℝ) (hs : 0 ≤ s) : 1 ≤ f₀_fun s := by
    have h0 : 0 ∈ Finset.range (P + 1) := Finset.mem_range.mpr (Nat.succ_pos P)
    have h1 := Finset.single_le_sum (f := fun j ↦ (H_ub ^ j / (j ! : ℝ)) * s ^ j)
      (fun j _ ↦ mul_nonneg (div_nonneg (pow_nonneg hH0 j) (Nat.cast_nonneg _)) (pow_nonneg hs j))
      h0
    simpa using h1
  have hg_ge1 (s : ℝ) (hs : 0 ≤ s) : 1 ≤ g₀_fun s := by
    have h0 : 0 ∈ Finset.range (P + 1) := Finset.mem_range.mpr (Nat.succ_pos P)
    have h1 := Finset.single_le_sum (f := fun j ↦ (K_ub ^ j / (j ! : ℝ)) * s ^ j)
      (fun j _ ↦ mul_nonneg (div_nonneg (pow_nonneg hK0 j) (Nat.cast_nonneg _)) (pow_nonneg hs j))
      h0
    simpa using h1
  have hFs (s : ℝ) (hs : 0 ≤ s) : psEvalE F₀ (ENNReal.ofReal s) = ENNReal.ofReal (f₀_fun s) :=
    psEvalE_poly_eq (fun j ↦ div_nonneg (pow_nonneg hH0 j) (Nat.cast_nonneg _)) P hs
  have hGs (s : ℝ) (hs : 0 ≤ s) : psEvalE G₀ (ENNReal.ofReal s) = ENNReal.ofReal (g₀_fun s) :=
    psEvalE_poly_eq (fun j ↦ div_nonneg (pow_nonneg hK0 j) (Nat.cast_nonneg _)) P hs
  obtain ⟨hB00_0, hB00_1, hB01_0, hB01_1, hB10_0, hB_prod, hB_det, hB_row0, hB_row1⟩ :=
    blockBoundMatrix_entries_le μ_Z δ hα0 hα1 L_b hP ⟨t_Z, ht_Z, hint_Z⟩ hmom1 hmom2 hmom3
  set B := blockBoundMatrix μ_Z δ α L_b P
  set w₂ : ℝ := 1 + 4 * (offspringMean μ_Z) ^ 2
  have hw₂ : 1 ≤ w₂ := le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
  obtain ⟨ε, hε, s₀, hs₀, hcontr⟩ := psEvalE_resTerms_contraction μ_Z δ hα0.le hα1 D R L_b P hθ
    hint hF0 hG0 hf_cont hg_cont hf_zero hg_zero hf_ge1 hg_ge1 hFs hGs hw₂
  have huv := uvSeq_props μ_Z δ hα0 hα1 D R L_b P hθ hint hF0 hG0 hF_top hG_top
    ⟨hB00_0, hB00_1, hB01_0, hB01_1, hB10_0, hB_prod, hB_det⟩
  have hmaj := lintegral_psExpE_cut_le_majorant μ_Z δ hα0 hα1 D R L_b P hP ⟨t_Z, ht_Z, hint_Z⟩
    hmom1 hmom2 hmom3 hθ hint hH0 hK0 hlp
  dsimp only at hmaj
  have hUV_bound (N : ℕ) :
      (∑ k ∈ Finset.Icc (P + 1) N, (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).1 * s₀ ^ k) ≤ ε ∧
      (∑ k ∈ Finset.Icc (P + 1) N, (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).2 * s₀ ^ k) ≤ w₂ * ε := by
    let uN_real : ℕ → ℝ := fun k ↦ if k ≤ N then (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).1 else 0
    let vN_real : ℕ → ℝ := fun k ↦ if k ≤ N then (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).2 else 0
    have huN0 (k : ℕ) : 0 ≤ uN_real k := by
      dsimp only [uN_real]; split_ifs; exacts [(huv k).1, le_rfl]
    have hvN0 (k : ℕ) : 0 ≤ vN_real k := by
      dsimp only [vN_real]; split_ifs; exacts [(huv k).2.1, le_rfl]
    have huN_low (k : ℕ) (hk : k ≤ P) : uN_real k = 0 := by
      simp [uN_real, uvSeq_of_le μ_Z δ α D R L_b P F₀ G₀ hk]
    have hvN_low (k : ℕ) (hk : k ≤ P) : vN_real k = 0 := by
      simp [vN_real, uvSeq_of_le μ_Z δ α D R L_b P F₀ G₀ hk]
    let U_N : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (uN_real k)
    let V_N : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (vN_real k)
    have hU_N0 : U_N 0 = 0 := by simp [U_N, huN_low 0 (Nat.zero_le P)]
    have hV_N0 : V_N 0 = 0 := by simp [V_N, hvN_low 0 (Nat.zero_le P)]
    let u_N : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.Icc (P + 1) N, uN_real k * s ^ k
    let v_N : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.Icc (P + 1) N, vN_real k * s ^ k
    have hu_eq : u_N s₀ =
        ∑ k ∈ Finset.Icc (P + 1) N, (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).1 * s₀ ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [uN_real, (Finset.mem_Icc.mp hk).2]
    have hv_eq : v_N s₀ =
        ∑ k ∈ Finset.Icc (P + 1) N, (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).2 * s₀ ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [vN_real, (Finset.mem_Icc.mp hk).2]
    let psi_N : ℝ → ℝ := fun s ↦ max (u_N s) (v_N s / w₂)
    have hpsi_cont : Continuous psi_N := by fun_prop
    have hpsi0 : psi_N 0 = 0 := by
      have h0_not : (0 : ℕ) ∉ Finset.Icc (P + 1) N := by simp
      have hu0 : u_N 0 = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have hk0 : k ≠ 0 := by rintro rfl; exact h0_not hk
        simp [zero_pow hk0]
      have hv0 : v_N 0 = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have hk0 : k ≠ 0 := by rintro rfl; exact h0_not hk
        simp [zero_pow hk0]
      simp [psi_N, hu0, hv0]
    have hstep {s : ℝ} (hs : 0 ≤ s) (hss : s ≤ s₀) (hpsis : psi_N s ≤ ε) :
        psi_N s ≤ (13 / 16) * ε := by
      have hu_nn : 0 ≤ u_N s := Finset.sum_nonneg fun k _ ↦ mul_nonneg (huN0 k) (pow_nonneg hs k)
      have hv_nn : 0 ≤ v_N s := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hvN0 k) (pow_nonneg hs k)
      have hu_le : u_N s ≤ ε := (le_max_left _ _).trans hpsis
      have hv_le : v_N s ≤ w₂ * ε := by
        have := (div_le_iff₀ (by positivity : 0 < w₂)).mp ((le_max_right _ _).trans hpsis)
        linarith
      have hU_eq_trunc : U_N = fun k ↦ if k ≤ N then ENNReal.ofReal (uN_real k) else 0 :=
        funext fun k ↦ by dsimp only [U_N, uN_real]; split_ifs <;> simp
      have hV_eq_trunc : V_N = fun k ↦ if k ≤ N then ENNReal.ofReal (vN_real k) else 0 :=
        funext fun k ↦ by dsimp only [V_N, vN_real]; split_ifs <;> simp
      have hUs : psEvalE U_N (ENNReal.ofReal s) = ENNReal.ofReal (u_N s) := by
        rw [hU_eq_trunc]; exact psEvalE_trunc_eq (N := N) huN0 huN_low hs
      have hVs : psEvalE V_N (ENNReal.ofReal s) = ENNReal.ofReal (v_N s) := by
        rw [hV_eq_trunc]; exact psEvalE_trunc_eq (N := N) hvN0 hvN_low hs
      have hc := hcontr hs hss hu_nn hu_le hv_nn hv_le hU_N0 hV_N0 hUs hVs N
      have hle_sum_x (n : ℕ) (hn : n ∈ Finset.Icc (P + 1) N) :
          U_N n * (ENNReal.ofReal s) ^ n ≤
            ENNReal.ofReal (B 0 0) * (U_N n * (ENNReal.ofReal s) ^ n) +
            ENNReal.ofReal (B 0 1) * (V_N n * (ENNReal.ofReal s) ^ n) +
            (resTerm1 μ_Z δ α D R L_b F₀ U_N n +
              resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_N n) * (ENNReal.ofReal s) ^ n := by
        have hmem := Finset.mem_Icc.mp hn
        obtain ⟨_, _, hrec⟩ := huv n
        obtain ⟨hux, _⟩ := hrec hmem.1
        dsimp only at hux
        have hU_eq : U_N n = ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).1 := by
          simp [U_N, uN_real, hmem.2]
        have hV_eq : V_N n = ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).2 := by
          simp [V_N, vN_real, hmem.2]
        have hU_prev : ∀ k, (if k < n then ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).1
            else 0) ≤ U_N k := fun k ↦ by
          split_ifs with hkn
          · simp [U_N, uN_real, show k ≤ N by omega]
          · exact zero_le
        have hV_prev : ∀ k, (if k < n then ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).2
            else 0) ≤ V_N k := fun k ↦ by
          split_ifs with hkn
          · simp [V_N, vN_real, show k ≤ N by omega]
          · exact zero_le
        rw [hU_eq]; nth_rw 1 [hux]
        refine (mul_le_mul' (add_le_add le_rfl (add_le_add (resTerm1_mono hU_prev n)
          (resTermGen_mono hV_prev n))) le_rfl).trans_eq ?_
        rw [← hU_eq, ← hV_eq]; ring
      have hle_sum_y (n : ℕ) (hn : n ∈ Finset.Icc (P + 1) N) :
          V_N n * (ENNReal.ofReal s) ^ n ≤
            ENNReal.ofReal (B 1 0) * (U_N n * (ENNReal.ofReal s) ^ n) +
            ENNReal.ofReal (B 0 1) * (V_N n * (ENNReal.ofReal s) ^ n) +
            (resTermGen μ_Z δ α D R 2 Set.univ F₀ U_N n +
              resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_N n) * (ENNReal.ofReal s) ^ n := by
        have hmem := Finset.mem_Icc.mp hn
        obtain ⟨_, _, hrec⟩ := huv n
        obtain ⟨_, huy⟩ := hrec hmem.1
        dsimp only at huy
        have hU_eq : U_N n = ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).1 := by
          simp [U_N, uN_real, hmem.2]
        have hV_eq : V_N n = ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).2 := by
          simp [V_N, vN_real, hmem.2]
        have hU_prev : ∀ k, (if k < n then ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).1
            else 0) ≤ U_N k := fun k ↦ by
          split_ifs with hkn
          · simp [U_N, uN_real, show k ≤ N by omega]
          · exact zero_le
        have hV_prev : ∀ k, (if k < n then ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).2
            else 0) ≤ V_N k := fun k ↦ by
          split_ifs with hkn
          · simp [V_N, vN_real, show k ≤ N by omega]
          · exact zero_le
        rw [hV_eq]; nth_rw 1 [huy]
        refine (mul_le_mul' (add_le_add le_rfl (add_le_add (resTermGen_mono hU_prev n)
          (resTermGen_mono hV_prev n))) le_rfl).trans_eq ?_
        rw [← hU_eq, ← hV_eq]; ring
      have hU_sum_eq : ∑ n ∈ Finset.Icc (P + 1) N, U_N n * (ENNReal.ofReal s) ^ n =
          ENNReal.ofReal (u_N s) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (huN0 k) (pow_nonneg hs k)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul
          (huN0 k)]
      have hV_sum_eq : ∑ n ∈ Finset.Icc (P + 1) N, V_N n * (ENNReal.ofReal s) ^ n =
          ENNReal.ofReal (v_N s) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hvN0 k) (pow_nonneg hs k)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul
          (hvN0 k)]
      have hux_real : u_N s ≤ B 0 0 * u_N s + B 0 1 * v_N s + ε / 4 := by
        have hs1 : ENNReal.ofReal (u_N s) ≤
            ENNReal.ofReal (B 0 0) * ENNReal.ofReal (u_N s) +
            ENNReal.ofReal (B 0 1) * ENNReal.ofReal (v_N s) + ENNReal.ofReal (ε / 4) := by
          calc ENNReal.ofReal (u_N s)
              = ∑ n ∈ Finset.Icc (P + 1) N, U_N n * (ENNReal.ofReal s) ^ n := hU_sum_eq.symm
            _ ≤ ∑ n ∈ Finset.Icc (P + 1) N,
                  (ENNReal.ofReal (B 0 0) * (U_N n * (ENNReal.ofReal s) ^ n) +
                    ENNReal.ofReal (B 0 1) * (V_N n * (ENNReal.ofReal s) ^ n) +
                    (resTerm1 μ_Z δ α D R L_b F₀ U_N n +
                      resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_N n) *
                      (ENNReal.ofReal s) ^ n) := Finset.sum_le_sum hle_sum_x
            _ ≤ ENNReal.ofReal (B 0 0) * ENNReal.ofReal (u_N s) +
                  ENNReal.ofReal (B 0 1) * ENNReal.ofReal (v_N s) + ENNReal.ofReal (ε / 4) := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hU_sum_eq, hV_sum_eq]
                exact add_le_add le_rfl hc.1
        rw [← ENNReal.ofReal_mul hB00_0, ← ENNReal.ofReal_mul hB01_0,
          ← ENNReal.ofReal_add (mul_nonneg hB00_0 hu_nn) (mul_nonneg hB01_0 hv_nn),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hB00_0 hu_nn) (mul_nonneg hB01_0 hv_nn))
            (by positivity)] at hs1
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hs1
      have huy_real : v_N s ≤ B 1 0 * u_N s + B 0 1 * v_N s + ε / 4 := by
        have hs2 : ENNReal.ofReal (v_N s) ≤
            ENNReal.ofReal (B 1 0) * ENNReal.ofReal (u_N s) +
            ENNReal.ofReal (B 0 1) * ENNReal.ofReal (v_N s) + ENNReal.ofReal (ε / 4) := by
          calc ENNReal.ofReal (v_N s)
              = ∑ n ∈ Finset.Icc (P + 1) N, V_N n * (ENNReal.ofReal s) ^ n := hV_sum_eq.symm
            _ ≤ ∑ n ∈ Finset.Icc (P + 1) N,
                  (ENNReal.ofReal (B 1 0) * (U_N n * (ENNReal.ofReal s) ^ n) +
                    ENNReal.ofReal (B 0 1) * (V_N n * (ENNReal.ofReal s) ^ n) +
                    (resTermGen μ_Z δ α D R 2 Set.univ F₀ U_N n +
                      resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_N n) *
                      (ENNReal.ofReal s) ^ n) := Finset.sum_le_sum hle_sum_y
            _ ≤ ENNReal.ofReal (B 1 0) * ENNReal.ofReal (u_N s) +
                  ENNReal.ofReal (B 0 1) * ENNReal.ofReal (v_N s) + ENNReal.ofReal (ε / 4) := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hU_sum_eq, hV_sum_eq]
                exact add_le_add le_rfl hc.2
        rw [← ENNReal.ofReal_mul hB10_0, ← ENNReal.ofReal_mul hB01_0,
          ← ENNReal.ofReal_add (mul_nonneg hB10_0 hu_nn) (mul_nonneg hB01_0 hv_nn),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hB10_0 hu_nn) (mul_nonneg hB01_0 hv_nn))
            (by positivity)] at hs2
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hs2
      have hrow0 : B 0 0 * u_N s + B 0 1 * v_N s ≤ (9 / 16) * ε := by
        calc B 0 0 * u_N s + B 0 1 * v_N s
            ≤ B 0 0 * ε + B 0 1 * (w₂ * ε) :=
              add_le_add (mul_le_mul_of_nonneg_left hu_le hB00_0)
                (mul_le_mul_of_nonneg_left hv_le hB01_0)
          _ = (B 0 0 * 1 + B 0 1 * w₂) * ε := by ring
          _ ≤ (9 / 16) * ε := mul_le_mul_of_nonneg_right hB_row0 hε.le
      have hrow1 : B 1 0 * u_N s + B 0 1 * v_N s ≤ (9 / 16) * w₂ * ε := by
        calc B 1 0 * u_N s + B 0 1 * v_N s
            ≤ B 1 0 * ε + B 0 1 * (w₂ * ε) :=
              add_le_add (mul_le_mul_of_nonneg_left hu_le hB10_0)
                (mul_le_mul_of_nonneg_left hv_le hB01_0)
          _ = (B 1 0 * 1 + B 0 1 * w₂) * ε := by ring
          _ ≤ ((9 / 16) * w₂) * ε := mul_le_mul_of_nonneg_right hB_row1 hε.le
          _ = (9 / 16) * w₂ * ε := by ring
      have hv_div : v_N s / w₂ ≤ (13 / 16) * ε := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : ε / 4 ≤ (1 / 4) * w₂ * ε := by nlinarith [hw₂, hε]
        linarith
      exact max_le (by linarith) hv_div
    have hpsi_lt : psi_N s₀ < ε := by
      by_contra! hge
      have him := intermediate_value_Icc hs₀.le hpsi_cont.continuousOn
      obtain ⟨s_star, hs_mem, hs_eq⟩ := him ⟨hpsi0.le.trans hε.le, hge⟩
      have hs_bad := hstep hs_mem.1 hs_mem.2 hs_eq.le
      linarith
    have hu_fin : u_N s₀ ≤ ε := (le_max_left _ _).trans hpsi_lt.le
    have hv_fin : v_N s₀ ≤ w₂ * ε := by
      have := (div_le_iff₀ (by positivity : 0 < w₂)).mp ((le_max_right _ _).trans hpsi_lt.le)
      linarith
    exact ⟨hu_eq ▸ hu_fin, hv_eq ▸ hv_fin⟩
  have hexp_sup_X :
      (⨆ h, ∫⁻ p, ENNReal.ofReal (Real.exp (s₀ * blockTreeMsgCutX α D R L_b h p.1 p.2))
        ∂P_blk) < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun h ↦ ?_) (ENNReal.ofReal_lt_top (r := f₀_fun s₀ + ε))
    have hpt (p : MarkedBlockTree) :
        ENNReal.ofReal (Real.exp (s₀ * blockTreeMsgCutX α D R L_b h p.1 p.2)) =
          ∑' n : ℕ, psExpE (blockTreeMsgCutX α D R L_b h p.1 p.2) n * (ENNReal.ofReal s₀) ^ n := by
      rw [blockTreeMsgCutX_def, ← psEvalE_def,
        psEvalE_psExpE (blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _) hs₀.le]
    simp_rw [hpt]
    rw [lintegral_tsum fun n ↦
      ((measurable_psExpE (measurable_blockTreeMsgCutX α D R L_b h) n).mul_const _).aemeasurable]
    simp_rw [lintegral_mul_const _ (measurable_psExpE (measurable_blockTreeMsgCutX α D R L_b h) _)]
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    have hsplit : Finset.range N =
        (Finset.range N).filter (· ≤ P) ∪ Finset.Icc (P + 1) (N - 1) := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    have hdisj : Disjoint ((Finset.range N).filter (· ≤ P)) (Finset.Icc (P + 1) (N - 1)) :=
      Finset.disjoint_left.mpr fun n hn1 hn2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2; omega
    calc ∑ n ∈ Finset.range N,
          (∫⁻ p, psExpE (blockTreeMsgCutX α D R L_b h p.1 p.2) n ∂P_blk) * (ENNReal.ofReal s₀) ^ n
        ≤ ∑ n ∈ Finset.range N, (F₀ n + ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).1) *
            (ENNReal.ofReal s₀) ^ n := Finset.sum_le_sum fun n _ ↦ mul_le_mul' (hmaj h n).1 le_rfl
      _ = ∑ n ∈ Finset.range N, F₀ n * (ENNReal.ofReal s₀) ^ n +
            ∑ n ∈ Finset.range N, ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).1 *
              (ENNReal.ofReal s₀) ^ n := by simp_rw [add_mul, Finset.sum_add_distrib]
      _ ≤ psEvalE F₀ (ENNReal.ofReal s₀) +
            ENNReal.ofReal (∑ n ∈ Finset.Icc (P + 1) (N - 1),
              (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).1 * s₀ ^ n) := by
          refine add_le_add (by rw [psEvalE_def]; exact sum_le_tsum _) ?_
          rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero (fun n hn ↦ by
              simp [uvSeq_of_le μ_Z δ α D R L_b P F₀ G₀ (Finset.mem_filter.mp hn).2]), zero_add,
            ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (huv n).1 (pow_nonneg hs₀.le n)]
          exact le_of_eq (Finset.sum_congr rfl fun n _ ↦ by
            rw [← ENNReal.ofReal_pow hs₀.le, ← ENNReal.ofReal_mul (huv n).1])
      _ ≤ ENNReal.ofReal (f₀_fun s₀) + ENNReal.ofReal ε :=
          add_le_add (hFs s₀ hs₀.le).le (ENNReal.ofReal_le_ofReal (hUV_bound (N - 1)).1)
      _ = ENNReal.ofReal (f₀_fun s₀ + ε) :=
          (ENNReal.ofReal_add (zero_le_one.trans (hf_ge1 s₀ hs₀.le)) hε.le).symm
  have hexp_sup_Y :
      (⨆ h, ∫⁻ p, ENNReal.ofReal (Real.exp (s₀ * blockTreeMsgCutY α D R L_b h p.1 p.2))
        ∂P_blk) < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun h ↦ ?_) (ENNReal.ofReal_lt_top (r := g₀_fun s₀ + w₂ * ε))
    have hpt (p : MarkedBlockTree) :
        ENNReal.ofReal (Real.exp (s₀ * blockTreeMsgCutY α D R L_b h p.1 p.2)) =
          ∑' n : ℕ, psExpE (blockTreeMsgCutY α D R L_b h p.1 p.2) n * (ENNReal.ofReal s₀) ^ n := by
      rw [blockTreeMsgCutY_def, ← psEvalE_def,
        psEvalE_psExpE (blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _) hs₀.le]
    simp_rw [hpt]
    rw [lintegral_tsum fun n ↦
      ((measurable_psExpE (measurable_blockTreeMsgCutY α D R L_b h) n).mul_const _).aemeasurable]
    simp_rw [lintegral_mul_const _ (measurable_psExpE (measurable_blockTreeMsgCutY α D R L_b h) _)]
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    have hsplit : Finset.range N =
        (Finset.range N).filter (· ≤ P) ∪ Finset.Icc (P + 1) (N - 1) := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    have hdisj : Disjoint ((Finset.range N).filter (· ≤ P)) (Finset.Icc (P + 1) (N - 1)) :=
      Finset.disjoint_left.mpr fun n hn1 hn2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2; omega
    calc ∑ n ∈ Finset.range N,
          (∫⁻ p, psExpE (blockTreeMsgCutY α D R L_b h p.1 p.2) n ∂P_blk) * (ENNReal.ofReal s₀) ^ n
        ≤ ∑ n ∈ Finset.range N, (G₀ n + ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).2) *
            (ENNReal.ofReal s₀) ^ n := Finset.sum_le_sum fun n _ ↦ mul_le_mul' (hmaj h n).2 le_rfl
      _ = ∑ n ∈ Finset.range N, G₀ n * (ENNReal.ofReal s₀) ^ n +
            ∑ n ∈ Finset.range N, ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).2 *
              (ENNReal.ofReal s₀) ^ n := by simp_rw [add_mul, Finset.sum_add_distrib]
      _ ≤ psEvalE G₀ (ENNReal.ofReal s₀) +
            ENNReal.ofReal (∑ n ∈ Finset.Icc (P + 1) (N - 1),
              (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).2 * s₀ ^ n) := by
          refine add_le_add (by rw [psEvalE_def]; exact sum_le_tsum _) ?_
          rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero (fun n hn ↦ by
              simp [uvSeq_of_le μ_Z δ α D R L_b P F₀ G₀ (Finset.mem_filter.mp hn).2]), zero_add,
            ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (huv n).2.1 (pow_nonneg hs₀.le n)]
          exact le_of_eq (Finset.sum_congr rfl fun n _ ↦ by
            rw [← ENNReal.ofReal_pow hs₀.le, ← ENNReal.ofReal_mul (huv n).2.1])
      _ ≤ ENNReal.ofReal (g₀_fun s₀) + ENNReal.ofReal (w₂ * ε) :=
          add_le_add (hGs s₀ hs₀.le).le (ENNReal.ofReal_le_ofReal (hUV_bound (N - 1)).2)
      _ = ENNReal.ofReal (g₀_fun s₀ + w₂ * ε) :=
          (ENNReal.ofReal_add (zero_le_one.trans (hg_ge1 s₀ hs₀.le))
            (mul_nonneg (zero_le_one.trans hw₂) hε.le)).symm
  have hX_fin := integrable_exp_toReal_of_lintegral_iSup_lt_top P_blk hs₀
    (fun h ↦ measurable_blockTreeMsgCutX α D R L_b h)
    (fun h p ↦ blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _)
    (fun h12 p ↦ blockTreeMsgCut_mono hα0.le hα1 D R L_b p.1 p.2 false h12 []) hexp_sup_X
  have hY_fin := integrable_exp_toReal_of_lintegral_iSup_lt_top P_blk hs₀
    (fun h ↦ measurable_blockTreeMsgCutY α D R L_b h)
    (fun h p ↦ blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _)
    (fun h12 p ↦ blockTreeMsgCut_mono hα0.le hα1 D R L_b p.1 p.2 true h12 []) hexp_sup_Y
  simp_rw [← blockTreeMsgX_def] at hX_fin
  simp_rw [← blockTreeMsgY_def] at hY_fin
  exact ⟨hX_fin.1.and hY_fin.1, s₀, hs₀, hX_fin.2, hY_fin.2⟩

end BlockExponentialFiniteness

end Papers.arxiv_2610_25391
