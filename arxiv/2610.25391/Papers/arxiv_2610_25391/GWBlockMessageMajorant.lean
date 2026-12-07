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

public import Papers.arxiv_2610_25391.GWBlockMessage
public import Papers.arxiv_2610_25391.GWBlockMessageLp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Independence.InfinitePi

/-!
# Block-Tree Residual Series and Power-Series Majorant (`prop:block-message-bound`)

Formalizes the residual series operators (`resTerm1`, `resTermGen`), $2 \times 2$ matrix norm
estimates (`blockBoundMatrix_entries_le`), non-negative majorant recursion (`uvSeq`,
`uvSeq_props`), and the coefficient-wise majorant bound (`lintegral_psExpE_cut_le_majorant`) for
`arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.resTerm1`, `Papers.arxiv_2610_25391.resTermGen`.
- `Papers.arxiv_2610_25391.blockBoundMatrix_entries_le`,
  `Papers.arxiv_2610_25391.uvSeq`, `Papers.arxiv_2610_25391.uvSeq_props`,
  `Papers.arxiv_2610_25391.lintegral_psExpE_cut_le_majorant`.

## Source correspondence

`appendix/Poisson-estimation.tex` (`arXiv:2610.25391v2`, lines
426–676).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat Topology Matrix

/-! ### 1. Residual Series, Matrix Bounds, and Coefficient-Wise Majorant -/

section BlockMajorant

/-- Residual series operator for first-level block-message bounds on `(blockNearMarkEvent)ᶜ`. -/
noncomputable def resTerm1 (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ)
    (D R L_b : ℕ) (F₀ U : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  let β := blockDecay α L_b
  ∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) n ∂P_blk +
    ∑ r ∈ Finset.Ico 1 n,
      (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk) *
        (ENNReal.ofReal β) ^ (n - r) * F₀ (n - r) +
    ∑ r ∈ Finset.Ico 1 n,
      (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk) *
        (ENNReal.ofReal β) ^ (n - r) * U (n - r)

/-- Definitional equation for `resTerm1`. -/
lemma resTerm1_def (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ)
    (D R L_b : ℕ) (F₀ U : ℕ → ℝ≥0∞) (n : ℕ) :
    resTerm1 μ_Z δ α D R L_b F₀ U n =
      ∫⁻ p, psExpE (blockCostScale α D R * (1 + (p.1 [] : ℝ))) n
          ∂markedBlockTreeMeasure μ_Z δ +
        ∑ r ∈ Finset.Ico 1 n,
          (∫⁻ p, psExpE (blockCostScale α D R * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞)
              ∂markedBlockTreeMeasure μ_Z δ) *
            (ENNReal.ofReal (blockDecay α L_b)) ^ (n - r) * F₀ (n - r) +
        ∑ r ∈ Finset.Ico 1 n,
          (∫⁻ p, psExpE (blockCostScale α D R * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞)
              ∂markedBlockTreeMeasure μ_Z δ) *
            (ENNReal.ofReal (blockDecay α L_b)) ^ (n - r) * U (n - r) := by rfl

/-- Residual series operator for generation-`k` block-message bounds over event `E`. -/
noncomputable def resTermGen (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ)
    (D R k : ℕ) (E : Set MarkedBlockTree) (G₀ V : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  ∑ r ∈ Finset.range (n + 1),
    ∫⁻ p, E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) r *
      psPowE G₀ (ulamHarrisGenSize q.1 k) (n - r)) p ∂P_blk +
  ∑ r ∈ Finset.Ico 1 (n + 1),
    ∫⁻ p, E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) r *
      ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
        psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1)) (n - r))) p
      ∂P_blk +
  ∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
    psMulE V (psTail1 (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1))) n) p
    ∂P_blk

/-- Definitional equation for `resTermGen`. -/
lemma resTermGen_def (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ)
    (D R k : ℕ) (E : Set MarkedBlockTree) (G₀ V : ℕ → ℝ≥0∞) (n : ℕ) :
    resTermGen μ_Z δ α D R k E G₀ V n =
      ∑ r ∈ Finset.range (n + 1),
        ∫⁻ p, E.indicator (fun q ↦ psExpE (blockCumCost (blockCostScale α D R) k q.1) r *
          psPowE G₀ (ulamHarrisGenSize q.1 k) (n - r)) p ∂markedBlockTreeMeasure μ_Z δ +
      ∑ r ∈ Finset.Ico 1 (n + 1),
        ∫⁻ p, E.indicator (fun q ↦ psExpE (blockCumCost (blockCostScale α D R) k q.1) r *
          ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
            psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1)) (n - r))) p
          ∂markedBlockTreeMeasure μ_Z δ +
      ∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
        psMulE V (psTail1 (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1))) n) p
        ∂markedBlockTreeMeasure μ_Z δ := by rfl

/-- Monotonicity of `resTerm1` in the residual sequence `U`. -/
lemma resTerm1_mono {μ_Z : Measure ℕ} {δ : unitInterval} {α : ℝ} {D R L_b : ℕ}
    {F₀ U₁ U₂ : ℕ → ℝ≥0∞} (hU : ∀ k, U₁ k ≤ U₂ k) (n : ℕ) :
    resTerm1 μ_Z δ α D R L_b F₀ U₁ n ≤ resTerm1 μ_Z δ α D R L_b F₀ U₂ n := by
  refine add_le_add le_rfl (Finset.sum_le_sum fun r _ ↦ mul_le_mul' le_rfl (hU _))

/-- Monotonicity of `resTermGen` in the residual sequence `V`. -/
lemma resTermGen_mono {μ_Z : Measure ℕ} {δ : unitInterval} {α : ℝ} {D R k : ℕ}
    {E : Set MarkedBlockTree} {G₀ V₁ V₂ : ℕ → ℝ≥0∞} (hV : ∀ m, V₁ m ≤ V₂ m) (n : ℕ) :
    resTermGen μ_Z δ α D R k E G₀ V₁ n ≤ resTermGen μ_Z δ α D R k E G₀ V₂ n := by
  have hmul (d m : ℕ) : psMulE V₁ (psPowE (fun j ↦ G₀ j + V₁ j) d) m ≤
      psMulE V₂ (psPowE (fun j ↦ G₀ j + V₂ j) d) m :=
    psMulE_mono hV (psPowE_mono (fun j ↦ add_le_add le_rfl (hV j)) d) m
  refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun r _ ↦
    lintegral_mono fun p ↦ Set.indicator_le_indicator
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hmul _ _)))))
    (lintegral_mono fun p ↦ Set.indicator_le_indicator (mul_le_mul' le_rfl (psMulE_mono hV
      (fun m ↦ psTail1_mono (psPowE_mono (fun j ↦ add_le_add le_rfl (hV j)) _) m) n)))

/-- Finiteness of `resTerm1` when `F₀` is everywhere finite and `U` is finite through degree `n`. -/
lemma resTerm1_lt_top (μ_Z : Measure ℕ) (δ : unitInterval)
    {α : ℝ} (hα1 : α < 1) (D R L_b : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * (ulamHarrisBallSize ω 3 : ℝ))) (gwTreeMeasure μ_Z))
    {F₀ U : ℕ → ℝ≥0∞} (hF0 : F₀ 0 = 1) (hF_top : ∀ j, F₀ j ≠ ⊤)
    (n : ℕ) (hU_top : ∀ j ≤ n, U j ≠ ⊤) :
    resTerm1 μ_Z δ α D R L_b F₀ U n < ⊤ := by
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  have ha : 0 ≤ a := (blockCostScale_pos hα1 D R).le
  have hone (p : MarkedBlockTree) : a * (1 + (p.1 [] : ℝ)) = blockCumCost a 1 p.1 := by
    simp [blockCumCost_def, ulamHarrisGenSize_zero, ulamHarrisGenSize_one]
  have hr1_top (r : ℕ) :
      ∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk < ⊤ := by
    have hb := (lintegral_cumCost_mul_psPowE_lt_top μ_Z δ hθ hint ha (by omega : 1 ≤ 3) hF0 0
      (fun j _ ↦ hF_top j) r).2
    simpa only [hone, ulamHarrisGenSize_one, psPowE_zero_eq_one hF0, mul_one] using hb
  have hr0_top : ∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) n ∂P_blk < ⊤ := by
    have hb := (lintegral_cumCost_mul_psPowE_lt_top μ_Z δ hθ hint ha (by omega : 1 ≤ 3) hF0 0
      (fun j _ ↦ hF_top j) n).1
    simpa only [hone, psPowE_zero_eq_one hF0, mul_one] using hb
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hr0_top, ENNReal.sum_lt_top.mpr
    fun r _ ↦ ENNReal.mul_lt_top (ENNReal.mul_lt_top (hr1_top r)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top) (hF_top _).lt_top⟩,
    ENNReal.sum_lt_top.mpr fun r _ ↦ ENNReal.mul_lt_top (ENNReal.mul_lt_top (hr1_top r)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top)
      (hU_top (n - r) (Nat.sub_le n r)).lt_top⟩

/-- Finiteness of `resTermGen` when `G₀` is everywhere finite and `V` is finite through degree
`n`. -/
lemma resTermGen_lt_top (μ_Z : Measure ℕ) (δ : unitInterval)
    {α : ℝ} (hα1 : α < 1) (D R k : ℕ) (hk : k ≤ 3) (E : Set MarkedBlockTree)
    {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * (ulamHarrisBallSize ω 3 : ℝ))) (gwTreeMeasure μ_Z))
    {G₀ V : ℕ → ℝ≥0∞} (hG0 : G₀ 0 = 1) (hV0 : V 0 = 0) (hG_top : ∀ j, G₀ j ≠ ⊤)
    (n : ℕ) (hV_top : ∀ j ≤ n, V j ≠ ⊤) :
    resTermGen μ_Z δ α D R k E G₀ V n < ⊤ := by
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  have ha : 0 ≤ a := (blockCostScale_pos hα1 D R).le
  have hGV_top : ∀ j ≤ n, (G₀ j + V j) ≠ ⊤ := fun j hj ↦ ENNReal.add_ne_top.mpr
    ⟨hG_top j, hV_top j hj⟩
  have ha_top (r : ℕ) (_ : r ∈ Finset.range (n + 1)) :
      ∫⁻ p, E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) r *
        psPowE G₀ (ulamHarrisGenSize q.1 k) (n - r)) p ∂P_blk < ⊤ :=
    (lintegral_mono fun p ↦ Set.indicator_le_self _ _ p).trans_lt
      (lintegral_cumCost_mul_psPowE_lt_top μ_Z δ hθ hint ha hk hG0 (n - r)
        (fun _ _ ↦ hG_top _) r).1
  have hb_top (r m : ℕ) (hm : m ≤ n) :
      ∫⁻ p, E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) r *
        ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          psMulE V (psPowE (fun j ↦ G₀ j + V j) (ulamHarrisGenSize q.1 k - 1)) m)) p
        ∂P_blk < ⊤ := by
    let M_V : ℝ≥0∞ := ∑ i ∈ Finset.range (m + 1), V i
    have hM_V : M_V ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i hi ↦
      hV_top i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hm)
    have hmul_le (p : MarkedBlockTree) :
        psMulE V (psPowE (fun j ↦ G₀ j + V j) (ulamHarrisGenSize p.1 k - 1)) m ≤
          M_V * ∑ j ∈ Finset.range (m + 1),
            psPowE (fun j' ↦ G₀ j' + V j') (ulamHarrisGenSize p.1 k - 1) j := by
      rw [psMulE_def]
      calc ∑ i ∈ Finset.range (m + 1),
          V i * psPowE (fun j ↦ G₀ j + V j) (ulamHarrisGenSize p.1 k - 1) (m - i)
        _ ≤ ∑ i ∈ Finset.range (m + 1),
            M_V * psPowE (fun j ↦ G₀ j + V j) (ulamHarrisGenSize p.1 k - 1) (m - i) :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul' (Finset.single_le_sum (fun _ _ ↦ zero_le) hi) le_rfl
        _ = M_V * ∑ i ∈ Finset.range (m + 1),
            psPowE (fun j ↦ G₀ j + V j) (ulamHarrisGenSize p.1 k - 1) (m - i) := by
          rw [← Finset.mul_sum]
        _ = M_V * ∑ j ∈ Finset.range (m + 1),
            psPowE (fun j' ↦ G₀ j' + V j') (ulamHarrisGenSize p.1 k - 1) j := by
          congr 1
          refine Finset.sum_bij (fun i _ ↦ m - i)
            (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
            (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
            (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
              by rw [Finset.mem_range] at hj; omega⟩)
            (fun _ _ ↦ rfl)
    have hrew : (fun p : MarkedBlockTree ↦ psExpE (blockCumCost a k p.1) r *
        ((ulamHarrisGenSize p.1 k : ℝ≥0∞) * (M_V * ∑ j ∈ Finset.range (m + 1),
          psPowE (fun j' ↦ G₀ j' + V j') (ulamHarrisGenSize p.1 k - 1) j))) =
        fun p ↦ M_V * ∑ j ∈ Finset.range (m + 1), psExpE (blockCumCost a k p.1) r *
          ((ulamHarrisGenSize p.1 k : ℝ≥0∞) *
            psPowE (fun j' ↦ G₀ j' + V j') (ulamHarrisGenSize p.1 k - 1) j) :=
      funext fun p ↦ by
        conv_lhs => simp only [Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_fin : ∫⁻ p, psExpE (blockCumCost a k p.1) r * ((ulamHarrisGenSize p.1 k : ℝ≥0∞) *
        (M_V * ∑ j ∈ Finset.range (m + 1),
          psPowE (fun j' ↦ G₀ j' + V j') (ulamHarrisGenSize p.1 k - 1) j)) ∂P_blk < ⊤ := by
      rw [hrew, lintegral_const_mul' _ _ hM_V, lintegral_finsetSum (Finset.range (m + 1))
        (f := fun j (p : MarkedBlockTree) ↦ psExpE (blockCumCost a k p.1) r *
          ((ulamHarrisGenSize p.1 k : ℝ≥0∞) *
            psPowE (fun j' ↦ G₀ j' + V j') (ulamHarrisGenSize p.1 k - 1) j))
        (fun j _ ↦ ((measurable_psExpE ((measurable_blockCumCost a k).comp measurable_fst) r).mul
          ((measurable_of_countable (fun d : ℕ ↦ (d : ℝ≥0∞) *
            psPowE (fun j' ↦ G₀ j' + V j') (d - 1) j)).comp
            ((measurable_ulamHarrisGenSize k).comp measurable_fst))))]
      refine ENNReal.mul_lt_top hM_V.lt_top (ENNReal.sum_lt_top.mpr fun j hj ↦ ?_)
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (lintegral_cumCost_mul_psPowE_lt_top μ_Z δ hθ hint ha hk
        (by simp [hG0, hV0]) j (fun i hi ↦ hGV_top i (hi.trans (hj_le.trans hm))) r).2
    refine (lintegral_mono fun p : MarkedBlockTree ↦ ?_).trans_lt hsum_fin
    refine (Set.indicator_le_self E _ p).trans ?_
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hmul_le p))
  have hc_top : ∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
      psMulE V (psTail1 (psPowE (fun j ↦ G₀ j + V j) (ulamHarrisGenSize q.1 k - 1))) n) p
      ∂P_blk < ⊤ := by
    have hle (p : MarkedBlockTree) : E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
        psMulE V (psTail1 (psPowE (fun j ↦ G₀ j + V j) (ulamHarrisGenSize q.1 k - 1))) n) p ≤
        E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) 0 *
          ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
            psMulE V (psPowE (fun j ↦ G₀ j + V j) (ulamHarrisGenSize q.1 k - 1)) n)) p :=
      Set.indicator_le_indicator <| by
        simp only [psExpE_def, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          ENNReal.ofReal_one, one_mul]
        exact mul_le_mul' le_rfl (psMulE_mono (fun _ ↦ le_rfl) (fun m ↦ psTail1_le _ m) n)
    exact (lintegral_mono hle).trans_lt (hb_top 0 n le_rfl)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr ha_top,
    ENNReal.sum_lt_top.mpr fun r _ ↦ hb_top r (n - r) (Nat.sub_le n r)⟩, hc_top⟩

/-- Expected size of generation `k` on the marked block tree equals `(offspringMean μ_Z) ^ k`. -/
lemma lintegral_genSize_eq (μ_Z : Measure ℕ) [HasFiniteOffspringMean μ_Z]
    (δ : unitInterval) (k : ℕ) :
    ∫⁻ p : MarkedBlockTree, (ulamHarrisGenSize p.1 k : ℝ≥0∞) ∂markedBlockTreeMeasure μ_Z δ =
      ENNReal.ofReal ((offspringMean μ_Z) ^ k) := by
  have := ‹HasFiniteOffspringMean μ_Z›.toIsProbabilityMeasure
  have hint : Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω k : ℝ)) (gwTreeMeasure μ_Z) :=
    (integrable_map_measure (f := fun ω ↦ ulamHarrisGenSize ω k) (g := fun n : ℕ ↦ (n : ℝ))
      (by fun_prop) (measurable_ulamHarrisGenSize k).aemeasurable).mp
      (by rw [gwTreeMeasure_map_ulamHarrisGenSize μ_Z k]
          exact (instHasFiniteOffspringMeanGwDescendantMeasure μ_Z k).integrable_natCast)
  rw [markedBlockTreeMeasure_def, lintegral_prod (fun p : MarkedBlockTree ↦
      (ulamHarrisGenSize p.1 k : ℝ≥0∞))
    (((measurable_of_countable _).comp (measurable_ulamHarrisGenSize k)).comp
      measurable_fst).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  simp_rw [← ENNReal.ofReal_natCast]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ Nat.cast_nonneg _),
    ← integral_map (measurable_ulamHarrisGenSize k).aemeasurable (by fun_prop),
    gwTreeMeasure_map_ulamHarrisGenSize μ_Z k, ← offspringMean_def,
    offspringMean_gwDescendantMeasure μ_Z k]

/-- Expected size of generation-3 frontier on `blockNearMarkEvent` equals matrix entry `(0, 1)`. -/
lemma lintegral_nearMark_genSize3_eq (μ_Z : Measure ℕ) [HasFiniteOffspringMean μ_Z]
    (δ : unitInterval) (α : ℝ) (L_b P : ℕ) (hint3 : Integrable (fun ω : List ℕ → ℕ ↦
      (ulamHarrisGenSize ω 3 : ℝ)) (gwTreeMeasure μ_Z)) :
    ∫⁻ p : MarkedBlockTree, blockNearMarkEvent.indicator
        (fun q ↦ (ulamHarrisGenSize q.1 3 : ℝ≥0∞)) p ∂markedBlockTreeMeasure μ_Z δ =
      ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 0 1) := by
  have := ‹HasFiniteOffspringMean μ_Z›.toIsProbabilityMeasure
  let P_blk := markedBlockTreeMeasure μ_Z δ
  have hint : Integrable (fun q : MarkedBlockTree ↦
      blockNearMarkEvent.indicator (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ)) q) P_blk :=
    (hint3.comp_fst (ν := Measure.infinitePi fun _ : List ℕ ↦
      bernoulliMeasure true false δ)).indicator measurableSet_blockNearMarkEvent
  rw [blockBoundMatrix_def]; dsimp only [Matrix.of_apply]
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun q ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) q)]
  refine lintegral_congr fun q ↦ ?_
  by_cases hq : q ∈ blockNearMarkEvent <;> simp [hq, ENNReal.ofReal_natCast]

private lemma blockMsgTerm1_le_resTerm1 (μ_Z : Measure ℕ) [HasFiniteOffspringMean μ_Z]
    (δ : unitInterval) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (D R L_b P : ℕ)
    {F₀ U : ℕ → ℝ≥0∞} (hF_high : ∀ j, P + 1 ≤ j → F₀ j = 0) {n : ℕ} (hn : P + 1 ≤ n) :
    let U_prev : ℕ → ℝ≥0∞ := fun k ↦ if k < n then U k else 0
    blockMsgTerm1 μ_Z δ α D R L_b (fun k ↦ F₀ k + U k) n ≤
      ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 0 0) * U n +
        resTerm1 μ_Z δ α D R L_b F₀ U_prev n := by
  intro U_prev
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  let β := blockDecay α L_b
  have hβ0 : 0 ≤ β := pow_nonneg hα0 L_b
  have hβ1 : β ≤ 1 := pow_le_one₀ hα0 hα1.le
  rw [blockMsgTerm1_def, resTerm1]
  have hsplit : ∑ r ∈ Finset.range n,
      (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk) *
        (ENNReal.ofReal β) ^ (n - r) * (F₀ (n - r) + U (n - r)) =
      (∫⁻ p, (p.1 [] : ℝ≥0∞) ∂P_blk) * (ENNReal.ofReal β) ^ n * U n +
      ∑ r ∈ Finset.Ico 1 n,
        (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk) *
          (ENNReal.ofReal β) ^ (n - r) * F₀ (n - r) +
      ∑ r ∈ Finset.Ico 1 n,
        (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk) *
          (ENNReal.ofReal β) ^ (n - r) * U_prev (n - r) := by
    have hrng : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
    have hps0 (x : ℝ) : psExpE x 0 = 1 := by simp [psExpE_def]
    simp_rw [mul_add (R := ℝ≥0∞), Finset.sum_add_distrib, hrng, Finset.sum_insert h0_not]
    simp only [Nat.sub_zero, hps0, one_mul, hF_high n hn, mul_zero, zero_add]
    have hcongr : ∑ r ∈ Finset.Ico 1 n,
        (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk) *
          (ENNReal.ofReal β) ^ (n - r) * U (n - r) =
      ∑ r ∈ Finset.Ico 1 n,
        (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk) *
          (ENNReal.ofReal β) ^ (n - r) * U_prev (n - r) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      simp [U_prev, show n - r < n by omega]
    rw [hcongr]; ring
  rw [hsplit]
  have hr0 : (∫⁻ p, (p.1 [] : ℝ≥0∞) ∂P_blk) * (ENNReal.ofReal β) ^ n * U n ≤
      ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 0 0) * U n := by
    refine mul_le_mul' ?_ le_rfl
    have hgen1 : ∫⁻ p : MarkedBlockTree, (p.1 [] : ℝ≥0∞) ∂P_blk =
        ENNReal.ofReal (offspringMean μ_Z) := by
      simpa only [ulamHarrisGenSize_one, pow_one] using lintegral_genSize_eq μ_Z δ 1
    rw [hgen1, blockBoundMatrix_def]; dsimp only [Matrix.of_apply]
    rw [mul_comm, ← ENNReal.ofReal_pow hβ0, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hβ0 hβ1 hn) (offspringMean_nonneg μ_Z))
  calc ∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) n ∂P_blk +
        ((∫⁻ p, (p.1 [] : ℝ≥0∞) ∂P_blk) * (ENNReal.ofReal β) ^ n * U n +
          ∑ r ∈ Finset.Ico 1 n, (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk) *
            (ENNReal.ofReal β) ^ (n - r) * F₀ (n - r) +
          ∑ r ∈ Finset.Ico 1 n, (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk) *
            (ENNReal.ofReal β) ^ (n - r) * U_prev (n - r))
      = (∫⁻ p, (p.1 [] : ℝ≥0∞) ∂P_blk) * (ENNReal.ofReal β) ^ n * U n +
          (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) n ∂P_blk +
          ∑ r ∈ Finset.Ico 1 n, (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk) *
            (ENNReal.ofReal β) ^ (n - r) * F₀ (n - r) +
          ∑ r ∈ Finset.Ico 1 n, (∫⁻ p, psExpE (a * (1 + (p.1 [] : ℝ))) r * (p.1 [] : ℝ≥0∞) ∂P_blk) *
            (ENNReal.ofReal β) ^ (n - r) * U_prev (n - r)) := by ring
    _ ≤ ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 0 0) * U n + _ := add_le_add hr0 le_rfl

private lemma blockMsgTermGen_le_resTermGen (μ_Z : Measure ℕ)
    (δ : unitInterval) (α : ℝ) (D R k : ℕ) (E : Set MarkedBlockTree) (hEm : MeasurableSet E)
    {G₀ V : ℕ → ℝ≥0∞} (hG0 : G₀ 0 = 1) {P n : ℕ} (hV_low : ∀ m ≤ P, V m = 0) :
    let V_prev : ℕ → ℝ≥0∞ := fun m ↦ if m < n then V m else 0
    blockMsgTermGen μ_Z δ α D R k E (fun m ↦ G₀ m + V m) n ≤
      (∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞)) p
        ∂markedBlockTreeMeasure μ_Z δ) * V n +
        resTermGen μ_Z δ α D R k E G₀ V_prev n := by
  intro V_prev
  let P_blk := markedBlockTreeMeasure μ_Z δ
  let a := blockCostScale α D R
  have hS : ∀ r ∈ Finset.range (n + 1),
      ∫⁻ p, E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) r *
        psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k) (n - r)) p ∂P_blk ≤
      ∫⁻ p, E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) r *
        psPowE G₀ (ulamHarrisGenSize q.1 k) (n - r)) p ∂P_blk +
      ∫⁻ p, E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) r *
        ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1)) (n - r))) p
        ∂P_blk := by
    intro r _
    refine (lintegral_mono fun p ↦ ?_).trans_eq (lintegral_add_left ?_ _)
    · by_cases hp : p ∈ E
      · simp only [hp, Set.indicator_of_mem, ← mul_add]
        exact mul_le_mul' le_rfl (psPowE_add_le G₀ V (ulamHarrisGenSize p.1 k) (n - r))
      · simp [hp]
    · exact ((measurable_psExpE ((measurable_blockCumCost a k).comp measurable_fst) r).mul
        ((measurable_of_countable (fun d : ℕ ↦ psPowE G₀ d (n - r))).comp
          ((measurable_ulamHarrisGenSize k).comp measurable_fst))).indicator hEm
  rw [blockMsgTermGen_def]
  refine (Finset.sum_le_sum hS).trans ?_
  rw [Finset.sum_add_distrib]
  have hrng : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 (n + 1) := by simp
  conv_lhs =>
    arg 2
    rw [hrng, Finset.sum_insert h0_not]
    simp only [Nat.sub_zero]
  have hcongr : ∑ r ∈ Finset.Ico 1 (n + 1), ∫⁻ p, E.indicator (fun q ↦
      psExpE (blockCumCost a k q.1) r * ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
        psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1)) (n - r))) p ∂P_blk =
      ∑ r ∈ Finset.Ico 1 (n + 1), ∫⁻ p, E.indicator (fun q ↦
        psExpE (blockCumCost a k q.1) r * ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          psMulE V_prev (psPowE (fun m ↦ G₀ m + V_prev m) (ulamHarrisGenSize q.1 k - 1))
            (n - r))) p ∂P_blk := by
    refine Finset.sum_congr rfl fun r hr ↦ lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ E
    · simp only [hp, Set.indicator_of_mem]
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hr2 : r < n + 1 := (Finset.mem_Ico.mp hr).2
      have hlt : n - r < n := by omega
      have hmul_eq : psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize p.1 k - 1)) (n - r) =
          psMulE V_prev (psPowE (fun m ↦ G₀ m + V_prev m) (ulamHarrisGenSize p.1 k - 1))
            (n - r) := by
        rw [psMulE_def, psMulE_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hil : i < n := by rw [Finset.mem_range] at hi; omega
        have hsub : n - r - i ≤ n - r := Nat.sub_le _ _
        simp only [V_prev, hil, ↓reduceIte]
        congr 1; exact psPowE_congr_le (n - r - i) (ulamHarrisGenSize p.1 k - 1) fun m hm ↦ by
          simp [show m < n from lt_of_le_of_lt (hm.trans hsub) hlt]
      rw [hmul_eq]
    · simp [hp]
  have hr0_eq : ∫⁻ p, E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) 0 *
      ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
        psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1)) n)) p ∂P_blk =
      (∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞)) p ∂P_blk) * V n +
        ∫⁻ p, E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          psMulE V_prev (psTail1 (psPowE (fun m ↦ G₀ m + V_prev m)
            (ulamHarrisGenSize q.1 k - 1))) n) p ∂P_blk := by
    have hpt (p : MarkedBlockTree) : E.indicator (fun q ↦ psExpE (blockCumCost a k q.1) 0 *
        ((ulamHarrisGenSize q.1 k : ℝ≥0∞) *
          psMulE V (psPowE (fun m ↦ G₀ m + V m) (ulamHarrisGenSize q.1 k - 1)) n)) p =
        E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞)) p * V n +
          E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞) *
            psMulE V_prev (psTail1 (psPowE (fun m ↦ G₀ m + V_prev m)
              (ulamHarrisGenSize q.1 k - 1))) n) p := by
      by_cases hp : p ∈ E
      · simp only [hp, Set.indicator_of_mem, psExpE_def, pow_zero, Nat.factorial_zero, Nat.cast_one,
          div_one, ENNReal.ofReal_one, one_mul]
        rw [psPowE_add_step_eq hG0 hV_low (n := n) (ulamHarrisGenSize p.1 k), mul_add]
      · simp [hp]
    have hm_ind : Measurable (fun p : MarkedBlockTree ↦
        E.indicator (fun q ↦ (ulamHarrisGenSize q.1 k : ℝ≥0∞)) p) :=
      ((measurable_of_countable _).comp
        ((measurable_ulamHarrisGenSize k).comp measurable_fst)).indicator hEm
    simp_rw [hpt]
    rw [lintegral_add_left (hm_ind.mul_const _), lintegral_mul_const _ hm_ind]
  rw [hcongr, hr0_eq, resTermGen]
  exact le_of_eq (by ring)

/-- Recursively constructed majorant coefficient pair `(U_n, V_n)` solving the $2 \times 2$ block
matrix system `(I - B) (U_n, V_n) = (r₁, r₂)`. -/
noncomputable def uvSeq (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ)
    (D R L_b P : ℕ) (F₀ G₀ : ℕ → ℝ≥0∞) (n : ℕ) : ℝ × ℝ :=
  if hn : n ≤ P then (0, 0)
  else
    let B := blockBoundMatrix μ_Z δ α L_b P
    let B₀₀ := B 0 0; let b₃ := B 0 1; let B₁₀ := B 1 0
    let Δ := (1 - B₀₀) * (1 - b₃) - b₃ * B₁₀
    let prev : ℕ → ℝ × ℝ := fun k ↦ if k < n then uvSeq μ_Z δ α D R L_b P F₀ G₀ k else (0, 0)
    let U_prev : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (prev k).1
    let V_prev : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (prev k).2
    let r₁ : ℝ :=
      (resTerm1 μ_Z δ α D R L_b F₀ U_prev n +
        resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_prev n).toReal
    let r₂ : ℝ :=
      (resTermGen μ_Z δ α D R 2 Set.univ F₀ U_prev n +
        resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_prev n).toReal
    (((1 - b₃) * r₁ + b₃ * r₂) / Δ, (B₁₀ * r₁ + (1 - B₀₀) * r₂) / Δ)
termination_by n

/-- Base case `uvSeq ... n = (0, 0)` for `n ≤ P`. -/
lemma uvSeq_of_le (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ) (D R L_b P : ℕ)
    (F₀ G₀ : ℕ → ℝ≥0∞) {n : ℕ} (hn : n ≤ P) :
    uvSeq μ_Z δ α D R L_b P F₀ G₀ n = (0, 0) := by
  conv_lhs => rw [uvSeq]
  simp only [hn, ↓reduceDIte]

/-- Recursive formula for `uvSeq` at `P + 1 ≤ n`. -/
lemma uvSeq_of_gt (μ_Z : Measure ℕ) (δ : unitInterval) (α : ℝ) (D R L_b P : ℕ)
    (F₀ G₀ : ℕ → ℝ≥0∞) {n : ℕ} (hn : P + 1 ≤ n) :
    let B := blockBoundMatrix μ_Z δ α L_b P
    let B₀₀ := B 0 0; let b₃ := B 0 1; let B₁₀ := B 1 0
    let Δ := (1 - B₀₀) * (1 - b₃) - b₃ * B₁₀
    let prev : ℕ → ℝ × ℝ := fun k ↦ if k < n then uvSeq μ_Z δ α D R L_b P F₀ G₀ k else (0, 0)
    let U_prev : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (prev k).1
    let V_prev : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (prev k).2
    let r₁ : ℝ :=
      (resTerm1 μ_Z δ α D R L_b F₀ U_prev n +
        resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_prev n).toReal
    let r₂ : ℝ :=
      (resTermGen μ_Z δ α D R 2 Set.univ F₀ U_prev n +
        resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_prev n).toReal
    uvSeq μ_Z δ α D R L_b P F₀ G₀ n =
      (((1 - b₃) * r₁ + b₃ * r₂) / Δ, (B₁₀ * r₁ + (1 - B₀₀) * r₂) / Δ) := by
  have hnot : ¬ n ≤ P := by omega
  dsimp only
  conv_lhs => rw [uvSeq]
  simp only [hnot, ↓reduceDIte]

private lemma lintegral_rpow_inv_mono' {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ≥0∞} (hf : Measurable f) {q p : ℕ}
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    (∫⁻ a, f a ^ (q : ℝ) ∂ν) ^ (1 / (q : ℝ)) ≤ (∫⁻ a, f a ^ (p : ℝ) ∂ν) ^ (1 / (p : ℝ)) := by
  rcases eq_or_lt_of_le hqp with rfl | hlt; · exact le_rfl
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hr : (1 : ℝ) < (p : ℝ) / (q : ℝ) := (one_lt_div hq_pos).mpr (Nat.cast_lt.mpr hlt)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.conjExponent hr).symm
    (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun a ↦ f a ^ (q : ℝ))
    measurable_const.aemeasurable (hf.pow_const _).aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one,
    ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq_pos.ne'] at hholder
  exact (ENNReal.rpow_le_rpow hholder (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul]; congr 1; field_simp)

/-- Entrywise and weighted-row-sum bounds on `blockBoundMatrix` from `hmom1`–`hmom3`. -/
lemma blockBoundMatrix_entries_le (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (L_b : ℕ) {P : ℕ} (hP : 2 ≤ P)
    (hexpZ : ∃ t_Z > 0, Integrable (fun z : ℕ ↦ Real.exp (t_Z * (z : ℝ))) μ_Z)
    (hmom1 : blockDecay α L_b * (offspringMean μ_Z) ^ (1 / (P : ℝ)) ≤ 1 / 4)
    (hmom2 : ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
        1 / 4)
    (hmom3 : ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ)) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
        1 / 16) :
    let B := blockBoundMatrix μ_Z δ α L_b P
    let w₂ : ℝ := 1 + 4 * (offspringMean μ_Z) ^ 2
    0 ≤ B 0 0 ∧ B 0 0 ≤ 1 / 16 ∧ 0 ≤ B 0 1 ∧ B 0 1 ≤ 1 / 4 ∧ 0 ≤ B 1 0 ∧
      B 0 1 * B 1 0 ≤ 1 / 16 ∧
      41 / 64 ≤ (1 - B 0 0) * (1 - B 0 1) - B 0 1 * B 1 0 ∧
      B 0 0 * 1 + B 0 1 * w₂ ≤ 9 / 16 ∧
      B 1 0 * 1 + B 0 1 * w₂ ≤ (9 / 16) * w₂ := by
  obtain ⟨t_Z, ht_Z, hint_Z⟩ := hexpZ
  have := hasFiniteOffspringMean_of_integrable_exp μ_Z ht_Z hint_Z
  set m := offspringMean μ_Z; have hm0 : 0 ≤ m := offspringMean_nonneg μ_Z
  set β := blockDecay α L_b; have hβ0 : 0 ≤ β := pow_nonneg hα0.le L_b
  set B := blockBoundMatrix μ_Z δ α L_b P; set b₃ := B 0 1
  have hb₃0 : 0 ≤ b₃ := by
    dsimp only [b₃, B]; rw [blockBoundMatrix_def]; dsimp only [Matrix.of_apply]
    exact integral_nonneg fun q ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) q
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hB00_nn : 0 ≤ B 0 0 := by
    dsimp only [B]; rw [blockBoundMatrix_def]; dsimp only [Matrix.of_apply]; positivity
  have hB10_nn : 0 ≤ B 1 0 := by
    dsimp only [B]; rw [blockBoundMatrix_def]; dsimp only [Matrix.of_apply]; positivity
  have hB00 : B 0 0 ≤ 1 / 16 := by
    have hpow := Real.rpow_le_rpow (by positivity) hmom1 (Nat.cast_nonneg P)
    rw [Real.mul_rpow hβ0 (Real.rpow_nonneg hm0 _), ← Real.rpow_mul hm0,
      one_div_mul_cancel hP_pos.ne', Real.rpow_one, Real.rpow_natCast] at hpow
    have h14 : ((1 / 4 : ℝ) ^ (P : ℝ)) ≤ 1 / 16 := Real.rpow_natCast (1 / 4 : ℝ) P ▸
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hP).trans_eq (by norm_num)
    dsimp only [B]; rw [blockBoundMatrix_def]; dsimp only [Matrix.of_apply]
    exact (by rw [pow_succ']; ring : β ^ (P + 1) * m = β * (β ^ P * m)).trans_le
      ((mul_le_mul (pow_le_one₀ hα0.le hα1.le) (hpow.trans h14) (by positivity)
        zero_le_one).trans_eq (one_mul _))
  let P_blk := markedBlockTreeMeasure μ_Z δ
  have hb₃_lp : b₃ ≤
      (P_blk.real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) := by
    have hmN : Measurable (fun q : MarkedBlockTree ↦ (ulamHarrisGenSize q.1 3 : ℝ≥0∞)) :=
      (measurable_of_countable _).comp ((measurable_ulamHarrisGenSize 3).comp measurable_fst)
    have hm_ind : Measurable (fun q : MarkedBlockTree ↦
        blockNearMarkEvent.indicator (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ≥0∞)) q) :=
      hmN.indicator measurableSet_blockNearMarkEvent
    have h_eq : ENNReal.ofReal b₃ =
        ∫⁻ q, blockNearMarkEvent.indicator (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ≥0∞)) q ∂P_blk := by
      rw [← lintegral_nearMark_genSize3_eq μ_Z δ α L_b P
        (by simpa using integrable_genSize_pow μ_Z ht_Z hint_Z 3 1)]
    have h_lp := (lintegral_rpow_inv_mono' P_blk hm_ind le_rfl (by omega : 1 ≤ P))
    simp only [Nat.cast_one, div_one, ENNReal.rpow_one] at h_lp
    have h_ind_pow : (fun q : MarkedBlockTree ↦
        (blockNearMarkEvent.indicator (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ≥0∞)) q) ^ (P : ℝ)) =
        blockNearMarkEvent.indicator (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ≥0∞) ^ (P : ℝ)) := by
      ext q; by_cases hq : q ∈ blockNearMarkEvent <;> simp [hq, show P ≠ 0 by omega]
    have h_cs := ENNReal.lintegral_mul_le_Lp_mul_Lq P_blk Real.HolderConjugate.two_two
      (f := blockNearMarkEvent.indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (g := fun q : MarkedBlockTree ↦ (ulamHarrisGenSize q.1 3 : ℝ≥0∞) ^ (P : ℝ))
      (measurable_const.indicator measurableSet_blockNearMarkEvent).aemeasurable
      (hmN.pow_const _).aemeasurable
    have h_lhs : (∫⁻ q, (blockNearMarkEvent.indicator (fun _ ↦ (1 : ℝ≥0∞)) *
        fun q : MarkedBlockTree ↦ (ulamHarrisGenSize q.1 3 : ℝ≥0∞) ^ (P : ℝ)) q ∂P_blk) =
        ∫⁻ q, blockNearMarkEvent.indicator (fun r ↦ (ulamHarrisGenSize r.1 3 : ℝ≥0∞) ^ (P : ℝ))
          q ∂P_blk := lintegral_congr fun q ↦ by by_cases hq : q ∈ blockNearMarkEvent <;> simp [hq]
    have h_f2 : (∫⁻ q, (blockNearMarkEvent.indicator (fun _ ↦ (1 : ℝ≥0∞)) q) ^ (2 : ℝ) ∂P_blk) =
        P_blk blockNearMarkEvent := by
      rw [show (fun q ↦ (blockNearMarkEvent.indicator (fun _ ↦ (1 : ℝ≥0∞)) q) ^ (2 : ℝ)) =
          blockNearMarkEvent.indicator (fun _ ↦ (1 : ℝ≥0∞)) from
          funext fun q ↦ by by_cases hq : q ∈ blockNearMarkEvent <;> simp [hq],
        lintegral_indicator_const measurableSet_blockNearMarkEvent 1, one_mul]
    have h_g2 : (∫⁻ q, ((ulamHarrisGenSize q.1 3 : ℝ≥0∞) ^ (P : ℝ)) ^ (2 : ℝ) ∂P_blk) =
        ∫⁻ ω, ENNReal.ofReal ((ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P)) ∂gwTreeMeasure μ_Z := by
      dsimp only [P_blk]
      rw [show (fun q : MarkedBlockTree ↦ ((ulamHarrisGenSize q.1 3 : ℝ≥0∞) ^ (P : ℝ)) ^ (2 : ℝ)) =
          fun q ↦ ENNReal.ofReal ((ulamHarrisGenSize q.1 3 : ℝ) ^ (2 * P)) from funext fun q ↦ by
            rw [← ENNReal.rpow_mul, show (P : ℝ) * 2 = ((2 * P : ℕ) : ℝ) by push_cast; ring,
              ENNReal.rpow_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast],
        markedBlockTreeMeasure_def, lintegral_prod _ (by fun_prop)]
      simp only [lintegral_const, measure_univ, mul_one]
    rw [h_lhs, h_f2, h_g2] at h_cs
    have h_tot : ENNReal.ofReal b₃ ≤ ENNReal.ofReal
        ((P_blk.real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
        (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ)))) := by
      rw [h_eq]; refine h_lp.trans ?_; rw [h_ind_pow]
      refine (ENNReal.rpow_le_rpow h_cs (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / (2 : ℝ)) * (1 / (P : ℝ)) = 1 / (2 * (P : ℝ)) by ring,
        ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
        ofReal_integral_eq_lintegral_ofReal (integrable_genSize_pow μ_Z ht_Z hint_Z 3 (2 * P))
          (.of_forall fun _ ↦ by positivity)]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_tot
  have hm2_le : m ^ 2 ≤
      (∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ)) := by
    have hm2_eq : ENNReal.ofReal (m ^ 2) =
        ∫⁻ ω, (ulamHarrisGenSize ω 2 : ℝ≥0∞) ∂gwTreeMeasure μ_Z := by
      have hm := lintegral_genSize_eq μ_Z δ 2
      rw [markedBlockTreeMeasure_def, lintegral_prod
        (fun p : MarkedBlockTree ↦ (ulamHarrisGenSize p.1 2 : ℝ≥0∞))
        (((measurable_of_countable _).comp
          (measurable_ulamHarrisGenSize 2)).comp measurable_fst).aemeasurable] at hm
      simpa only [lintegral_const, measure_univ, mul_one] using hm.symm
    have h_lp := lintegral_rpow_inv_mono' (gwTreeMeasure μ_Z)
      (f := fun ω ↦ (ulamHarrisGenSize ω 2 : ℝ≥0∞))
      ((measurable_of_countable _).comp (measurable_ulamHarrisGenSize 2)) le_rfl (by omega : 1 ≤ P)
    simp only [Nat.cast_one, div_one, ENNReal.rpow_one] at h_lp
    have h_tot : ENNReal.ofReal (m ^ 2) ≤ ENNReal.ofReal
        ((∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ))) := by
      rw [hm2_eq]; refine h_lp.trans_eq ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
        ofReal_integral_eq_lintegral_ofReal (integrable_genSize_pow μ_Z ht_Z hint_Z 2 P)
          (.of_forall fun _ ↦ by positivity)]
      congr 2; ext ω; rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_tot
  have hb₃_le : b₃ ≤ 1 / 4 := hb₃_lp.trans hmom2
  have hb₃B10 : b₃ * B 1 0 ≤ 1 / 16 := by
    dsimp only [B]; rw [blockBoundMatrix_def]; dsimp only [Matrix.of_apply]
    exact (mul_le_mul hb₃_lp hm2_le (sq_nonneg m) (by positivity)).trans
      ((le_of_eq (by ring)).trans hmom3)
  have hw₂_nn : 0 ≤ 1 + 4 * m ^ 2 := by positivity
  have hB10_eq : B 1 0 = m ^ 2 := by dsimp only [B]; rw [blockBoundMatrix_def]; rfl
  refine ⟨hB00_nn, hB00, hb₃0, hb₃_le, hB10_nn, hb₃B10, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hB00_nn hb₃0]
  · nlinarith [hB10_eq]
  · nlinarith [hB10_eq]

/-- Nonnegativity and exact $2 \times 2$ block-linear identities satisfied by `uvSeq`. -/
lemma uvSeq_props (μ_Z : Measure ℕ)
    (δ : unitInterval) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (D R L_b P : ℕ)
    {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * (ulamHarrisBallSize ω 3 : ℝ))) (gwTreeMeasure μ_Z))
    {F₀ G₀ : ℕ → ℝ≥0∞} (hF0 : F₀ 0 = 1) (hG0 : G₀ 0 = 1)
    (hF_top : ∀ j, F₀ j ≠ ⊤) (hG_top : ∀ j, G₀ j ≠ ⊤)
    (hB : let B := blockBoundMatrix μ_Z δ α L_b P
      0 ≤ B 0 0 ∧ B 0 0 ≤ 1 / 16 ∧ 0 ≤ B 0 1 ∧ B 0 1 ≤ 1 / 4 ∧ 0 ≤ B 1 0 ∧
      B 0 1 * B 1 0 ≤ 1 / 16 ∧ 41 / 64 ≤ (1 - B 0 0) * (1 - B 0 1) - B 0 1 * B 1 0) :
    ∀ n : ℕ, 0 ≤ (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).1 ∧
      0 ≤ (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).2 ∧
      (P + 1 ≤ n →
        let B := blockBoundMatrix μ_Z δ α L_b P
        let U : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).1
        let V : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).2
        let U_prev : ℕ → ℝ≥0∞ := fun k ↦ if k < n then U k else 0
        let V_prev : ℕ → ℝ≥0∞ := fun k ↦ if k < n then V k else 0
        U n = ENNReal.ofReal (B 0 0) * U n + ENNReal.ofReal (B 0 1) * V n +
          (resTerm1 μ_Z δ α D R L_b F₀ U_prev n +
            resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_prev n) ∧
        V n = ENNReal.ofReal (B 1 0) * U n + ENNReal.ofReal (B 0 1) * V n +
          (resTermGen μ_Z δ α D R 2 Set.univ F₀ U_prev n +
            resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_prev n)) := by
  intro n
  rcases hB with ⟨hB00_0, hB00_1, hb₃_0, hb₃_1, hB10_0, _, hΔ_lb⟩
  set B := blockBoundMatrix μ_Z δ α L_b P
  set B₀₀ := B 0 0; set b₃ := B 0 1; set B₁₀ := B 1 0
  set Δ := (1 - B₀₀) * (1 - b₃) - b₃ * B₁₀
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by norm_num) hΔ_lb
  by_cases hn : n ≤ P
  · simp [uvSeq_of_le μ_Z δ α D R L_b P F₀ G₀ hn, show ¬ P + 1 ≤ n by omega]
  · have hn' : P + 1 ≤ n := by omega
    have hgt := uvSeq_of_gt μ_Z δ α D R L_b P F₀ G₀ hn'
    dsimp only at hgt
    let prev : ℕ → ℝ × ℝ := fun k ↦ if k < n then uvSeq μ_Z δ α D R L_b P F₀ G₀ k else (0, 0)
    let U_prev : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (prev k).1
    let V_prev : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (prev k).2
    have hU0 : U_prev 0 = 0 := by
      simp [U_prev, prev, show 0 < n by omega, uvSeq_of_le μ_Z δ α D R L_b P F₀ G₀ (Nat.zero_le P)]
    have hV0 : V_prev 0 = 0 := by
      simp [V_prev, prev, show 0 < n by omega, uvSeq_of_le μ_Z δ α D R L_b P F₀ G₀ (Nat.zero_le P)]
    have hU_top : ∀ j ≤ n, U_prev j ≠ ⊤ := fun _ _ ↦ ENNReal.ofReal_ne_top
    have hV_top : ∀ j ≤ n, V_prev j ≠ ⊤ := fun _ _ ↦ ENNReal.ofReal_ne_top
    have hrt1 : resTerm1 μ_Z δ α D R L_b F₀ U_prev n < ⊤ :=
      resTerm1_lt_top μ_Z δ hα1 D R L_b hθ hint hF0 hF_top n hU_top
    have hrt2 : resTermGen μ_Z δ α D R 2 Set.univ F₀ U_prev n < ⊤ :=
      resTermGen_lt_top μ_Z δ hα1 D R 2 (by omega) Set.univ hθ hint hF0 hU0 hF_top n hU_top
    have hrt3 : resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_prev n < ⊤ :=
      resTermGen_lt_top μ_Z δ hα1 D R 3 le_rfl blockNearMarkEvent hθ hint hG0 hV0 hG_top n
        hV_top
    let r₁ : ℝ :=
      (resTerm1 μ_Z δ α D R L_b F₀ U_prev n +
        resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_prev n).toReal
    let r₂ : ℝ :=
      (resTermGen μ_Z δ α D R 2 Set.univ F₀ U_prev n +
        resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_prev n).toReal
    have hr₁_0 : 0 ≤ r₁ := ENNReal.toReal_nonneg
    have hr₂_0 : 0 ≤ r₂ := ENNReal.toReal_nonneg
    have hu_0 : 0 ≤ ((1 - b₃) * r₁ + b₃ * r₂) / Δ :=
      div_nonneg (add_nonneg (mul_nonneg (by linarith) hr₁_0) (mul_nonneg hb₃_0 hr₂_0)) hΔ_pos.le
    have hv_0 : 0 ≤ (B₁₀ * r₁ + (1 - B₀₀) * r₂) / Δ :=
      div_nonneg (add_nonneg (mul_nonneg hB10_0 hr₁_0) (mul_nonneg (by linarith) hr₂_0)) hΔ_pos.le
    have hgt1 : (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).1 = ((1 - b₃) * r₁ + b₃ * r₂) / Δ :=
      congrArg Prod.fst hgt
    have hgt2 : (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).2 = (B₁₀ * r₁ + (1 - B₀₀) * r₂) / Δ :=
      congrArg Prod.snd hgt
    refine ⟨hgt1 ▸ hu_0, hgt2 ▸ hv_0, fun _ ↦ ?_⟩
    dsimp only
    have hU_prev_eq : (fun k ↦ if k < n then ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).1
        else 0) = U_prev := funext fun k ↦ by
      dsimp only [U_prev, prev]; split_ifs <;> simp
    have hV_prev_eq : (fun k ↦ if k < n then ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).2
        else 0) = V_prev := funext fun k ↦ by
      dsimp only [V_prev, prev]; split_ifs <;> simp
    have hr₁_of : ENNReal.ofReal r₁ =
        resTerm1 μ_Z δ α D R L_b F₀ U_prev n +
          resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_prev n :=
      ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hrt1.ne, hrt3.ne⟩)
    have hr₂_of : ENNReal.ofReal r₂ =
        resTermGen μ_Z δ α D R 2 Set.univ F₀ U_prev n +
          resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀ V_prev n :=
      ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hrt2.ne, hrt3.ne⟩)
    have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
    have hreal1 : ((1 - b₃) * r₁ + b₃ * r₂) / Δ =
        B₀₀ * (((1 - b₃) * r₁ + b₃ * r₂) / Δ) + b₃ * ((B₁₀ * r₁ + (1 - B₀₀) * r₂) / Δ) + r₁ := by
      field_simp [hΔ_ne]; dsimp only [Δ]; ring
    have hreal2 : (B₁₀ * r₁ + (1 - B₀₀) * r₂) / Δ =
        B₁₀ * (((1 - b₃) * r₁ + b₃ * r₂) / Δ) + b₃ * ((B₁₀ * r₁ + (1 - B₀₀) * r₂) / Δ) + r₂ := by
      field_simp [hΔ_ne]; dsimp only [Δ]; ring
    rw [hU_prev_eq, hV_prev_eq]
    constructor
    · rw [← hr₁_of, hgt1, hgt2, ← ENNReal.ofReal_mul hB00_0, ← ENNReal.ofReal_mul hb₃_0,
        ← ENNReal.ofReal_add (mul_nonneg hB00_0 hu_0) (mul_nonneg hb₃_0 hv_0),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hB00_0 hu_0) (mul_nonneg hb₃_0 hv_0)) hr₁_0]
      exact congrArg ENNReal.ofReal hreal1
    · rw [← hr₂_of, hgt1, hgt2, ← ENNReal.ofReal_mul hB10_0, ← ENNReal.ofReal_mul hb₃_0,
        ← ENNReal.ofReal_add (mul_nonneg hB10_0 hu_0) (mul_nonneg hb₃_0 hv_0),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hB10_0 hu_0) (mul_nonneg hb₃_0 hv_0)) hr₂_0]
      exact congrArg ENNReal.ofReal hreal2

private lemma lintegral_psExpE_cut_le_poly (P_blk : Measure MarkedBlockTree)
    [IsProbabilityMeasure P_blk] {P : ℕ} {f : MarkedBlockTree → ℝ} (hfm : Measurable f)
    (hf0 : ∀ p, 0 ≤ f p) {ub : ℝ} (hub : 0 ≤ ub)
    (hlp : (∫⁻ p, ENNReal.ofReal ((f p) ^ P) ∂P_blk) ^ (1 / (P : ℝ)) ≤ ENNReal.ofReal ub)
    {j : ℕ} (hj : j ≤ P) :
    ∫⁻ p, psExpE (f p) j ∂P_blk ≤ ENNReal.ofReal (ub ^ j / (j ! : ℝ)) := by
  cases j with
  | zero => simp [psExpE_def]
  | succ j =>
    have hpow : (∫⁻ p, ENNReal.ofReal ((f p) ^ (j + 1)) ∂P_blk) ^ (1 / ((j + 1 : ℕ) : ℝ)) ≤
        ENNReal.ofReal ub := by
      have hr := lintegral_rpow_inv_mono' P_blk (ENNReal.measurable_ofReal.comp hfm)
        (Nat.succ_pos j) hj
      simp only [Function.comp_def, Nat.succ_eq_add_one] at hr
      have hl : (fun p ↦ (ENNReal.ofReal (f p)) ^ ((j + 1 : ℕ) : ℝ)) =
          fun p ↦ ENNReal.ofReal ((f p) ^ (j + 1)) := funext fun p ↦ by
        rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (hf0 p)]
      have hr' : (fun p ↦ (ENNReal.ofReal (f p)) ^ (P : ℝ)) =
          fun p ↦ ENNReal.ofReal ((f p) ^ P) := funext fun p ↦ by
        rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (hf0 p)]
      rw [hl, hr'] at hr
      exact hr.trans hlp
    have hmom : ∫⁻ p, ENNReal.ofReal ((f p) ^ (j + 1)) ∂P_blk ≤ ENNReal.ofReal (ub ^ (j + 1)) := by
      have hp := ENNReal.rpow_le_rpow hpow (Nat.cast_nonneg (j + 1))
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)),
        ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hub (Nat.cast_nonneg _),
        Real.rpow_natCast] at hp
    have hrew : (fun p ↦ psExpE (f p) (j + 1)) =
        fun p ↦ ENNReal.ofReal ((((j + 1 : ℕ)! : ℝ))⁻¹) * ENNReal.ofReal ((f p) ^ (j + 1)) := by
      ext p; simp only [psExpE_def, div_eq_inv_mul, ENNReal.ofReal_mul (pow_nonneg (hf0 p) _),
        mul_comm]
    rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl hmom).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]

/-- Coefficient-wise exponential-series majorant bound for truncated block-tree messages `X_h` and
`Y_h`. -/
lemma lintegral_psExpE_cut_le_majorant (μ_Z : Measure ℕ) [IsProbabilityMeasure μ_Z]
    (δ : unitInterval) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (D R L_b P : ℕ) (hP : 2 ≤ P)
    (hexpZ : ∃ t_Z > 0, Integrable (fun z : ℕ ↦ Real.exp (t_Z * (z : ℝ))) μ_Z)
    (hmom1 : blockDecay α L_b * (offspringMean μ_Z) ^ (1 / (P : ℝ)) ≤ 1 / 4)
    (hmom2 : ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
        1 / 4)
    (hmom3 : ((markedBlockTreeMeasure μ_Z δ).real blockNearMarkEvent) ^ (1 / (2 * (P : ℝ))) *
      (∫ ω, (ulamHarrisGenSize ω 2 : ℝ) ^ P ∂gwTreeMeasure μ_Z) ^ (1 / (P : ℝ)) *
      (∫ ω, (ulamHarrisGenSize ω 3 : ℝ) ^ (2 * P) ∂gwTreeMeasure μ_Z) ^ (1 / (2 * (P : ℝ))) ≤
        1 / 16)
    {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * (ulamHarrisBallSize ω 3 : ℝ))) (gwTreeMeasure μ_Z))
    {H_ub K_ub : ℝ} (hH0 : 0 ≤ H_ub) (hK0 : 0 ≤ K_ub)
    (hlp : ∀ h : ℕ,
      (∫⁻ p : MarkedBlockTree, ENNReal.ofReal ((blockTreeMsgCutX α D R L_b h p.1 p.2) ^ P)
        ∂markedBlockTreeMeasure μ_Z δ) ^ (1 / (P : ℝ)) ≤ ENNReal.ofReal H_ub ∧
      (∫⁻ p : MarkedBlockTree, ENNReal.ofReal ((blockTreeMsgCutY α D R L_b h p.1 p.2) ^ P)
        ∂markedBlockTreeMeasure μ_Z δ) ^ (1 / (P : ℝ)) ≤ ENNReal.ofReal K_ub) :
    let F₀ : ℕ → ℝ≥0∞ := fun j ↦ if j ≤ P then ENNReal.ofReal (H_ub ^ j / (j ! : ℝ)) else 0
    let G₀ : ℕ → ℝ≥0∞ := fun j ↦ if j ≤ P then ENNReal.ofReal (K_ub ^ j / (j ! : ℝ)) else 0
    let U : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).1
    let V : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).2
    ∀ h n : ℕ,
      ∫⁻ p, psExpE (blockTreeMsgCutX α D R L_b h p.1 p.2) n ∂markedBlockTreeMeasure μ_Z δ ≤
        F₀ n + U n ∧
      ∫⁻ p, psExpE (blockTreeMsgCutY α D R L_b h p.1 p.2) n ∂markedBlockTreeMeasure μ_Z δ ≤
        G₀ n + V n := by
  intro F₀ G₀ U V
  obtain ⟨t_Z, ht_Z, hint_Z⟩ := hexpZ
  have := hasFiniteOffspringMean_of_integrable_exp μ_Z ht_Z hint_Z
  let P_blk := markedBlockTreeMeasure μ_Z δ
  have hint3 : Integrable (fun ω : List ℕ → ℕ ↦ (ulamHarrisGenSize ω 3 : ℝ)) (gwTreeMeasure μ_Z) :=
    by simpa using integrable_genSize_pow μ_Z ht_Z hint_Z 3 1
  have hB := blockBoundMatrix_entries_le μ_Z δ hα0 hα1 L_b hP ⟨t_Z, ht_Z, hint_Z⟩
    hmom1 hmom2 hmom3
  have huv := uvSeq_props μ_Z δ hα0 hα1 D R L_b P hθ hint (F₀ := F₀) (G₀ := G₀)
    (by simp [F₀]) (by simp [G₀])
    (fun j ↦ by dsimp only [F₀]; split_ifs <;> simp)
    (fun j ↦ by dsimp only [G₀]; split_ifs <;> simp)
    ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1⟩
  have hF_high : ∀ j, P + 1 ≤ j → F₀ j = 0 := fun j hj ↦ by simp [F₀, show ¬ j ≤ P by omega]
  have hU_low : ∀ k ≤ P, U k = 0 := fun k hk ↦ by simp [U, uvSeq_of_le μ_Z δ α D R L_b P F₀ G₀ hk]
  have hV_low : ∀ k ≤ P, V k = 0 := fun k hk ↦ by simp [V, uvSeq_of_le μ_Z δ α D R L_b P F₀ G₀ hk]
  have hB10_eq :
      (∫⁻ p, Set.univ.indicator (fun q ↦ (ulamHarrisGenSize q.1 2 : ℝ≥0∞)) p ∂P_blk) =
        ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 1 0) := by
    rw [blockBoundMatrix_def]; dsimp only [Matrix.of_apply]
    simpa only [Set.indicator_univ] using lintegral_genSize_eq μ_Z δ 2
  have hB01_eq :
      (∫⁻ p, blockNearMarkEvent.indicator (fun q ↦ (ulamHarrisGenSize q.1 3 : ℝ≥0∞)) p ∂P_blk) =
        ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 0 1) :=
    lintegral_nearMark_genSize3_eq μ_Z δ α L_b P hint3
  intro h; induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro n
    cases h with
    | zero =>
      cases n with
      | zero => simp [blockTreeMsgCutX_def, blockTreeMsgCutY_def, psExpE_def, F₀, G₀]
      | succ n => simp [blockTreeMsgCutX_def, blockTreeMsgCutY_def, psExpE_def]
    | succ h =>
      by_cases hn : n ≤ P
      · refine ⟨?_, ?_⟩
        · refine (lintegral_psExpE_cut_le_poly P_blk (measurable_blockTreeMsgCutX α D R L_b (h + 1))
            (fun _ ↦ blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _) hH0 (hlp (h + 1)).1
            hn).trans ?_
          simp [F₀, hn]
        · refine (lintegral_psExpE_cut_le_poly P_blk (measurable_blockTreeMsgCutY α D R L_b (h + 1))
            (fun _ ↦ blockTreeMsgCut_nonneg hα0.le hα1 D R L_b _ _ _ _ _) hK0 (hlp (h + 1)).2
            hn).trans ?_
          simp [G₀, hn]
      · have hn' : P + 1 ≤ n := by omega
        obtain ⟨_, _, huv_eq⟩ := huv n
        obtain ⟨hux, huy⟩ := huv_eq hn'
        dsimp only at hux huy
        have hmX : Measurable (fun q : MarkedBlockTree ↦
            psExpE (blockTreeMsgCutX α D R L_b (h + 1) q.1 q.2) n) :=
          measurable_psExpE (measurable_blockTreeMsgCutX α D R L_b (h + 1)) n
        have hmY : Measurable (fun q : MarkedBlockTree ↦
            psExpE (blockTreeMsgCutY α D R L_b (h + 1) q.1 q.2) n) :=
          measurable_psExpE (measurable_blockTreeMsgCutY α D R L_b (h + 1)) n
        have hsplit (f : MarkedBlockTree → ℝ≥0∞) (hf : Measurable f) :
            ∫⁻ p, f p ∂P_blk =
              ∫⁻ p, (blockNearMarkEventᶜ).indicator f p ∂P_blk +
                ∫⁻ p, blockNearMarkEvent.indicator f p ∂P_blk := by
          rw [← lintegral_add_left (hf.indicator measurableSet_blockNearMarkEvent.compl)]
          exact lintegral_congr fun p ↦ by by_cases hp : p ∈ blockNearMarkEvent <;> simp [hp]
        have hX_ih := fun m ↦ (ih h (Nat.lt_succ_self h) m).1
        have hX2_ih := fun m ↦ (ih (h + 1 - 2) (by omega) m).1
        have hY3_ih := fun m ↦ (ih (h + 1 - 3) (by omega) m).2
        have hmark := lintegral_psExpE_XY_mark_le μ_Z δ hα0.le hα1 D R L_b h hY3_ih n
        have hX_c := lintegral_psExpE_X_compl_le μ_Z δ hα0.le hα1 D R L_b h hX_ih n
        have hY_c := lintegral_psExpE_Y_compl_le μ_Z δ hα0.le hα1 D R L_b h hX2_ih n
        have hT1 := blockMsgTerm1_le_resTerm1 μ_Z δ hα0.le hα1 D R L_b P hF_high hn' (U := U)
        have hT2 := blockMsgTermGen_le_resTermGen μ_Z δ α D R 2 Set.univ MeasurableSet.univ
          (G₀ := F₀) (V := U) (by simp [F₀]) hU_low (n := n)
        have hT3 := blockMsgTermGen_le_resTermGen μ_Z δ α D R 3 blockNearMarkEvent
          measurableSet_blockNearMarkEvent (G₀ := G₀) (V := V) (by simp [G₀]) hV_low (n := n)
        rw [hB10_eq] at hT2; rw [hB01_eq] at hT3
        refine ⟨?_, ?_⟩
        · rw [hsplit _ hmX]
          refine (add_le_add hX_c hmark.1).trans ((add_le_add hT1 hT3).trans ?_)
          have hsum : (ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 0 0) * U n +
              resTerm1 μ_Z δ α D R L_b F₀ (fun k ↦ if k < n then U k else 0) n) +
              (ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 0 1) * V n +
              resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀
                (fun m ↦ if m < n then V m else 0) n) = U n := by
            dsimp only [U, V]
            calc _ = ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 0 0) *
                    ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).1 +
                  ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 0 1) *
                    ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).2 +
                  (resTerm1 μ_Z δ α D R L_b F₀
                      (fun k ↦ if k < n then
                        ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).1 else 0) n +
                    resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀
                      (fun k ↦ if k < n then
                        ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).2 else 0) n) := by ring
              _ = ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).1 := hux.symm
          exact hsum.le.trans le_add_self
        · rw [hsplit _ hmY]
          refine (add_le_add hY_c hmark.2).trans ((add_le_add hT2 hT3).trans ?_)
          have hsum : (ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 1 0) * U n +
              resTermGen μ_Z δ α D R 2 Set.univ F₀
                (fun m ↦ if m < n then U m else 0) n) +
              (ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 0 1) * V n +
              resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀
                (fun m ↦ if m < n then V m else 0) n) = V n := by
            dsimp only [U, V]
            calc _ = ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 1 0) *
                    ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).1 +
                  ENNReal.ofReal (blockBoundMatrix μ_Z δ α L_b P 0 1) *
                    ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).2 +
                  (resTermGen μ_Z δ α D R 2 Set.univ F₀
                      (fun k ↦ if k < n then
                        ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).1 else 0) n +
                    resTermGen μ_Z δ α D R 3 blockNearMarkEvent G₀
                      (fun k ↦ if k < n then
                        ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ k).2 else 0) n) := by ring
              _ = ENNReal.ofReal (uvSeq μ_Z δ α D R L_b P F₀ G₀ n).2 := huy.symm
          exact hsum.le.trans le_add_self


end BlockMajorant

end Papers.arxiv_2610_25391
