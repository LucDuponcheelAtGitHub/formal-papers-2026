module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, S. Lu, X. Dong, "A sharp upper bound
   on the number of spanning forests of regular graphs", arXiv:2610.05722v1,
   https://arxiv.org/abs/2610.05722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05722.LargeGirthRatio
public import Papers.arxiv_2610_05722.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Large-Girth Asymptotics and Optimality of the Bencs–Csikvári Constant

Formalization of the large-girth limit and supremum optimality of the exponential constant in
Tingzeng Wu, Shuxin Lu, and Xiangshuai Dong, *A sharp upper bound on the number of spanning forests
of regular graphs* (`arXiv:2610.05722`), Section 1 (`\label{rem:sharpness}`):
- Isomorphism invariance of `SpanningForest` and `spanningForestCount`.
- Large-girth asymptotic formula: for every $r \ge 3$ and any sequence $(G_k)_{k \ge 0}$ of
  nonempty finite $r$-regular simple graphs whose girth tends to infinity,
  $$\lim_{k \to \infty} F(G_k)^{1 / |V(G_k)|} = \frac{(r - 1)^{r - 1}}{(r^2 - 2r - 1)^{r/2 - 1}},$$
  proved under standard Lean axioms by combining the matching-excess lower bound at
  $x = r + 1 + \varepsilon$ ($\varepsilon \downarrow 0$) with `large_girth_vertex_ratio_ge` from
  `Papers.«arxiv-2610.05722».LargeGirthRatio`.
- Supremum optimality over the family $\mathcal{G}_r$ of all nonempty finite $r$-regular simple
  graphs (in any universe `u`), together with non-attainment on every finite graph in
  $\mathcal{G}_r$:
  $$\sup_{G \in \mathcal{G}_r} F(G)^{1 / |V(G)|}
    = \frac{(r - 1)^{r - 1}}{(r^2 - 2r - 1)^{r/2 - 1}}.$$

## Main declarations

- **Isomorphism invariance**:
  `Papers.«arxiv-2610.05722».SpanningForest.mapIso`,
  `Papers.«arxiv-2610.05722».spanningForestCount_eq_of_iso`.
- **Large-girth limit and supremum optimality**:
  `Papers.«arxiv-2610.05722».tendsto_spanningForestCount_rpow_of_girth_tendsto_atTop`,
  `Papers.«arxiv-2610.05722».regularSpanningForestGrowthSet`,
  `Papers.«arxiv-2610.05722».regularSpanningForestGrowthSet_def`,
  `Papers.«arxiv-2610.05722».regularSpanningForestGrowthSet_nonempty`,
  `Papers.«arxiv-2610.05722».bencsCsikvariConst_notMem_regularSpanningForestGrowthSet`,
  `Papers.«arxiv-2610.05722».isLUB_regularSpanningForestGrowthSet`,
  `Papers.«arxiv-2610.05722».sSup_regularSpanningForestGrowthSet`.
- **Concrete witnesses**:
  `Papers.«arxiv-2610.05722».witness_girthOptimality_three`,
  `Papers.«arxiv-2610.05722».witness_girthOptimality_four`.

## Source correspondence

`arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`,
`arXiv:2610.05722`):
- lines 156–164 (`\label{rem:sharpness}`, large-girth limit of $F(G_k)^{1/|V(G_k)|}$):
  `Papers.«arxiv-2610.05722».tendsto_spanningForestCount_rpow_of_girth_tendsto_atTop`;
- lines 165–172 (`\label{rem:sharpness}`, supremum over $\mathcal{G}_r$ and non-attainment):
  `Papers.«arxiv-2610.05722».isLUB_regularSpanningForestGrowthSet`,
  `Papers.«arxiv-2610.05722».sSup_regularSpanningForestGrowthSet`,
  `Papers.«arxiv-2610.05722».bencsCsikvariConst_notMem_regularSpanningForestGrowthSet`.

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped Finset

/-! ### 1. Isomorphism Invariance of Spanning Forests -/

section IsoInvariance

private def pushSubgraph {V W : Type*} (e : V ≃ W) (F : SimpleGraph V) : SimpleGraph W where
  Adj a b := F.Adj (e.symm a) (e.symm b)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ F.loopless.irrefl _ h⟩

private instance instDecidableRelPushSubgraph {V W : Type*} (e : V ≃ W) (F : SimpleGraph V)
    [DecidableRel F.Adj] : DecidableRel (pushSubgraph e F).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (F.Adj (e.symm a) (e.symm b)))

private def pushSubgraphIso {V W : Type*} (e : V ≃ W) (F : SimpleGraph V) :
    pushSubgraph e F ≃g F where
  toEquiv := e.symm
  map_rel_iff' := Iff.rfl

/-- Equivalence between spanning forests of isomorphic graphs `G ≃g H`. -/
def SpanningForest.mapIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : SpanningForest G ≃ SpanningForest H where
  toFun F :=
    { toSimpleGraph := pushSubgraph e.toEquiv F.toSimpleGraph
      le := fun a b hab ↦ by
        have hG : G.Adj (e.symm a) (e.symm b) := F.le hab
        simpa using (e.map_rel_iff' (a := e.symm a) (b := e.symm b)).mpr hG
      isAcyclic := fun u c hc ↦
        F.isAcyclic (c.map (pushSubgraphIso e.toEquiv F.toSimpleGraph).toHom)
          (hc.map (pushSubgraphIso e.toEquiv F.toSimpleGraph).injective) }
  invFun F :=
    { toSimpleGraph := pushSubgraph e.symm.toEquiv F.toSimpleGraph
      le := fun a b hab ↦ by
        have hH : H.Adj (e a) (e b) := F.le hab
        exact (e.map_rel_iff' (a := a) (b := b)).mp hH
      isAcyclic := fun u c hc ↦
        F.isAcyclic (c.map (pushSubgraphIso e.symm.toEquiv F.toSimpleGraph).toHom)
          (hc.map (pushSubgraphIso e.symm.toEquiv F.toSimpleGraph).injective) }
  left_inv F := SpanningForest.ext (by
    ext a b
    change F.toSimpleGraph.Adj (e.symm (e a)) (e.symm (e b)) ↔ F.toSimpleGraph.Adj a b
    rw [e.symm_apply_apply, e.symm_apply_apply])
  right_inv F := SpanningForest.ext (by
    ext a b
    change F.toSimpleGraph.Adj (e (e.symm a)) (e (e.symm b)) ↔ F.toSimpleGraph.Adj a b
    rw [e.apply_symm_apply, e.apply_symm_apply])

/-- Isomorphic finite simple graphs have the same number of spanning forests. -/
theorem spanningForestCount_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    spanningForestCount G = spanningForestCount H := by
  rw [spanningForestCount_def, spanningForestCount_def]
  exact Fintype.card_congr (SpanningForest.mapIso e)

end IsoInvariance

/-! ### 2. Perturbed Cavity Continuity and Large-Girth Asymptotics -/

section LargeGirthLowerBound

private lemma maxDegree_induce_le_girth {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (P : W → Prop) [Fintype {w : W | P w}]
    [DecidableRel (H.induce {w : W | P w}).Adj] :
    (H.induce {w : W | P w}).maxDegree ≤ H.maxDegree := by
  refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ le_trans ?_ (H.degree_le_maxDegree v.1)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val (fun u hu ↦ (H.mem_neighborFinset _ _).mpr
    (((H.induce _).mem_neighborFinset _ _).mp hu)) (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma spectralDomainConst_lt_add_one_add {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    spectralDomainConst r < (r : ℝ) + 1 + ε := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  rw [spectralDomainConst_def]
  have hle : 2 * Real.sqrt (2 * ((r : ℝ) - 1)) ≤ (r : ℝ) + 1 := by
    have hsq : (2 * Real.sqrt (2 * ((r : ℝ) - 1))) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hdiff : ((r : ℝ) + 1) ^ 2 - 4 * (2 * ((r : ℝ) - 1)) = ((r : ℝ) - 3) ^ 2 := by ring
      nlinarith [sq_nonneg ((r : ℝ) - 3)]
    nlinarith [Real.sqrt_nonneg (2 * ((r : ℝ) - 1))]
  linarith

private lemma pred_lt_cavityY_add {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    (r : ℝ) - 1 < cavityY r ((r : ℝ) + 1 + ε) := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  rw [cavityY_def]
  have hdisc : ((r : ℝ) - 3) ^ 2 < ((r : ℝ) + 1 + ε) ^ 2 - 8 * ((r : ℝ) - 1) := by
    have hid : ((r : ℝ) + 1 + ε) ^ 2 - 8 * ((r : ℝ) - 1) - ((r : ℝ) - 3) ^ 2 =
        2 * ((r : ℝ) + 1) * ε + ε ^ 2 := by ring
    nlinarith
  have hsqrt : (r : ℝ) - 3 < Real.sqrt (((r : ℝ) + 1 + ε) ^ 2 - 8 * ((r : ℝ) - 1)) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ (r : ℝ) - 3)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  linarith

private lemma continuousAt_log_treeLimitA_zero {r : ℕ} (hr : 3 ≤ r) :
    ContinuousAt (fun ε : ℝ ↦ Real.log (treeLimitA r ((r : ℝ) + 1 + ε))) 0 ∧
      treeLimitA r ((r : ℝ) + 1 + 0) = bencsCsikvariConst r := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hy0 : cavityY r ((r : ℝ) + 1 + 0) = (r : ℝ) - 1 := by
    rw [add_zero, cavityY_def,
      show ((r : ℝ) + 1) ^ 2 - 8 * ((r : ℝ) - 1) = ((r : ℝ) - 3) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    ring
  have hA0 : treeLimitA r ((r : ℝ) + 1 + 0) = bencsCsikvariConst r := by
    rw [treeLimitA_def, bencsCsikvariConst_def, hy0]
    congr 2; ring
  have hcont_y : Continuous (fun ε : ℝ ↦ cavityY r ((r : ℝ) + 1 + ε)) := by
    have heq : (fun ε : ℝ ↦ cavityY r ((r : ℝ) + 1 + ε)) =
        fun ε : ℝ ↦ (((r : ℝ) + 1 + ε) +
          Real.sqrt (((r : ℝ) + 1 + ε) ^ 2 - 8 * ((r : ℝ) - 1))) / 2 :=
      funext fun ε ↦ cavityY_def r ((r : ℝ) + 1 + ε)
    rw [heq]
    exact ((continuous_const.add continuous_id).add
      (((continuous_const.add continuous_id).pow 2).sub continuous_const).sqrt).div_const 2
  have hsub_pos : 0 < (cavityY r ((r : ℝ) + 1 + 0)) ^ 2 - 2 := by
    rw [hy0]; nlinarith
  have hcont_den : ContinuousAt
      (fun ε : ℝ ↦ ((cavityY r ((r : ℝ) + 1 + ε)) ^ 2 - 2) ^ ((r : ℝ) / 2 - 1)) 0 :=
    (((hcont_y.pow 2).sub continuous_const).continuousAt).rpow continuousAt_const
      (Or.inl hsub_pos.ne')
  have hden_ne : ((cavityY r ((r : ℝ) + 1 + 0)) ^ 2 - 2) ^ ((r : ℝ) / 2 - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos hsub_pos _).ne'
  have hcont_A : ContinuousAt (fun ε : ℝ ↦ treeLimitA r ((r : ℝ) + 1 + ε)) 0 := by
    have heq : (fun ε : ℝ ↦ treeLimitA r ((r : ℝ) + 1 + ε)) =
        fun ε : ℝ ↦ (cavityY r ((r : ℝ) + 1 + ε)) ^ (r - 1) /
          ((cavityY r ((r : ℝ) + 1 + ε)) ^ 2 - 2) ^ ((r : ℝ) / 2 - 1) :=
      funext fun ε ↦ treeLimitA_def r ((r : ℝ) + 1 + ε)
    rw [heq]
    exact ((hcont_y.pow (r - 1)).continuousAt).div hcont_den hden_ne
  refine ⟨hcont_A.log ?_, hA0⟩
  rw [hA0]; exact (bencsCsikvariConst_pos hr).ne'

private lemma log_cycleMatchingPoly_one_le_log_spanningForestCount_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {ε : ℝ} (hε : 0 < ε) :
    Real.log (cycleMatchingPoly G ((r : ℝ) + 1 + ε) 1) ≤
      Real.log (spanningForestCount G : ℝ) + ε * (Fintype.card V : ℝ) := by
  classical
  set x : ℝ := (r : ℝ) + 1 + ε
  have hΔ : G.maxDegree ≤ r := G.maxDegree_le_of_forall_degree_le r fun v ↦ (hreg.degree_eq v).le
  have hx1 : 1 + (G.maxDegree : ℝ) ≤ x := by
    have h : (G.maxDegree : ℝ) ≤ r := by exact_mod_cast hΔ
    dsimp [x]; linarith
  have hP_pos := cycleMatchingPoly_one_pos_of_maxDegree_le G hx1
  have hF_pos : (0 : ℝ) < spanningForestCount G := by exact_mod_cast spanningForestCount_pos G
  have hterm : ∀ F : SpanningForest G,
      (∏ C : F.toSimpleGraph.ConnectedComponent,
        (1 + ∑ v ∈ F.componentFinset C, (x - 1 - (G.degree v : ℝ)))) ≤
      Real.exp (ε * (Fintype.card V : ℝ)) := fun F ↦ by
    have hcomp : ∀ C : F.toSimpleGraph.ConnectedComponent,
        1 + ∑ v ∈ F.componentFinset C, (x - 1 - (G.degree v : ℝ)) ≤
          Real.exp (ε * ((F.componentFinset C).card : ℝ)) := fun C ↦ by
      have hs : (∑ v ∈ F.componentFinset C, (x - 1 - (G.degree v : ℝ))) =
          ε * ((F.componentFinset C).card : ℝ) := by
        have hv_eq : ∀ v ∈ F.componentFinset C, x - 1 - (G.degree v : ℝ) = ε := fun v _ ↦ by
          rw [hreg.degree_eq v]; dsimp [x]; ring
        rw [Finset.sum_congr rfl hv_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hs]
      linarith [Real.add_one_le_exp (ε * ((F.componentFinset C).card : ℝ))]
    have hnn : ∀ C : F.toSimpleGraph.ConnectedComponent,
        0 ≤ 1 + ∑ v ∈ F.componentFinset C, (x - 1 - (G.degree v : ℝ)) := fun C ↦
      add_nonneg zero_le_one (Finset.sum_nonneg fun v _ ↦ by
        rw [hreg.degree_eq v]; dsimp [x]; linarith)
    have hprod : ∀ S : Finset F.toSimpleGraph.ConnectedComponent,
        (∏ C ∈ S, (1 + ∑ v ∈ F.componentFinset C, (x - 1 - (G.degree v : ℝ)))) ≤
          ∏ C ∈ S, Real.exp (ε * ((F.componentFinset C).card : ℝ)) := fun S ↦
      Finset.induction_on S le_rfl fun C T hCT ih ↦ by
        rw [Finset.prod_insert hCT, Finset.prod_insert hCT]
        exact mul_le_mul (hcomp C) ih (Finset.prod_nonneg fun C' _ ↦ hnn C') (Real.exp_pos _).le
    have hp := hprod Finset.univ
    rw [← Real.exp_sum, ← Finset.mul_sum, ← Nat.cast_sum] at hp
    have hV : ∑ C : F.toSimpleGraph.ConnectedComponent, (F.componentFinset C).card =
        Fintype.card V := by
      rw [← Finset.card_disjiUnion _ _ F.pairwiseDisjoint_componentFinset,
        F.disjiUnion_componentFinset_eq_univ, Finset.card_univ]
    rwa [hV] at hp
  have hsum_le : cycleMatchingPoly G x 1 ≤
      (spanningForestCount G : ℝ) * Real.exp (ε * (Fintype.card V : ℝ)) := by
    rw [cycleMatchingPoly_one_eq_sum_spanningForest G x, spanningForestCount_def]
    calc ∑ F : SpanningForest G, ∏ C : F.toSimpleGraph.ConnectedComponent,
          (1 + ∑ v ∈ F.componentFinset C, (x - 1 - (G.degree v : ℝ)))
        ≤ ∑ _F : SpanningForest G, Real.exp (ε * (Fintype.card V : ℝ)) :=
          Finset.sum_le_sum fun F _ ↦ hterm F
      _ = (Fintype.card (SpanningForest G) : ℝ) * Real.exp (ε * (Fintype.card V : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlog := Real.log_le_log hP_pos hsum_le
  rwa [Real.log_mul hF_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog

private lemma log_modMatchingPoly_sub_log_cycleMatchingPoly_one_le {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r)
    (hΔ : G.maxDegree ≤ r) {x : ℝ} (hx : (r : ℝ) + 1 ≤ x) :
    Real.log (modMatchingPoly G x) - Real.log (cycleMatchingPoly G x 1) ≤
      2 * ∑ C ∈ G.allSimpleCycles,
        cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
          cycleMatchingPoly G x 1 := by
  have hpos_Icc := cycleMatchingPoly_pos_on_Icc G hr hx hΔ
  have hcont_G : Continuous (fun t ↦ cycleMatchingPoly G x t) := by
    have heq : (fun t ↦ cycleMatchingPoly G x t) = fun t ↦ (cycleMatchingPolyX G x).eval t :=
      funext fun t ↦ cycleMatchingPoly_eq_eval G x t
    rw [heq]; exact (cycleMatchingPolyX G x).continuous
  have hcont_C : ∀ C ∈ G.allSimpleCycles,
      Continuous (fun t ↦ cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C})
        x t) := fun C _ ↦ by
    have heq : (fun t ↦ cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x t) =
        fun t ↦ (cycleMatchingPolyX (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x).eval t :=
      funext fun t ↦ cycleMatchingPoly_eq_eval _ x t
    rw [heq]; exact (cycleMatchingPolyX _ x).continuous
  let f' : ℝ → ℝ := fun t ↦ (-2 * ∑ C ∈ G.allSimpleCycles,
    cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x t) /
      cycleMatchingPoly G x t
  have hf'_int : IntervalIntegrable f' MeasureTheory.volume 0 1 :=
    (ContinuousOn.div (continuous_const.mul (continuous_finsetSum _ fun C hC ↦
      hcont_C C hC)).continuousOn hcont_G.continuousOn
        fun t ht ↦ (hpos_Icc t ht).ne').intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
    (hasDerivAt_cycleMatchingPoly_t G x t).log
      (hpos_Icc t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).ne') hf'_int
  rw [cycleMatchingPoly_eval_zero_eq_modMatchingPoly] at hFTC
  let ratio : SimpleCycle G → ℝ → ℝ := fun C t ↦
    cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x t /
      cycleMatchingPoly G x t
  have hratio_int : ∀ C ∈ G.allSimpleCycles,
      IntervalIntegrable (ratio C) MeasureTheory.volume 0 1 := fun C hC ↦
    ((hcont_C C hC).continuousOn.div hcont_G.continuousOn
      fun t ht ↦ (hpos_Icc t ht).ne').intervalIntegrable_of_Icc zero_le_one
  have hf'_eq : f' = fun t ↦ -2 * ∑ C ∈ G.allSimpleCycles, ratio C t := by
    ext t; dsimp only [f', ratio]; rw [← Finset.sum_div, mul_div_assoc]
  have hint_eq : Real.log (modMatchingPoly G x) - Real.log (cycleMatchingPoly G x 1) =
      2 * ∑ C ∈ G.allSimpleCycles, ∫ t in (0 : ℝ)..1, ratio C t := by
    have hneg := congrArg Neg.neg hFTC; change -(∫ t in (0 : ℝ)..1, f' t) = _ at hneg
    rw [neg_sub, hf'_eq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum hratio_int] at hneg; linarith
  have hmono_C : ∀ C ∈ G.allSimpleCycles,
      ∫ t in (0 : ℝ)..1, ratio C t ≤ ratio C 1 := fun C hC ↦ by
    have hmono := monotoneOn_cycleMatchingPoly_induce_sdiff_div G hr hx hΔ
      (simpleCycleVertexFinset C)
    have hint_le : ∫ t in (0 : ℝ)..1, ratio C t ≤ ∫ _t in (0 : ℝ)..1, ratio C 1 :=
      intervalIntegral.integral_mono_on zero_le_one (hratio_int C hC) intervalIntegrable_const
        fun t ht ↦ hmono ht ⟨zero_le_one, le_rfl⟩ ht.2
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_le
  linarith [Finset.sum_le_sum hmono_C]

private lemma girth_le_simpleCycle_length {V : Type*} (G : SimpleGraph V) (C : SimpleCycle G) :
    G.girth ≤ C.length := by
  obtain ⟨_, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk]
  exact hc.girth_le_length

private lemma large_girth_log_spanningForestCount_ge {r : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ g₀ : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree r → g₀ ≤ G.girth →
      Real.log (bencsCsikvariConst r) - η <
        (1 / (Fintype.card V : ℝ)) * Real.log (spanningForestCount G : ℝ) := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hcont0, hA0⟩ := continuousAt_log_treeLimitA_zero hr
  have hcont_sub : ContinuousAt
      (fun ε : ℝ ↦ Real.log (treeLimitA r ((r : ℝ) + 1 + ε)) - ε) 0 :=
    hcont0.sub continuousAt_id
  have hval0 : Real.log (treeLimitA r ((r : ℝ) + 1 + 0)) - 0 = Real.log (bencsCsikvariConst r) := by
    rw [hA0, sub_zero]
  rw [Metric.continuousAt_iff] at hcont_sub
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont_sub (η / 2) (half_pos hη)
  let ε : ℝ := δ₁ / 2
  have hε_pos : 0 < ε := half_pos hδ₁_pos
  have hε_dist : dist ε 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith
  have hA_close : Real.log (bencsCsikvariConst r) - η / 2 <
      Real.log (treeLimitA r ((r : ℝ) + 1 + ε)) - ε := by
    have hd := hδ₁ hε_dist
    rw [hval0, Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  let x : ℝ := (r : ℝ) + 1 + ε
  have hx_spec : spectralDomainConst r < x := spectralDomainConst_lt_add_one_add hr hε_pos
  have hx_ge : (r : ℝ) + 1 ≤ x := by dsimp [x]; linarith
  have hy_gt : (r : ℝ) - 1 < cavityY r x := pred_lt_cavityY_add hr hε_pos
  let Y : ℝ := ((r : ℝ) - 1 + cavityY r x) / 2
  have hY_gt : (r : ℝ) - 1 < Y := by dsimp [Y]; linarith
  have hY_lt : Y < cavityY r x := by dsimp [Y]; linarith
  have hY_pos : 0 < Y := by linarith
  let δ₀ : ℝ := x - 2 * ((r : ℝ) - 1) / Y - Y
  have hδ₀_pos : 0 < δ₀ := by
    have hx_id := eq_cavityY_add_div hr hx_spec
    have hy_pos := cavityY_pos hr hx_spec
    have hnum_pos : 0 < (cavityY r x - Y) * (Y * cavityY r x - 2 * ((r : ℝ) - 1)) :=
      mul_pos (by linarith) (by nlinarith)
    have hident : δ₀ =
        (cavityY r x - Y) * (Y * cavityY r x - 2 * ((r : ℝ) - 1)) / (Y * cavityY r x) := by
      have h1 : δ₀ = (cavityY r x + 2 * ((r : ℝ) - 1) / cavityY r x) -
          2 * ((r : ℝ) - 1) / Y - Y := by
        dsimp [δ₀]; congr 2
      rw [h1]
      field_simp [hY_pos.ne', hy_pos.ne']
      ring
    rw [hident]
    exact div_pos hnum_pos (mul_pos hY_pos hy_pos)
  let qY : ℝ := ((r : ℝ) - 1) / Y
  have hqY_pos : 0 < qY := div_pos (by linarith) hY_pos
  have hqY_lt1 : qY < 1 := (div_lt_one hY_pos).mpr hY_gt
  let C_mul : ℝ := 2 * (r : ℝ) / (Y - ((r : ℝ) - 1))
  have htend0 : Filter.Tendsto (fun k : ℕ ↦ C_mul * qY ^ k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hqY_pos.le hqY_lt1).const_mul C_mul
  have hev := (tendsto_order.mp htend0).2 (min δ₀ (η / 2)) (lt_min hδ₀_pos (half_pos hη))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  refine ⟨K + 3, fun {V} _ _ G _ hreg hgirth ↦ ?_⟩
  classical
  let g₀ : ℕ := K + 3
  have hg₀ : 3 ≤ g₀ := by omega
  have htail_lt : C_mul * qY ^ (g₀ - 2) < min δ₀ (η / 2) := hK (g₀ - 2) (by omega)
  have htail_δ₀ : C_mul * qY ^ (g₀ - 2) ≤ δ₀ := (htail_lt.trans_le (min_le_left _ _)).le
  have htail_η : C_mul * qY ^ (g₀ - 2) < η / 2 := htail_lt.trans_le (min_le_right _ _)
  have hΔ : G.maxDegree ≤ r := G.maxDegree_le_of_forall_degree_le r fun v ↦ (hreg.degree_eq v).le
  have hgC : ∀ C : SimpleCycle G, g₀ ≤ C.length :=
    fun C ↦ hgirth.trans (girth_le_simpleCycle_length G C)
  have hstepG : ∀ S : Finset V, S.Nonempty → ∀ z : {w : V | w ∉ S},
      (G.induce {w : V | w ∉ S}).degree z ≤ r - 1 →
      Y ≤ cycleMatchingPoly (G.induce {w : V | w ∉ S}) x 1 /
        cycleMatchingPoly ((G.induce {w : V | w ∉ S}).induce {w' | w' ≠ z}) x 1 :=
    fun S _ _ hz_deg ↦
      large_girth_vertex_ratio_ge (G.induce {w : V | w ∉ S}) hr hg₀
        ((maxDegree_induce_le_girth G _).trans hΔ)
        (fun C' ↦ by
          have hlen := length_mapSimpleCycleEmbedding (Embedding.induce {w : V | w ∉ S}) C'
          exact hlen ▸ hgC (mapSimpleCycleEmbedding (Embedding.induce {w : V | w ∉ S}) C'))
        hx_ge hY_gt htail_δ₀ hz_deg
  have hPG_pos : 0 < cycleMatchingPoly G x 1 :=
    cycleMatchingPoly_pos_on_Icc G hr hx_ge hΔ 1 ⟨zero_le_one, le_rfl⟩
  have hv_sum_le : ∀ v : V,
      2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
          cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
            cycleMatchingPoly G x 1 ≤ C_mul * qY ^ (g₀ - 2) := fun v ↦ by
    have hKv_pos : 0 < cycleMatchingPoly (G.induce {w : V | w ≠ v}) x 1 :=
      cycleMatchingPoly_pos_on_Icc _ hr hx_ge ((maxDegree_induce_le_girth G _).trans hΔ)
        1 ⟨zero_le_one, le_rfl⟩
    have hrec := cycleMatchingPoly_vertex_recurrence G v x 1
    have hdiv_eq : cycleMatchingPoly G x 1 / cycleMatchingPoly (G.induce {w : V | w ≠ v}) x 1 =
        x - 2 * ∑ u ∈ G.neighborFinset v,
              cycleMatchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) x 1 /
                cycleMatchingPoly (G.induce {w : V | w ≠ v}) x 1 -
          2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
              cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
                cycleMatchingPoly (G.induce {w : V | w ≠ v}) x 1 := by
      rw [hrec, mul_one]
      simp only [sub_div, mul_div_assoc, Finset.sum_div]
      rw [div_self hKv_pos.ne', mul_one]
    have hu_le : ∀ u ∈ G.neighborFinset v,
        cycleMatchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) x 1 /
          cycleMatchingPoly (G.induce {w : V | w ≠ v}) x 1 ≤ 1 / Y := fun u hu ↦ by
      have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      have huv : u ≠ v := hadj.ne.symm
      have hdeg_u := degree_induce_ne_le_pred G hΔ hadj
      have hrat := large_girth_vertex_ratio_ge (G.induce {w : V | w ≠ v}) hr hg₀
        ((maxDegree_induce_le_girth G _).trans hΔ)
        (fun C' ↦ by
          have hlen := length_mapSimpleCycleEmbedding (Embedding.induce {w : V | w ≠ v}) C'
          exact hlen ▸ hgC (mapSimpleCycleEmbedding (Embedding.induce {w : V | w ≠ v}) C'))
        hx_ge hY_gt htail_δ₀ hdeg_u
      rw [cycleMatchingPoly_eq_of_iso (induceNePairIso G v u huv)] at hrat
      have hKvu_pos : 0 < cycleMatchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) x 1 :=
        cycleMatchingPoly_pos_on_Icc _ hr hx_ge ((maxDegree_induce_le_girth G _).trans hΔ)
          1 ⟨zero_le_one, le_rfl⟩
      rw [div_le_div_iff₀ hKv_pos hY_pos, one_mul]
      linarith [(le_div_iff₀ hKvu_pos).mp hrat]
    have hN_le : 2 * ∑ u ∈ G.neighborFinset v,
          cycleMatchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) x 1 /
            cycleMatchingPoly (G.induce {w : V | w ≠ v}) x 1 ≤ 2 * (r : ℝ) / Y := by
      have hs := Finset.sum_le_sum hu_le
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg.degree_eq v, nsmul_eq_mul,
        mul_one_div] at hs
      rw [mul_div_assoc]; linarith
    have hC_kv := sum_cycles_through_vertex_le G hr hg₀ hΔ hgC hx_ge hY_gt hstepG v
    have hY2 : 2 < Y := by linarith
    have h1_lt :
        1 < cycleMatchingPoly G x 1 / cycleMatchingPoly (G.induce {w : V | w ≠ v}) x 1 := by
      have hgt : Y - 2 / Y ≤
          cycleMatchingPoly G x 1 / cycleMatchingPoly (G.induce {w : V | w ≠ v}) x 1 := by
        rw [hdiv_eq]
        have hexp_δ : x - 2 * (r : ℝ) / Y - δ₀ = Y - 2 / Y := by
          dsimp [δ₀]; field_simp [hY_pos.ne']; ring
        have hC_δ : 2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
            cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
              cycleMatchingPoly (G.induce {w : V | w ≠ v}) x 1 ≤ δ₀ := hC_kv.trans htail_δ₀
        linarith
      have h2Y_lt1 : 2 / Y < 1 := (div_lt_one hY_pos).mpr hY2
      linarith
    have hKv_le_PG :
        cycleMatchingPoly (G.induce {w : V | w ≠ v}) x 1 ≤ cycleMatchingPoly G x 1 :=
      le_of_lt ((one_lt_div hKv_pos).mp h1_lt)
    have hterm_le : 2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
          cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
            cycleMatchingPoly G x 1 ≤
        2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
          cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
            cycleMatchingPoly (G.induce {w : V | w ≠ v}) x 1 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun C _ ↦ ?_) zero_le_two
      have hPC_nn : 0 ≤
          cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 :=
        (cycleMatchingPoly_pos_on_Icc _ hr hx_ge ((maxDegree_induce_le_girth G _).trans hΔ)
          1 ⟨zero_le_one, le_rfl⟩).le
      exact div_le_div_of_nonneg_left hPC_nn hKv_pos hKv_le_PG
    exact hterm_le.trans hC_kv
  have htot_cycles : 2 * ∑ C ∈ G.allSimpleCycles,
        cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
          cycleMatchingPoly G x 1 ≤
      (Fintype.card V : ℝ) * (C_mul * qY ^ (g₀ - 2)) := by
    have hle_double : ∑ C ∈ G.allSimpleCycles,
          cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
            cycleMatchingPoly G x 1 ≤
        ∑ v : V, ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
          cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
            cycleMatchingPoly G x 1 := by
      have hswap : (∑ v : V,
            ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
              cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
                cycleMatchingPoly G x 1) =
          ∑ C ∈ G.allSimpleCycles, ((simpleCycleVertexFinset C).card : ℝ) *
            (cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
              cycleMatchingPoly G x 1) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        have h1 : (∑ v : V, if v ∈ simpleCycleVertexFinset C then
              cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
                cycleMatchingPoly G x 1 else 0) =
            ∑ _v ∈ simpleCycleVertexFinset C,
              cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
                cycleMatchingPoly G x 1 := by
          rw [← Finset.sum_filter]; congr 1; ext v; simp
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      refine Finset.sum_le_sum fun C _ ↦ ?_
      have hPC_nn : 0 ≤
          cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
            cycleMatchingPoly G x 1 :=
        div_nonneg (cycleMatchingPoly_pos_on_Icc _ hr hx_ge
          ((maxDegree_induce_le_girth G _).trans hΔ) 1 ⟨zero_le_one, le_rfl⟩).le hPG_pos.le
      have hc1 : (1 : ℝ) ≤ (simpleCycleVertexFinset C).card := by
        have h3 := three_le_card_simpleCycleVertexFinset C; exact_mod_cast (by omega : 1 ≤ _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hPC_nn
    calc 2 * ∑ C ∈ G.allSimpleCycles,
            cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
              cycleMatchingPoly G x 1
        ≤ ∑ v : V, 2 * ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
            cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x 1 /
              cycleMatchingPoly G x 1 := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hle_double zero_le_two
      _ ≤ ∑ _v : V, (C_mul * qY ^ (g₀ - 2)) := Finset.sum_le_sum fun v _ ↦ hv_sum_le v
      _ = (Fintype.card V : ℝ) * (C_mul * qY ^ (g₀ - 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hstepA : Real.log (cycleMatchingPoly G x 1) ≤
      Real.log (spanningForestCount G : ℝ) + ε * (Fintype.card V : ℝ) :=
    log_cycleMatchingPoly_one_le_log_spanningForestCount_add G hreg hε_pos
  have hstepB := (log_modMatchingPoly_sub_card_mul_log_treeLimitA_bounds G hr hreg hx_spec).1
  have hstepC := (log_modMatchingPoly_sub_log_cycleMatchingPoly_one_le G hr hΔ hx_ge).trans
    htot_cycles
  have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hlog_ge : (Fintype.card V : ℝ) *
      (Real.log (treeLimitA r x) - ε - C_mul * qY ^ (g₀ - 2)) ≤
      Real.log (spanningForestCount G : ℝ) := by
    have hexp_n : (Fintype.card V : ℝ) *
        (Real.log (treeLimitA r x) - ε - C_mul * qY ^ (g₀ - 2)) =
        (Fintype.card V : ℝ) * Real.log (treeLimitA r x) - ε * (Fintype.card V : ℝ) -
          (Fintype.card V : ℝ) * (C_mul * qY ^ (g₀ - 2)) := by ring
    linarith
  have hdiv_ge : Real.log (treeLimitA r x) - ε - C_mul * qY ^ (g₀ - 2) ≤
      (1 / (Fintype.card V : ℝ)) * Real.log (spanningForestCount G : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hn_pos, mul_comm]
    exact hlog_ge
  dsimp [x] at hdiv_ge
  linarith

/-- **Large-girth asymptotic limit**: for every `r ≥ 3` and any sequence `(G_k)` of nonempty finite
`r`-regular simple graphs whose girth tends to infinity, the normalized spanning-forest growth rate
`F(G_k) ^ (1 / |V(G_k)|)` converges to `bencsCsikvariConst r`. -/
theorem tendsto_spanningForestCount_rpow_of_girth_tendsto_atTop {r : ℕ} (hr : 3 ≤ r)
    {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, Nonempty (V k)]
    (G : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj]
    (hreg : ∀ k, (G k).IsRegularOfDegree r)
    (hgirth : Filter.Tendsto (fun k ↦ (G k).girth) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun k ↦ (spanningForestCount (G k) : ℝ) ^ (1 / (Fintype.card (V k) : ℝ)))
      Filter.atTop (nhds (bencsCsikvariConst r)) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun k ↦
    lt_of_le_of_lt (spanningForestCount_rpow_inv_card_le (G k) hr (hreg k)) hb⟩
  rcases le_or_gt b 0 with hb0 | hb_pos
  · refine Filter.Eventually.of_forall fun k ↦ lt_of_le_of_lt hb0 ?_
    exact Real.rpow_pos_of_pos (by exact_mod_cast spanningForestCount_pos (G k)) _
  · have hη_pos : 0 < Real.log (bencsCsikvariConst r) - Real.log b :=
      sub_pos.mpr (Real.log_lt_log hb_pos hb)
    obtain ⟨g₀, hg₀_prop⟩ := large_girth_log_spanningForestCount_ge hr hη_pos
    rw [Filter.tendsto_atTop_atTop] at hgirth
    obtain ⟨K, hK⟩ := hgirth g₀
    rw [Filter.eventually_atTop]
    refine ⟨K, fun k hk ↦ ?_⟩
    have hlog_gt := hg₀_prop (G k) (hreg k) (hK k hk)
    rw [sub_sub_cancel] at hlog_gt
    have hF_pos : (0 : ℝ) < spanningForestCount (G k) := by
      exact_mod_cast spanningForestCount_pos (G k)
    have hexp := Real.exp_lt_exp.mpr hlog_gt
    rwa [Real.exp_log hb_pos, mul_comm, ← Real.rpow_def_of_pos hF_pos] at hexp

end LargeGirthLowerBound

/-! ### 3. Supremum Optimality over All Nonempty Finite `r`-Regular Simple Graphs -/

section SupremumOptimality

universe u

/-- The set of normalized spanning-forest growth rates `F(G) ^ (1 / |V(G)|)` over the family
`\mathcal{G}_r` of all nonempty finite `r`-regular simple graphs with vertex type in `Type u`. -/
def regularSpanningForestGrowthSet (r : ℕ) : Set ℝ :=
  {z : ℝ | ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree r ∧
    z = (spanningForestCount G : ℝ) ^ (1 / (Fintype.card V : ℝ))}

/-- Definitional unfolding of `Papers.«arxiv-2610.05722».regularSpanningForestGrowthSet`. -/
theorem regularSpanningForestGrowthSet_def (r : ℕ) :
    regularSpanningForestGrowthSet.{u} r =
      {z : ℝ | ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V)
        (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.IsRegularOfDegree r ∧
        z = (spanningForestCount G : ℝ) ^ (1 / (Fintype.card V : ℝ))} := by rfl

private lemma ulift_mem_regularSpanningForestGrowthSet {m r : ℕ} (hm : 0 < m)
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree r) :
    (spanningForestCount H : ℝ) ^ (1 / (m : ℝ)) ∈ regularSpanningForestGrowthSet.{u} r := by
  have hiso : pushSubgraph (Equiv.ulift.{u, 0}.symm) H ≃g H :=
    pushSubgraphIso (Equiv.ulift.{u, 0}.symm) H
  have hG_reg : (pushSubgraph (Equiv.ulift.{u, 0}.symm) H).IsRegularOfDegree r := fun v ↦ by
    have hd := hiso.degree_eq v
    exact hd.symm.trans (hreg (hiso v))
  have hne : Nonempty (ULift.{u} (Fin m)) := ⟨ULift.up ⟨0, hm⟩⟩
  refine ⟨ULift.{u} (Fin m), inferInstance, hne,
    pushSubgraph (Equiv.ulift.{u, 0}.symm) H, inferInstance, hG_reg, ?_⟩
  rw [spanningForestCount_eq_of_iso hiso, Fintype.card_ulift, Fintype.card_fin]

/-- For every `r ≥ 3`, the family `\mathcal{G}_r` of nonempty finite `r`-regular simple graphs is
nonempty. -/
theorem regularSpanningForestGrowthSet_nonempty {r : ℕ} (hr : 3 ≤ r) :
    (regularSpanningForestGrowthSet.{u} r).Nonempty := by
  obtain ⟨n, G, hdec, hn_pos, hreg, _, _, _⟩ := exists_regular_girth_tendsto_atTop hr
  let _ : DecidableRel (G 0).Adj := hdec 0
  exact ⟨_, ulift_mem_regularSpanningForestGrowthSet (hn_pos 0) (G 0) (hreg 0)⟩

/-- Strictness across `\mathcal{G}_r`: `bencsCsikvariConst r` is not attained by any finite
nonempty `r`-regular simple graph (`r ≥ 3`). -/
theorem bencsCsikvariConst_notMem_regularSpanningForestGrowthSet {r : ℕ} (hr : 3 ≤ r) :
    bencsCsikvariConst r ∉ regularSpanningForestGrowthSet.{u} r := by
  rintro ⟨V, _, _, G, _, hreg, heq⟩
  exact (ne_of_gt (spanningForestCount_rpow_inv_card_lt G hr hreg)) heq

/-- Least-upper-bound optimality: for every `r ≥ 3`, `bencsCsikvariConst r` is the least upper
bound of `F(G) ^ (1 / |V(G)|)` over all nonempty finite `r`-regular simple graphs `G`. -/
theorem isLUB_regularSpanningForestGrowthSet {r : ℕ} (hr : 3 ≤ r) :
    IsLUB (regularSpanningForestGrowthSet.{u} r) (bencsCsikvariConst r) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro z ⟨V, _, _, G, _, hreg, rfl⟩
    exact spanningForestCount_rpow_inv_card_le G hr hreg
  · by_contra hlt; push Not at hlt
    obtain ⟨n, G, hdec, hn_pos, hreg, _, _, hgirth⟩ := exists_regular_girth_tendsto_atTop hr
    let _ : ∀ k, DecidableRel (G k).Adj := hdec
    have _ : ∀ k, Nonempty (Fin (n k)) := fun k ↦ ⟨⟨0, hn_pos k⟩⟩
    have htend := tendsto_spanningForestCount_rpow_of_girth_tendsto_atTop hr G hreg hgirth
    obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).1 b hlt).exists
    have hmem : (spanningForestCount (G k) : ℝ) ^ (1 / (Fintype.card (Fin (n k)) : ℝ)) ∈
        regularSpanningForestGrowthSet.{u} r := by
      rw [Fintype.card_fin]
      exact ulift_mem_regularSpanningForestGrowthSet (hn_pos k) (G k) (hreg k)
    exact not_le_of_gt hk (hb hmem)

/-- Supremum optimality: `\sup_{G \in \mathcal{G}_r} F(G)^{1 / |V(G)|} = bencsCsikvariConst r` for
every `r ≥ 3`. -/
theorem sSup_regularSpanningForestGrowthSet {r : ℕ} (hr : 3 ≤ r) :
    sSup (regularSpanningForestGrowthSet.{u} r) = bencsCsikvariConst r :=
  (isLUB_regularSpanningForestGrowthSet.{u} hr).csSup_eq
    (regularSpanningForestGrowthSet_nonempty.{u} hr)

end SupremumOptimality

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete optimality witness at `r = 3`: the supremum of `F(G) ^ (1 / |V(G)|)` over nonempty
finite `3`-regular simple graphs equals `2 * √2`, is not attained on any finite graph, and exceeds
the growth rate of `K_4`. -/
theorem witness_girthOptimality_three :
    sSup (regularSpanningForestGrowthSet.{0} 3) = 2 * Real.sqrt 2 ∧
      2 * Real.sqrt 2 ∉ regularSpanningForestGrowthSet.{0} 3 ∧
      (spanningForestCount (⊤ : SimpleGraph (Fin 4)) : ℝ) ^ (1 / (4 : ℝ)) ∈
        regularSpanningForestGrowthSet.{0} 3 := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
  refine ⟨(sSup_regularSpanningForestGrowthSet.{0} (le_refl 3)).trans bencsCsikvariConst_three,
    bencsCsikvariConst_three ▸
      bencsCsikvariConst_notMem_regularSpanningForestGrowthSet.{0} (le_refl 3),
    ⟨Fin 4, inferInstance, inferInstance, ⊤, inferInstance, hreg,
      by rw [Fintype.card_fin]; norm_num⟩⟩

/-- Concrete optimality witness at `r = 4`: the supremum of `F(G) ^ (1 / |V(G)|)` over nonempty
finite `4`-regular simple graphs equals `bencsCsikvariConst 4 = 27 / 7`, is not attained, and
contains the growth rate of `K_5`. -/
theorem witness_girthOptimality_four :
    sSup (regularSpanningForestGrowthSet.{0} 4) = 27 / 7 ∧
      (27 / 7 : ℝ) ∉ regularSpanningForestGrowthSet.{0} 4 ∧
      (spanningForestCount (⊤ : SimpleGraph (Fin 5)) : ℝ) ^ (1 / (5 : ℝ)) ∈
        regularSpanningForestGrowthSet.{0} 4 := by
  have hB4 : bencsCsikvariConst 4 = 27 / 7 := by rw [bencsCsikvariConst_def]; norm_num
  have hreg : (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide
  refine ⟨(sSup_regularSpanningForestGrowthSet.{0} (by omega)).trans hB4,
    hB4 ▸ bencsCsikvariConst_notMem_regularSpanningForestGrowthSet.{0} (by omega),
    ⟨Fin 5, inferInstance, inferInstance, ⊤, inferInstance, hreg,
      by rw [Fintype.card_fin]; norm_num⟩⟩

end Witnesses

end Papers.arxiv_2610_05722
