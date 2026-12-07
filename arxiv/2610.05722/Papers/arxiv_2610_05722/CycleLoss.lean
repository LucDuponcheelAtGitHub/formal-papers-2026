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

public import Papers.arxiv_2610_05722.CycleMatchingPoly
public import Papers.arxiv_2610_05722.ModMatchingPoly
public import Papers.arxiv_2610_05722.SpanningForest

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2610_05722.CycleMatchingPolyRecurrence
import Papers.arxiv_2610_05722.ForestIdentity

/-!
# Ratio Monotonicity on `[0, 1]` and the Cycle-Loss Inequality

This module establishes positivity and monotonicity of vertex and subset-deletion ratios of the
cycle-matching polynomial $P_G(x, t)$ on $t \in [0, 1]$, together with the logarithmic cycle-loss
inequality comparing the spanning-forest count $F(G)$ to the modified matching polynomial
$M_G(r + 1)$ (`arXiv:2610.05722`):

1. **Positivity and ratio monotonicity on $[0, 1]$**: for $z \ge 3$, $x \ge z + 1$, and
   $\Delta(G) \le z$, $P_G(x, t) > 0$ on $[0, 1]$, $t \mapsto P_G(x, t) / P_{G - v}(x, t)$ is
   antitone, and $t \mapsto P_{G - S}(x, t) / P_G(x, t)$ is monotone.
2. **Cycle-loss inequality**: for an $r$-regular graph ($r \ge 3$),
   $\ln F(G) \le \ln M_G(r + 1) - 2 \sum_{C \in \mathcal{C}(G)} \rho_r^{-|C|}$ with
   $\rho_r = (r + 1) - r / (r + 1)$.
3. **Concrete witnesses on $K_4$**: exact evaluation $F(K_4) = P_{K_4}(4, 1) = 38$, positivity
   on $[0, 1]$, and verification of the cycle-loss bound.

## Main declarations

- `Papers.«arxiv-2610.05722».cycleMatchingPoly_pos_on_Icc`
- `Papers.«arxiv-2610.05722».antitoneOn_cycleMatchingPoly_div_induce`
- `Papers.«arxiv-2610.05722».monotoneOn_cycleMatchingPoly_induce_sdiff_div`
- `Papers.«arxiv-2610.05722».rhoReg`, `Papers.«arxiv-2610.05722».rhoReg_def`,
  `Papers.«arxiv-2610.05722».rhoReg_eq`, `Papers.«arxiv-2610.05722».rhoReg_pos`
- `Papers.«arxiv-2610.05722».log_spanningForestCount_le_log_modMatchingPoly_sub_sum_cycles`
- `Papers.«arxiv-2610.05722».witness_cycleMatchingPoly_top_fin_four`
- `Papers.«arxiv-2610.05722».witness_cycleLoss_top_fin_four`

## Source correspondence

Corresponds to Section 2 of `arXiv:2610.05722`
(`A_sharp_upper_bound_on_the_number_of_spanning_forests_of_regular_graphs.tex`,
`arXiv:2610.05722`), lines 667–804:
- **Lemma `\label{lem:monotonicity}` & Corollary `\label{cor:1}`**:
  `Papers.«arxiv-2610.05722».cycleMatchingPoly_pos_on_Icc`,
  `Papers.«arxiv-2610.05722».antitoneOn_cycleMatchingPoly_div_induce`,
  `Papers.«arxiv-2610.05722».monotoneOn_cycleMatchingPoly_induce_sdiff_div`.
- **Lemma `\label{lemma:cycle-loss}`**: `Papers.«arxiv-2610.05722».rhoReg`,
  `Papers.«arxiv-2610.05722».log_spanningForestCount_le_log_modMatchingPoly_sub_sum_cycles`.

-/

public section

namespace Papers.arxiv_2610_05722

open SimpleGraph
open scoped BigOperators _root_.Papers.arxiv_2610_05722

/-! ### 1. Positivity and Ratio Monotonicity on `[0, 1]` -/

section Monotonicity

private lemma card_subtype_notMem_finset {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) :
    Fintype.card {v : V | v ∉ R} = Fintype.card V - R.card := by
  rw [Fintype.card_of_subtype (Finset.univ \ R) (fun _ ↦ by simp),
    Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ]

private lemma card_subtype_ne_fin {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase v) (fun _ ↦ by simp),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma maxDegree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : V → Prop) [Fintype {w : V | P w}]
    [DecidableRel (G.induce {w : V | P w}).Adj] :
    (G.induce {w : V | P w}).maxDegree ≤ G.maxDegree := by
  refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ le_trans ?_ (G.degree_le_maxDegree v.1)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val (fun u hu ↦ (G.mem_neighborFinset _ _).mpr
    (((G.induce _).mem_neighborFinset _ _).mp hu)) (fun _ _ _ _ h ↦ Subtype.ext h)

private def induceSdiffEmptyIso {V : Type*} (G : SimpleGraph V) :
    G.induce {w : V | w ∉ (∅ : Finset V)} ≃g G where
  toFun v := v.1; invFun v := ⟨v, Finset.notMem_empty v⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private def induceSdiffInsertIso {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) {v : V} (hv : v ∉ S) :
    (G.induce {w : V | w ∉ S}).induce {u : {w : V | w ∉ S} | u ≠ ⟨v, hv⟩} ≃g
      G.induce {w : V | w ∉ insert v S} where
  toFun u := ⟨u.1.1, fun h ↦ (Finset.mem_insert.mp h).elim (fun hEq ↦ u.2 (Subtype.ext hEq)) u.1.2⟩
  invFun u := ⟨⟨u.1, fun h ↦ u.2 (Finset.mem_insert_of_mem h)⟩,
    fun h ↦ u.2 ((congrArg Subtype.val h).symm ▸ Finset.mem_insert_self v S)⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private def induceNeSdiffSingletonIso {V : Type*} (G : SimpleGraph V)
    (v u : V) (huv : u ≠ v) :
    (G.induce {w : V | w ≠ v}).induce {x : {w : V | w ≠ v} | x ∉ ({⟨u, huv⟩} : Finset _)} ≃g
      G.induce {w : V | w ≠ v ∧ w ≠ u} where
  toFun x := ⟨x.1.1, x.1.2, fun h ↦ x.2 (Finset.mem_singleton.mpr (Subtype.ext h))⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val (Finset.mem_singleton.mp h))⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private def induceNeSdiffCycleIso {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C : SimpleCycle G) {v : V} (hv : v ∈ simpleCycleVertexFinset C) :
    let T := Finset.univ.filter fun w : {w : V | w ≠ v} ↦ w.1 ∈ simpleCycleVertexFinset C
    (G.induce {w : V | w ≠ v}).induce {x : {w : V | w ≠ v} | x ∉ T} ≃g
      G.induce {w : V | w ∉ simpleCycleVertexFinset C} where
  toFun x := ⟨x.1.1, fun h ↦ x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  invFun x := ⟨⟨x.1, fun h ↦ x.2 (h ▸ hv)⟩, fun h ↦ x.2 (Finset.mem_filter.mp h).2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private lemma monotoneOn_induce_sdiff_div_of_antitoneOn {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (x : ℝ)
    (hpos : ∀ T : Finset W, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < cycleMatchingPoly (H.induce {w : W | w ∉ T}) x t)
    (hanti : ∀ T : Finset W, ∀ v : {w : W | w ∉ T},
      AntitoneOn (fun t ↦ cycleMatchingPoly (H.induce {w : W | w ∉ T}) x t /
        cycleMatchingPoly ((H.induce {w : W | w ∉ T}).induce {u | u ≠ v}) x t)
        (Set.Icc (0 : ℝ) 1)) :
    ∀ S : Finset W, MonotoneOn (fun t ↦ cycleMatchingPoly (H.induce {w : W | w ∉ S}) x t /
      cycleMatchingPoly H x t) (Set.Icc (0 : ℝ) 1) := by
  intro S; induction S using Finset.induction_on with
  | empty =>
    intro a ha b hb _; dsimp only
    have hpa : 0 < cycleMatchingPoly H x a := by
      rw [← cycleMatchingPoly_eq_of_iso (induceSdiffEmptyIso H)]; exact hpos ∅ a ha
    have hpb : 0 < cycleMatchingPoly H x b := by
      rw [← cycleMatchingPoly_eq_of_iso (induceSdiffEmptyIso H)]; exact hpos ∅ b hb
    simp only [cycleMatchingPoly_eq_of_iso (induceSdiffEmptyIso H)]
    rw [div_self hpa.ne', div_self hpb.ne']
  | @insert v S hv ih =>
    let H_S := H.induce {w : W | w ∉ S}; let v' : {w : W | w ∉ S} := ⟨v, hv⟩
    let f₁ : ℝ → ℝ := fun t ↦
      cycleMatchingPoly (H_S.induce {u | u ≠ v'}) x t / cycleMatchingPoly H_S x t
    let f₂ : ℝ → ℝ := fun t ↦ cycleMatchingPoly H_S x t / cycleMatchingPoly H x t
    have hf₁_mono : MonotoneOn f₁ (Set.Icc (0 : ℝ) 1) := fun a ha b hb hab ↦ by
      have hden : 0 < cycleMatchingPoly H_S x b /
          cycleMatchingPoly (H_S.induce {u | u ≠ v'}) x b := by
        refine div_pos (hpos S b hb) ?_
        rw [cycleMatchingPoly_eq_of_iso (induceSdiffInsertIso H S hv)]
        exact hpos (insert v S) b hb
      dsimp only [f₁]
      rw [← inv_div (cycleMatchingPoly H_S x a), ← inv_div (cycleMatchingPoly H_S x b)]
      exact inv_anti₀ hden (hanti S v' ha hb hab)
    have hf₁_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₁ t := fun t ht ↦ div_nonneg (by
      rw [cycleMatchingPoly_eq_of_iso (induceSdiffInsertIso H S hv)]
      exact (hpos (insert v S) t ht).le) (hpos S t ht).le
    have hf₂_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₂ t := fun t ht ↦ div_nonneg (hpos S t ht).le
      (by rw [← cycleMatchingPoly_eq_of_iso (induceSdiffEmptyIso H)]; exact (hpos ∅ t ht).le)
    have hprod_mono := hf₁_mono.mul ih hf₁_nn hf₂_nn
    intro a ha b hb hab
    have hEq_at : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        cycleMatchingPoly (H.induce {w : W | w ∉ insert v S}) x t / cycleMatchingPoly H x t =
          f₁ t * f₂ t := fun t ht ↦ by
      have hS_ne : cycleMatchingPoly H_S x t ≠ 0 := (hpos S t ht).ne'
      rw [← cycleMatchingPoly_eq_of_iso (induceSdiffInsertIso H S hv)]
      dsimp only [f₁, f₂, H_S, v']; rw [div_mul_div_cancel₀ hS_ne]
    dsimp only; rw [hEq_at a ha, hEq_at b hb]; exact hprod_mono ha hb hab

private lemma cycleMatchingPoly_pos_and_antitone :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → ∀ {z : ℕ}, 3 ≤ z → G.maxDegree ≤ z → ∀ {x : ℝ}, (z : ℝ) + 1 ≤ x →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < cycleMatchingPoly G x t) ∧
        (∀ v : V, AntitoneOn (fun t ↦ cycleMatchingPoly G x t /
          cycleMatchingPoly (G.induce {w : V | w ≠ v}) x t) (Set.Icc (0 : ℝ) 1)) := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro V _ _ G _ hn z hz hΔ x hx
    have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < cycleMatchingPoly G x t := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · intro t _
        rw [cycleMatchingPoly_isEmpty G (Fintype.card_eq_zero_iff.mp hn)]; exact zero_lt_one
      · have hnonpos : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), -2 * ∑ C ∈ G.allSimpleCycles,
            cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x s ≤ 0 :=
          fun s hs ↦ by
            have hsum_nn : 0 ≤ ∑ C ∈ G.allSimpleCycles,
                cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x s :=
              Finset.sum_nonneg fun C _ ↦ by
                have hcard_lt : Fintype.card {w : V | w ∉ simpleCycleVertexFinset C} < n := by
                  rw [card_subtype_notMem_finset, hn, card_simpleCycleVertexFinset C]
                  have h3 := C.three_le_length; have hle := C.length_le_card; omega
                exact (ih _ hcard_lt (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) rfl hz
                  ((maxDegree_induce_le G _).trans hΔ) hx).1 s (interior_subset hs) |>.le
            linarith
        have hcont : ContinuousOn (fun t ↦ cycleMatchingPoly G x t) (Set.Icc (0 : ℝ) 1) := by
          have heq : (fun t ↦ cycleMatchingPoly G x t) = fun t ↦ (cycleMatchingPolyX G x).eval t :=
            funext fun t ↦ cycleMatchingPoly_eq_eval G x t
          rw [heq]; exact (cycleMatchingPolyX G x).continuous.continuousOn
        have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont
          (fun s _ ↦ (hasDerivAt_cycleMatchingPoly_t G x s).hasDerivWithinAt) hnonpos
        have hx1 : 1 + (G.maxDegree : ℝ) ≤ x := by
          have hΔr : (G.maxDegree : ℝ) ≤ z := by exact_mod_cast hΔ
          linarith
        intro t ht
        exact lt_of_lt_of_le (cycleMatchingPoly_one_pos_of_maxDegree_le G hx1)
          (hanti ht ⟨zero_le_one, le_rfl⟩ ht.2)
    refine ⟨hpos, fun v ↦ ?_⟩
    let K := G.induce {w : V | w ≠ v}
    have hK_card : Fintype.card {w : V | w ≠ v} < n := by
      rw [card_subtype_ne_fin v]; have h0 := Fintype.card_pos_iff.mpr ⟨v⟩; rw [hn]; omega
    have hK_mono : ∀ T : Finset {w : V | w ≠ v}, MonotoneOn (fun t ↦
        cycleMatchingPoly (K.induce {u : {w : V | w ≠ v} | u ∉ T}) x t /
          cycleMatchingPoly K x t)
        (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_induce_sdiff_div_of_antitoneOn K x (fun T t ht ↦ ?_) (fun T u ↦ ?_)
      · have hT_card := (Fintype.card_subtype_le (fun u : {w : V | w ≠ v} ↦ u ∉ T)).trans_lt hK_card
        exact (ih _ hT_card (K.induce {u : {w : V | w ≠ v} | u ∉ T}) rfl hz
          ((maxDegree_induce_le _ _).trans ((maxDegree_induce_le G _).trans hΔ)) hx).1 t ht
      · have hT_card := (Fintype.card_subtype_le (fun u : {w : V | w ≠ v} ↦ u ∉ T)).trans_lt hK_card
        exact (ih _ hT_card (K.induce {u : {w : V | w ≠ v} | u ∉ T}) rfl hz
          ((maxDegree_induce_le _ _).trans ((maxDegree_induce_le G _).trans hΔ)) hx).2 u
    have hK_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < cycleMatchingPoly K x t := fun t ht ↦
      (ih _ hK_card K rfl hz ((maxDegree_induce_le G _).trans hΔ) hx).1 t ht
    let fN : ℝ → ℝ := fun t ↦ ∑ u ∈ G.neighborFinset v,
      cycleMatchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) x t / cycleMatchingPoly K x t
    let fC : ℝ → ℝ := fun t ↦
      ∑ C ∈ G.allSimpleCycles.filter (fun C ↦ v ∈ simpleCycleVertexFinset C),
        cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x t /
          cycleMatchingPoly K x t
    have hfN_mono : MonotoneOn fN (Set.Icc (0 : ℝ) 1) := fun a ha b hb hab ↦
      Finset.sum_le_sum fun u hu ↦ by
        have huv : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne.symm
        rw [← cycleMatchingPoly_eq_of_iso (induceNeSdiffSingletonIso G v u huv),
          ← cycleMatchingPoly_eq_of_iso (induceNeSdiffSingletonIso G v u huv)]
        convert hK_mono {⟨u, huv⟩} ha hb hab
    have hfC_mono : MonotoneOn fC (Set.Icc (0 : ℝ) 1) := fun a ha b hb hab ↦
      Finset.sum_le_sum fun C hC ↦ by
        have hvC : v ∈ simpleCycleVertexFinset C := (Finset.mem_filter.mp hC).2
        rw [← cycleMatchingPoly_eq_of_iso (induceNeSdiffCycleIso G C hvC),
          ← cycleMatchingPoly_eq_of_iso (induceNeSdiffCycleIso G C hvC)]
        let T_C : Finset {w : V | w ≠ v} :=
          Finset.univ.filter fun w : {w : V | w ≠ v} ↦ w.1 ∈ simpleCycleVertexFinset C
        convert hK_mono T_C ha hb hab
    have hfC_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ fC t := fun t ht ↦
      Finset.sum_nonneg fun C _ ↦ div_nonneg (by
        have hcard_lt : Fintype.card {w : V | w ∉ simpleCycleVertexFinset C} < n := by
          rw [card_subtype_notMem_finset, hn, card_simpleCycleVertexFinset C]
          have h3 := C.three_le_length; have hle := C.length_le_card; omega
        exact (ih _ hcard_lt (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) rfl hz
          ((maxDegree_induce_le G _).trans hΔ) hx).1 t ht |>.le) (hK_pos t ht).le
    have h2t_mono : MonotoneOn (fun t : ℝ ↦ 2 * t) (Set.Icc (0 : ℝ) 1) :=
      fun _ _ _ _ hab ↦ by linarith
    have hprod_mono : MonotoneOn (fun t ↦ (2 * t) * fC t) (Set.Icc (0 : ℝ) 1) :=
      h2t_mono.mul hfC_mono (fun _ ht ↦ by linarith [ht.1]) hfC_nn
    intro a ha b hb hab
    have hrec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        cycleMatchingPoly G x t / cycleMatchingPoly K x t =
          x - 2 * fN t - (2 * t) * fC t :=
      fun t ht ↦ by
        have hKt : cycleMatchingPoly K x t ≠ 0 := (hK_pos t ht).ne'
        rw [cycleMatchingPoly_vertex_recurrence G v x t]; dsimp only [fN, fC, K]
        simp only [sub_div, mul_div_assoc, Finset.mul_sum, Finset.sum_div]
        rw [div_self hKt, mul_one]
    dsimp only; rw [hrec a ha, hrec b hb]
    have h1 := hfN_mono ha hb hab; have h2 := hprod_mono ha hb hab; linarith

/-- Positivity of `P_G(x, t)` for every `t ∈ [0, 1]` whenever `z ≥ 3`, `x ≥ z + 1`, and
`Δ(G) ≤ z`. -/
theorem cycleMatchingPoly_pos_on_Icc {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : (z : ℝ) + 1 ≤ x)
    (hΔ : G.maxDegree ≤ z) : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < cycleMatchingPoly G x t := by
  classical
  exact (cycleMatchingPoly_pos_and_antitone (Fintype.card V) G rfl hz hΔ hx).1

/-- Antitonicity of the vertex ratio `t ↦ P_G(x, t) / P_{G - v}(x, t)` on `[0, 1]` whenever
`z ≥ 3`, `x ≥ z + 1`, and `Δ(G) ≤ z`. -/
theorem antitoneOn_cycleMatchingPoly_div_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : (z : ℝ) + 1 ≤ x)
    (hΔ : G.maxDegree ≤ z) (v : V) :
    AntitoneOn (fun t ↦ cycleMatchingPoly G x t /
      cycleMatchingPoly (G.induce {w : V | w ≠ v}) x t) (Set.Icc (0 : ℝ) 1) :=
  (cycleMatchingPoly_pos_and_antitone (Fintype.card V) G rfl hz hΔ hx).2 v

/-- Monotonicity of the subset-deletion ratio `t ↦ P_{G - S}(x, t) / P_G(x, t)` on `[0, 1]`
whenever `z ≥ 3`, `x ≥ z + 1`, and `Δ(G) ≤ z`. -/
theorem monotoneOn_cycleMatchingPoly_induce_sdiff_div {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : ℕ} (hz : 3 ≤ z) {x : ℝ} (hx : (z : ℝ) + 1 ≤ x)
    (hΔ : G.maxDegree ≤ z) (S : Finset V) :
    MonotoneOn (fun t ↦ cycleMatchingPoly (G.induce {w : V | w ∉ S}) x t /
      cycleMatchingPoly G x t) (Set.Icc (0 : ℝ) 1) :=
  monotoneOn_induce_sdiff_div_of_antitoneOn G x
    (fun T ↦ cycleMatchingPoly_pos_on_Icc (G.induce {w : V | w ∉ T}) hz hx
      ((maxDegree_induce_le G _).trans hΔ))
    (fun T v ↦ antitoneOn_cycleMatchingPoly_div_induce (G.induce {w : V | w ∉ T}) hz hx
      ((maxDegree_induce_le G _).trans hΔ) v) S

end Monotonicity

/-! ### 2. Cycle-Loss Bound -/

section CycleLoss

/-- Regularity ratio constant `ρ_r = (r + 1) - r / (r + 1)` appearing in the cycle-loss
bound. -/
noncomputable def rhoReg (r : ℕ) : ℝ := ((r : ℝ) + 1) - (r : ℝ) / ((r : ℝ) + 1)

/-- Definitional expansion of `Papers.«arxiv-2610.05722».rhoReg`. -/
theorem rhoReg_def (r : ℕ) : rhoReg r = ((r : ℝ) + 1) - (r : ℝ) / ((r : ℝ) + 1) := by rfl

/-- Single-fraction form `ρ_r = (r^2 + r + 1) / (r + 1)`. -/
theorem rhoReg_eq (r : ℕ) : rhoReg r = ((r : ℝ) ^ 2 + (r : ℝ) + 1) / ((r : ℝ) + 1) := by
  have hden : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [rhoReg_def]; field_simp [hden]; ring

/-- Positivity `0 < ρ_r` for every `r : ℕ`. -/
theorem rhoReg_pos (r : ℕ) : 0 < rhoReg r := by rw [rhoReg_eq]; positivity

private lemma modMatchingPoly_pos_of_maxDegree_le_add_one {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ} (hr : 3 ≤ r) (hHΔ : H.maxDegree ≤ r) :
    0 < modMatchingPoly H ((r : ℝ) + 1) := by
  rw [← cycleMatchingPoly_eval_zero_eq_modMatchingPoly]
  exact cycleMatchingPoly_pos_on_Icc H hr le_rfl hHΔ 0 ⟨le_rfl, zero_le_one⟩

private lemma prod_range_div_real (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (n : ℕ) :
    (∏ i ∈ Finset.range n, f i / f (i + 1)) = f 0 / f n := by
  induction n with
  | zero => simp [(hf 0).ne']
  | succ n ih => rw [Finset.prod_range_succ, ih]; have hfn := (hf n).ne'; field_simp [hfn]

private lemma rho_induce_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : ℕ} (hr : 3 ≤ r) (hHΔ : H.maxDegree ≤ r)
    (v : W) : modMatchingPoly H ((r : ℝ) + 1) /
        modMatchingPoly (H.induce {w : W | w ≠ v}) ((r : ℝ) + 1) ≤
      ((r : ℝ) + 1) - 2 * (H.degree v : ℝ) / ((r : ℝ) + 1) := by
  let x₀ : ℝ := (r : ℝ) + 1; have hx₀_pos : 0 < x₀ := by positivity
  let H' := H.induce {w : W | w ≠ v}
  have hH'Δ : H'.maxDegree ≤ r := (maxDegree_induce_le H (fun w : W ↦ w ≠ v)).trans hHΔ
  have hH'_pos := modMatchingPoly_pos_of_maxDegree_le_add_one H' hr hH'Δ
  have hrec := modMatchingPoly_eq_X_mul_induce_sub_sum_neighbors H v x₀
  have hinv_le : ∀ u ∈ H.neighborFinset v,
      1 / x₀ ≤ modMatchingPoly (H.induce {w : W | w ≠ v ∧ w ≠ u}) x₀ / modMatchingPoly H' x₀ := by
    intro u hu; let u' : {w : W | w ≠ v} := ⟨u, ((H.mem_neighborFinset v u).mp hu).ne.symm⟩
    have hrec' := modMatchingPoly_eq_X_mul_induce_sub_sum_neighbors H' u' x₀
    have hsum_nn : 0 ≤ 2 * ∑ z ∈ H'.neighborFinset u',
        modMatchingPoly (H'.induce {w : {w : W | w ≠ v} | w ≠ u' ∧ w ≠ z}) x₀ :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun z _ ↦
        (modMatchingPoly_pos_of_maxDegree_le_add_one _ hr
          ((maxDegree_induce_le H' (fun w ↦ w ≠ u' ∧ w ≠ z)).trans hH'Δ)).le)
    let hiso : H'.induce {y : {w : W | w ≠ v} | y ≠ u'} ≃g H.induce {w : W | w ≠ v ∧ w ≠ u} :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩,
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val h)⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    have hH'_le : modMatchingPoly H' x₀ ≤
        x₀ * modMatchingPoly (H.induce {w : W | w ≠ v ∧ w ≠ u}) x₀ := by
      rw [← modMatchingPoly_eq_of_iso hiso x₀]; linarith
    rw [div_le_div_iff₀ hx₀_pos hH'_pos, one_mul, mul_comm]; exact hH'_le
  have hsum_ge : (H.degree v : ℝ) / x₀ ≤ ∑ u ∈ H.neighborFinset v,
      modMatchingPoly (H.induce {w : W | w ≠ v ∧ w ≠ u}) x₀ / modMatchingPoly H' x₀ := by
    rw [show (H.degree v : ℝ) / x₀ = ∑ _u ∈ H.neighborFinset v, (1 / x₀) by
      rw [Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one_div]]
    exact Finset.sum_le_sum hinv_le
  have hdiv_eq : modMatchingPoly H x₀ / modMatchingPoly H' x₀ = x₀ - 2 * ∑ u ∈ H.neighborFinset v,
      modMatchingPoly (H.induce {w : W | w ≠ v ∧ w ≠ u}) x₀ / modMatchingPoly H' x₀ := by
    rw [hrec, sub_div, mul_div_cancel_right₀ _ hH'_pos.ne', mul_div_assoc, Finset.sum_div]
  change modMatchingPoly H x₀ / modMatchingPoly H' x₀ ≤ x₀ - 2 * (H.degree v : ℝ) / x₀
  rw [hdiv_eq, mul_div_assoc]; linarith

private lemma modMatchingPoly_div_induce_sdiff_le_rhoReg_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r) (hreg : G.IsRegularOfDegree r)
    {S : Finset V} (hS : S.Nonempty) : modMatchingPoly G ((r : ℝ) + 1) /
      modMatchingPoly (G.induce {w : V | w ∉ S}) ((r : ℝ) + 1) ≤ (rhoReg r) ^ S.card := by
  let x₀ : ℝ := (r : ℝ) + 1; let L : List V := S.toList
  have hL_nodup := Finset.nodup_toList S; have hL_toFinset := Finset.toList_toFinset S
  let ℓ : ℕ := L.length
  have hℓ_eq : ℓ = S.card := by rw [← hL_toFinset, List.toFinset_card_of_nodup hL_nodup]
  have hℓ_pos : 0 < ℓ := hℓ_eq ▸ Finset.card_pos.mpr hS
  let T : ℕ → Finset V := fun k ↦ (L.take k).toFinset
  have hv_notMem : ∀ i : Fin ℓ, L[i.1] ∉ T i.1 := fun i h ↦ by
    rw [List.mem_toFinset] at h; obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp h
    have hj_lt : j < i.1 := by
      rw [List.length_take] at hj; exact lt_of_lt_of_le hj (min_le_left _ _)
    rw [List.getElem_take] at hEq
    exact (Nat.ne_of_lt hj_lt) (hL_nodup.getElem_inj_iff.mp (by simpa using hEq))
  let f : ℕ → ℝ := fun k ↦ modMatchingPoly (G.induce {w : V | w ∉ T k}) x₀
  have hΔ : G.maxDegree ≤ r := G.maxDegree_le_of_forall_degree_le r fun v ↦ (hreg.degree_eq v).le
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ modMatchingPoly_pos_of_maxDegree_le_add_one _ hr
    ((maxDegree_induce_le G (fun w ↦ w ∉ T k)).trans hΔ)
  have hf0 : f 0 = modMatchingPoly G x₀ := by
    have hT0 : T 0 = ∅ := by simp [T]
    dsimp only [f]; rw [hT0]; exact modMatchingPoly_eq_of_iso (induceSdiffEmptyIso G) x₀
  have hfℓ : f ℓ = modMatchingPoly (G.induce {w : V | w ∉ S}) x₀ := by
    have hTℓ : T ℓ = S := by dsimp only [T, ℓ]; rw [List.take_length, hL_toFinset]
    dsimp only [f]; rw [hTℓ]
  let d : Fin ℓ → ℕ := fun i ↦ (G.induce {w : V | w ∉ T i.1}).degree ⟨L[i.1], hv_notMem i⟩
  have hstep : ∀ i : Fin ℓ, f i.1 / f (i.1 + 1) ≤ x₀ - 2 * (d i : ℝ) / x₀ := fun i ↦ by
    have hTsucc : T (i.1 + 1) = insert L[i.1] (T i.1) := by
      ext w; simp only [T, List.take_add_one, List.getElem?_eq_getElem i.2, Option.toList_some,
        List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
    have hiso : (G.induce {w : V | w ∉ T i.1}).induce
        {u : {w : V | w ∉ T i.1} | u ≠ ⟨L[i.1], hv_notMem i⟩} ≃g
        G.induce {w : V | w ∉ T (i.1 + 1)} := by
      rw [hTsucc]; exact induceSdiffInsertIso G (T i.1) (hv_notMem i)
    have hρ := rho_induce_le (G.induce {w : V | w ∉ T i.1}) hr
      ((maxDegree_induce_le G (fun w ↦ w ∉ T i.1)).trans hΔ) ⟨L[i.1], hv_notMem i⟩
    dsimp only [f, d]; rwa [← modMatchingPoly_eq_of_iso hiso x₀]
  let z : Fin ℓ → ℝ := fun i ↦ x₀ - 2 * (d i : ℝ) / x₀
  have hz_nn : ∀ i : Fin ℓ, 0 ≤ z i := fun i ↦
    (div_pos (hf_pos i.1) (hf_pos (i.1 + 1))).le.trans (hstep i)
  have hprod_le : modMatchingPoly G x₀ / modMatchingPoly (G.induce {w : V | w ∉ S}) x₀ ≤
      ∏ i : Fin ℓ, z i := by
    rw [← hf0, ← hfℓ, ← prod_range_div_real f hf_pos ℓ,
      ← Fin.prod_univ_eq_prod_range (fun k ↦ f k / f (k + 1)) ℓ]
    exact Finset.prod_le_prod₀ (fun (i : Fin ℓ) _ ↦ (div_pos (hf_pos i.1) (hf_pos (i.1 + 1))).le)
      fun (i : Fin ℓ) _ ↦ hstep i
  have ham_gm : (∏ i : Fin ℓ, z i ^ (ℓ : ℝ)⁻¹) ≤ ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * z i :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (ℓ : ℝ)⁻¹) z
      (fun _ _ ↦ by positivity) (by simp [mul_inv_cancel₀ (by positivity : (ℓ : ℝ) ≠ 0)])
      (fun i _ ↦ hz_nn i)
  have hpow_le : ∏ i : Fin ℓ, z i ≤ (∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * z i) ^ ℓ := by
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hz_nn i) _) ham_gm ℓ
    have hprod_eq : (∏ i : Fin ℓ, z i ^ (ℓ : ℝ)⁻¹) ^ ℓ = ∏ i : Fin ℓ, z i := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast _ ℓ, ← Real.rpow_mul (hz_nn i),
        inv_mul_cancel₀ (by positivity : (ℓ : ℝ) ≠ 0), Real.rpow_one]
    rwa [hprod_eq] at hpow
  let a : Fin ℓ → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin ℓ ↦ j < i ∧ G.Adj L[j.1] L[i.1]).card
  let b : Fin ℓ → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin ℓ ↦ j < i ∧ G.Adj L[j.1] L[i.1]).card
  have ha_sum_eq_b : ∑ i : Fin ℓ, a i = ∑ j : Fin ℓ, b j := by
    simp only [a, b, Finset.card_filter]; exact Finset.sum_comm
  have ha_add_d : ∀ i : Fin ℓ, d i + a i = r := fun i ↦ by
    have hd_eq : d i = ((G.neighborFinset L[i.1]).filter (· ∉ T i.1)).card := by
      dsimp only [d]; rw [← card_neighborFinset_eq_degree]
      exact Finset.card_bij (fun u _ ↦ u.1)
        (fun u hu ↦ Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
          (((G.induce _).mem_neighborFinset _ _).mp hu), u.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2⟩,
          ((G.induce _).mem_neighborFinset _ _).mpr
            ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hw).1), rfl⟩)
    have ha_eq_filt : a i = ((G.neighborFinset L[i.1]).filter (· ∈ T i.1)).card :=
      Finset.card_bij (fun j _ ↦ L[j.1]) (fun j hj ↦ by
        obtain ⟨_, hji, hadj⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, ?_⟩
        dsimp only [T]; rw [List.mem_toFinset, List.mem_iff_getElem]
        exact ⟨j.1, by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hji, j.2⟩, by simp⟩)
        (fun _ _ _ _ hEq ↦ Fin.ext (hL_nodup.getElem_inj_iff.mp hEq)) fun w hw ↦ by
          obtain ⟨hwN, hwT⟩ := Finset.mem_filter.mp hw
          dsimp only [T] at hwT; rw [List.mem_toFinset, List.mem_iff_getElem] at hwT
          obtain ⟨j, hj, hwEq⟩ := hwT
          have hj_lt : j < i.1 := by rw [List.length_take] at hj; exact (Nat.lt_min.mp hj).1
          rw [List.getElem_take] at hwEq
          exact ⟨⟨j, hj_lt.trans i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt,
            (hwEq ▸ (G.mem_neighborFinset _ _).mp hwN).symm⟩, hwEq⟩
    rw [hd_eq, ha_eq_filt, add_comm, Finset.card_filter_add_card_filter_not,
      G.card_neighborFinset_eq_degree L[i.1], hreg.degree_eq]
  have hab_le : ∀ i : Fin ℓ, a i + b i ≤ r := fun i ↦ by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin ℓ ↦ j < i ∧ G.Adj L[j.1] L[i.1])
        (Finset.univ.filter fun j : Fin ℓ ↦ i < j ∧ G.Adj L[i.1] L[j.1]) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    calc a i + b i
        = ((Finset.univ.filter fun j : Fin ℓ ↦ j < i ∧ G.Adj L[j.1] L[i.1]) ∪
            (Finset.univ.filter fun j : Fin ℓ ↦ i < j ∧ G.Adj L[i.1] L[j.1])).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (G.neighborFinset L[i.1]).card := Finset.card_le_card_of_injOn (fun j ↦ L[j.1])
          (fun j hj ↦ by
            simp only [Finset.coe_union, Finset.coe_filter, Set.mem_union, Set.mem_ofPred_eq,
              Finset.mem_univ, true_and] at hj
            rw [Finset.mem_coe, G.mem_neighborFinset]
            exact hj.elim (fun ⟨_, h⟩ ↦ h.symm) (fun ⟨_, h⟩ ↦ h))
          (fun _ _ _ _ hEq ↦ Fin.ext (hL_nodup.getElem_inj_iff.mp hEq))
      _ = r := by rw [G.card_neighborFinset_eq_degree L[i.1], hreg.degree_eq]
  have hdeg_sum_real : (r : ℝ) * (ℓ : ℝ) / 2 ≤ ∑ i : Fin ℓ, (d i : ℝ) := by
    have hsum1 : ∑ i : Fin ℓ, (d i + a i) = r * ℓ := by
      simp_rw [ha_add_d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_comm]
    have hsum2 : ∑ i : Fin ℓ, (a i + b i) ≤ r * ℓ := (Finset.sum_le_sum fun i _ ↦ hab_le i).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])
    rw [Finset.sum_add_distrib] at hsum1 hsum2
    have hcast : ((r * ℓ : ℕ) : ℝ) ≤ ((2 * ∑ i : Fin ℓ, d i : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r * ℓ ≤ 2 * ∑ i : Fin ℓ, d i)
    push_cast at hcast; linarith
  have harith_le : ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * z i ≤ rhoReg r := by
    have hℓne : (ℓ : ℝ) ≠ 0 := by positivity
    have hx₀ne : x₀ ≠ 0 := by positivity
    have hsum_z : ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * z i =
        x₀ - 2 / ((ℓ : ℝ) * x₀) * ∑ i : Fin ℓ, (d i : ℝ) := by
      calc ∑ i : Fin ℓ, (ℓ : ℝ)⁻¹ * (x₀ - 2 * (d i : ℝ) / x₀)
          = (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, (x₀ - 2 * (d i : ℝ) / x₀) := by rw [← Finset.mul_sum]
        _ = (ℓ : ℝ)⁻¹ * (ℓ * x₀ - 2 / x₀ * ∑ i : Fin ℓ, (d i : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = x₀ - 2 / ((ℓ : ℝ) * x₀) * ∑ i : Fin ℓ, (d i : ℝ) := by field_simp [hℓne, hx₀ne]
    rw [hsum_z, rhoReg_def]
    have hmul := mul_le_mul_of_nonneg_left hdeg_sum_real (by positivity : 0 ≤ 2 / ((ℓ : ℝ) * x₀))
    have hsimp : 2 / ((ℓ : ℝ) * x₀) * ((r : ℝ) * (ℓ : ℝ) / 2) = (r : ℝ) / x₀ := by
      field_simp [hℓne, hx₀ne]
    linarith
  have hfinal := hprod_le.trans (hpow_le.trans (pow_le_pow_left₀
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (hz_nn i)) harith_le ℓ))
  rwa [← hℓ_eq]

/-- **Cycle-loss bound**: for an `r`-regular graph `G` with `r ≥ 3`,
`ln F(G) ≤ ln M_G(r + 1) - 2 ∑_{C ∈ C(G)} ρ_r^{-|C|}`. -/
theorem log_spanningForestCount_le_log_modMatchingPoly_sub_sum_cycles {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 3 ≤ r)
    (hreg : G.IsRegularOfDegree r) :
    Real.log (spanningForestCount G : ℝ) ≤
      Real.log (modMatchingPoly G ((r : ℝ) + 1)) -
        2 * ∑ C ∈ G.allSimpleCycles, ((rhoReg r) ^ C.length)⁻¹ := by
  classical
  let x₀ : ℝ := (r : ℝ) + 1
  have hΔ : G.maxDegree ≤ r := G.maxDegree_le_of_forall_degree_le r fun v ↦ (hreg.degree_eq v).le
  have hpos_Icc := cycleMatchingPoly_pos_on_Icc G hr le_rfl hΔ
  have hcont_G : Continuous (fun t ↦ cycleMatchingPoly G x₀ t) := by
    have heq : (fun t ↦ cycleMatchingPoly G x₀ t) = fun t ↦ (cycleMatchingPolyX G x₀).eval t :=
      funext fun t ↦ cycleMatchingPoly_eq_eval G x₀ t
    rw [heq]; exact (cycleMatchingPolyX G x₀).continuous
  have hcont_C : ∀ C ∈ G.allSimpleCycles,
      Continuous (fun t ↦ cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C})
        x₀ t) :=
    fun C _ ↦ by
      have heq : (fun t ↦ cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C})
            x₀ t) =
          fun t ↦ (cycleMatchingPolyX (G.induce {w : V | w ∉ simpleCycleVertexFinset C})
            x₀).eval t :=
        funext fun t ↦
          cycleMatchingPoly_eq_eval (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x₀ t
      rw [heq]; exact (cycleMatchingPolyX (G.induce {w : V | w ∉ simpleCycleVertexFinset C})
        x₀).continuous
  let f' : ℝ → ℝ := fun t ↦ (-2 * ∑ C ∈ G.allSimpleCycles,
    cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x₀ t) /
      cycleMatchingPoly G x₀ t
  have hf'_int : IntervalIntegrable f' MeasureTheory.volume 0 1 :=
    (ContinuousOn.div (continuous_const.mul (continuous_finsetSum _ fun C hC ↦
      hcont_C C hC)).continuousOn hcont_G.continuousOn
        fun t ht ↦ (hpos_Icc t ht).ne').intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
    (hasDerivAt_cycleMatchingPoly_t G x₀ t).log
      (hpos_Icc t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).ne') hf'_int
  rw [cycleMatchingPoly_add_one_one_eq_spanningForestCount G hreg,
    cycleMatchingPoly_eval_zero_eq_modMatchingPoly] at hFTC
  let ratio : SimpleCycle G → ℝ → ℝ := fun C t ↦
    cycleMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x₀ t /
      cycleMatchingPoly G x₀ t
  have hratio_int : ∀ C ∈ G.allSimpleCycles,
      IntervalIntegrable (ratio C) MeasureTheory.volume 0 1 := fun C hC ↦
    ((hcont_C C hC).continuousOn.div hcont_G.continuousOn
      fun t ht ↦ (hpos_Icc t ht).ne').intervalIntegrable_of_Icc zero_le_one
  have hf'_eq : f' = fun t ↦ -2 * ∑ C ∈ G.allSimpleCycles, ratio C t := by
    ext t; dsimp only [f', ratio]; rw [← Finset.sum_div, mul_div_assoc]
  have hint_eq : Real.log (modMatchingPoly G x₀) - Real.log (spanningForestCount G : ℝ) =
      2 * ∑ C ∈ G.allSimpleCycles, ∫ t in (0 : ℝ)..1, ratio C t := by
    have hneg := congrArg Neg.neg hFTC; change -(∫ t in (0 : ℝ)..1, f' t) = _ at hneg
    rw [neg_sub, hf'_eq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum hratio_int] at hneg; linarith
  have hmono_C : ∀ C ∈ G.allSimpleCycles,
      ((rhoReg r) ^ C.length)⁻¹ ≤ ∫ t in (0 : ℝ)..1, ratio C t := fun C _ ↦ by
    have hmono := monotoneOn_cycleMatchingPoly_induce_sdiff_div G hr le_rfl hΔ
      (simpleCycleVertexFinset C)
    have hint_mono : ∫ _t in (0 : ℝ)..1, ratio C 0 ≤ ∫ t in (0 : ℝ)..1, ratio C t :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hratio_int C (mem_allSimpleCycles G C)) fun t ht ↦ hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_mono
    have h0_eq : ratio C 0 =
        modMatchingPoly (G.induce {w : V | w ∉ simpleCycleVertexFinset C}) x₀ /
          modMatchingPoly G x₀ := by
      dsimp only [ratio]; rw [cycleMatchingPoly_eval_zero_eq_modMatchingPoly,
        cycleMatchingPoly_eval_zero_eq_modMatchingPoly]
    have hrho_le : ((rhoReg r) ^ C.length)⁻¹ ≤ ratio C 0 := by
      rw [h0_eq, ← card_simpleCycleVertexFinset C]
      have hinv := inv_anti₀ (div_pos (modMatchingPoly_pos_of_maxDegree_le_add_one G hr hΔ)
        (modMatchingPoly_pos_of_maxDegree_le_add_one _ hr
          ((maxDegree_induce_le G (fun w ↦ w ∉ simpleCycleVertexFinset C)).trans hΔ)))
        (modMatchingPoly_div_induce_sdiff_le_rhoReg_pow G hr hreg
          (simpleCycleVertexFinset_nonempty C))
      rwa [inv_div] at hinv
    exact hrho_le.trans hint_mono
  have hsum_le : ∑ C ∈ G.allSimpleCycles, ((rhoReg r) ^ C.length)⁻¹ ≤
      ∑ C ∈ G.allSimpleCycles, ∫ t in (0 : ℝ)..1, ratio C t := Finset.sum_le_sum hmono_C
  linarith

end CycleLoss

/-! ### 3. Concrete Witnesses on `K_4` (`Fin 4`) -/

section Witnesses

private lemma walk_length_three_adj {V : Type*} {H : SimpleGraph V} {a b : V}
    (p : H.Walk a b) (hp : p.length = 3) : ∃ u w : V, H.Adj a u ∧ H.Adj u w ∧ H.Adj w b := by
  match p, hp with | .cons h₁ (.cons h₂ (.cons h₃ .nil)), _ => exact ⟨_, _, h₁, h₂, h₃⟩

private lemma isAcyclic_fromEdgeSet_iff_fin_four (S : Finset (Sym2 (Fin 4)))
    (hS : S ⊆ (⊤ : SimpleGraph (Fin 4)).edgeFinset) :
    (fromEdgeSet (S : Set (Sym2 (Fin 4)))).IsAcyclic ↔ S.card ≤ 3 ∧ ∀ a b c : Fin 4,
      a < b → b < c → ¬ (s(a, b) ∈ S ∧ s(a, c) ∈ S ∧ s(b, c) ∈ S) := by
  let H : SimpleGraph (Fin 4) := fromEdgeSet (S : Set (Sym2 (Fin 4)))
  have hH_edges : H.edgeFinset = S := by
    ext e; simp only [H, mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe,
      and_iff_left_iff_imp]
    exact fun he ↦ (⊤ : SimpleGraph (Fin 4)).not_isDiag_of_mem_edgeFinset (hS he)
  refine ⟨fun hacyc ↦ ⟨?_, fun a b c hab hbc ⟨h1, h2, h3⟩ ↦ ?_⟩, fun ⟨hcard, hno⟩ v c hc ↦ ?_⟩
  · have hle := hacyc.ncard_edgeSet_add_one_le_card
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset, hH_edges, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hle; omega
  · have hadj1 : H.Adj a b := ⟨h1, hab.ne⟩; have hadj2 : H.Adj b c := ⟨h3, hbc.ne⟩
    have hadj3 : H.Adj c a := ⟨by simpa [Sym2.eq_swap] using h2, (hab.trans hbc).ne'⟩
    let w : H.Walk a a := Walk.cons hadj1 (Walk.cons hadj2 (Walk.cons hadj3 Walk.nil))
    have hw : w.IsCycle := by
      rw [Walk.isCycle_def]
      exact ⟨⟨by simp [w, hab.ne, hbc.ne, (hab.trans hbc).ne, Ne.symm]⟩,
        by simp [w], by simp [w, hab.ne, hbc.ne, (hab.trans hbc).ne, Ne.symm]⟩
    exact hacyc w hw
  · have hlen := hc.three_le_length; rw [← Walk.length_edges] at hlen
    have hnd := List.toFinset_card_of_nodup hc.edges_nodup
    have hsub : c.edges.toFinset ⊆ S := fun e he ↦ by
      rw [← hH_edges, mem_edgeFinset]; exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)
    have hc3 := Finset.card_le_card hsub; have hcl : c.length = 3 := by
      rw [← Walk.length_edges, ← hnd]; omega
    obtain ⟨u, w, h₁, h₂, h₃⟩ := walk_length_three_adj c hcl
    have e₁ : s(v, u) ∈ S := h₁.1; have e₂ : s(u, w) ∈ S := h₂.1; have e₃ : s(w, v) ∈ S := h₃.1
    rcases lt_or_gt_of_ne h₁.ne with h1 | h1 <;> rcases lt_or_gt_of_ne h₂.ne with h2 | h2 <;>
      rcases lt_or_gt_of_ne h₃.ne with h3 | h3
    · exact absurd (h1.trans (h2.trans h3)) (lt_irrefl v)
    · exact hno v u w h1 h2 ⟨e₁, Sym2.eq_swap ▸ e₃, e₂⟩
    · exact hno w v u h3 h1 ⟨e₃, Sym2.eq_swap ▸ e₂, e₁⟩
    · exact hno v w u h3 h2 ⟨Sym2.eq_swap ▸ e₃, e₁, Sym2.eq_swap ▸ e₂⟩
    · exact hno u w v h2 h3 ⟨e₂, Sym2.eq_swap ▸ e₁, e₃⟩
    · exact hno u v w h1 h3 ⟨Sym2.eq_swap ▸ e₁, e₂, Sym2.eq_swap ▸ e₃⟩
    · exact hno w u v h2 h1 ⟨Sym2.eq_swap ▸ e₂, e₃, Sym2.eq_swap ▸ e₁⟩
    · exact absurd (h2.trans (h1.trans h3)) (lt_irrefl w)

/-- Concrete witness on `K_4` (`⊤ : SimpleGraph (Fin 4)`): `K_4` is `3`-regular, has `38`
spanning forests, satisfies `P_{K_4}(4, 1) = 38`, and is positive on `[0, 1]`. -/
theorem witness_cycleMatchingPoly_top_fin_four :
    let K4 : SimpleGraph (Fin 4) := ⊤
    K4.IsRegularOfDegree 3 ∧ spanningForestCount K4 = 38 ∧ cycleMatchingPoly K4 4 1 = 38 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < cycleMatchingPoly K4 4 t) := by
  classical
  intro K4
  have hreg : K4.IsRegularOfDegree 3 := fun v ↦ by fin_cases v <;> decide
  let good : Finset (Finset (Sym2 (Fin 4))) := K4.edgeFinset.powerset.filter fun S ↦
    S.card ≤ 3 ∧ ∀ a b c : Fin 4, a < b → b < c → ¬ (s(a, b) ∈ S ∧ s(a, c) ∈ S ∧ s(b, c) ∈ S)
  have hcount : spanningForestCount K4 = good.card := by
    rw [spanningForestCount_def, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun F ↦ ⟨F.edgeFinsetClassical, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr F.edgeFinsetClassical_subset_edgeFinset,
            (isAcyclic_fromEdgeSet_iff_fin_four F.edgeFinsetClassical
              F.edgeFinsetClassical_subset_edgeFinset).mp (by
              have hEq : fromEdgeSet (F.edgeFinsetClassical : Set (Sym2 (Fin 4))) =
                  F.toSimpleGraph := edgeSet_injective (by ext e; simp)
              exact hEq.symm ▸ F.isAcyclic)⟩⟩,
        invFun := fun S ↦
          { toSimpleGraph := fromEdgeSet (S.1 : Set (Sym2 (Fin 4))),
            le := fun _ _ huv ↦ mem_edgeFinset.mp
              (Finset.mem_powerset.mp (Finset.mem_filter.mp S.2).1 huv.1),
            isAcyclic := (isAcyclic_fromEdgeSet_iff_fin_four S.1
              (Finset.mem_powerset.mp (Finset.mem_filter.mp S.2).1)).mpr
              (Finset.mem_filter.mp S.2).2 },
        left_inv := fun F ↦ SpanningForest.ext (edgeSet_injective (by ext e; simp)),
        right_inv := fun S ↦ Subtype.ext (by
          rw [← Finset.coe_inj, SpanningForest.coe_edgeFinsetClassical, edgeSet_fromEdgeSet]
          ext e; simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
          exact fun he ↦ K4.not_isDiag_of_mem_edgeFinset
            (Finset.mem_powerset.mp (Finset.mem_filter.mp S.2).1 he)) }
  have h38 : spanningForestCount K4 = 38 := hcount.trans (by decide : good.card = 38)
  have hP4 : cycleMatchingPoly K4 4 1 = 38 := by
    have h := cycleMatchingPoly_add_one_one_eq_spanningForestCount K4 hreg
    norm_num [h38] at h ⊢; exact h
  have hΔ : K4.maxDegree ≤ 3 := K4.maxDegree_le_of_forall_degree_le 3 fun v ↦ (hreg.degree_eq v).le
  exact ⟨hreg, h38, hP4, fun t ht ↦ cycleMatchingPoly_pos_on_Icc K4 le_rfl (by norm_num) hΔ t ht⟩

/-- Concrete cycle-loss witness on `K_4` (`⊤ : SimpleGraph (Fin 4)`, `r = 3`):
`ln F(K_4) ≤ ln M_{K_4}(4) - 2 ∑_{C ∈ C(K_4)} ρ_3^{-|C|}`. -/
theorem witness_cycleLoss_top_fin_four :
    let K4 : SimpleGraph (Fin 4) := ⊤
    Real.log (spanningForestCount K4 : ℝ) ≤ Real.log (modMatchingPoly K4 4) -
      2 * ∑ C ∈ K4.allSimpleCycles, ((rhoReg 3) ^ C.length)⁻¹ := by
  intro K4; have hreg : K4.IsRegularOfDegree 3 := fun v ↦ by fin_cases v <;> decide
  simpa [show (3 : ℝ) + 1 = 4 by norm_num] using
    log_spanningForestCount_le_log_modMatchingPoly_sub_sum_cycles K4 le_rfl hreg

end Witnesses

end Papers.arxiv_2610_05722
