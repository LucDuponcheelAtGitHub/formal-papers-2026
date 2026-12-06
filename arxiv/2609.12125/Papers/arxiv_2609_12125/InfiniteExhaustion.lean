module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Curvature-Distortion Numbers of
   Graphs: Nonnegative Lin--Lu--Yau Curvature", arXiv:2609.12125,
   https://arxiv.org/abs/2609.12125. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12125.TreeFixedPoint

import PaperLib.Combinatorics.SimpleGraph.KonigRay
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Sequences

/-!
# Infinite-Tree Bounded Fixed Points and Finite Exhaustion

Formalizes Section 5.1 (Lemmas 5.1, 5.2, and 5.3) of Qing Xia, *Curvature-Distortion Numbers of
Graphs: Nonnegative Lin--Lu--Yau Curvature* (`arXiv:2609.12125`):

* Bounded normalized fixed points `IsBoundedNormFixedPoint` (`\mathcal F_b(T)`), supremum norm
  `weightSupNorm` (`‖x‖_∞`), and the induced-subtree edge injection `induceEdgeMap`.
* **Lemma 5.1**: weighted Lin–Lu–Yau curvature can only
  increase under restriction to a subtree, so admissibility is preserved and distortion does not
  increase (`llyDistortion (T.induce S) ≤ llyDistortion T`).
* **Lemma 5.2**: for a locally finite tree `T`,
  `DN_LLY(T) < ∞` if and only if `\mathcal F_b(T)` is nonempty, in which case
  `DN_LLY(T) = inf_{x ∈ \mathcal F_b(T)} ‖x‖_∞`.
* **Lemma 5.3**: for any exhaustion `U_n` of a locally finite
  infinite tree `T` by finite subtrees, `DN_LLY(T.induce (U n))` increases to `DN_LLY(T)`, and
  when `DN_LLY(T) < ∞`, a subsequence of the canonical weights `w_{T_n}^\star` converges
  pointwise on `E(T)` to a bounded normalized optimal fixed point of `F_T`.

## Source correspondence

Corresponds to Section 5.1 of the staged source paper (`arXiv:2609.12125`,
`arXiv:2609.12125`):

* `\label{lem:infinite-restriction}`, `\label{eq:restriction-curvature}`:
  `induced_subtree_weightedLinLuYau_ge`, `isAdmissibleWeight_induce_of_isAdmissibleWeight`,
  `weightDistortion_induce_le`, `llyDistortion_induce_le`.
* `\label{lem:infinite-fixed-criterion}`, `\label{eq:infinite-fixed-inf}`:
  `llyDistortion_lt_top_iff_nonempty_boundedNormFixedPoint`,
  `llyDistortion_eq_sInf_boundedNormFixedPoint`.
* `\label{lem:infinite-exhaustion}`, `\label{eq:finite-exhaustion-bounds}`:
  `tendsto_llyDistortion_exhaustion`,
  `exists_subseq_canonicalTreeWeight_tendsto_of_llyDistortion_lt_top`.

## Formalization Notes

None.
-/

public section

open Filter SimpleGraph Topology
open scoped BigOperators

namespace Papers.arxiv_2609_12125

/-! ### 0. Induced-Subgraph Local Finiteness and Infinite-Tree Edge Nonemptiness -/

section InducedAndInfiniteBasics

variable {V : Type*}

/-- Every induced subgraph of a locally finite simple graph is locally finite. -/
noncomputable scoped instance instLocallyFiniteInduce (G : SimpleGraph V) [G.LocallyFinite]
    (S : Set V) : (G.induce S).LocallyFinite := fun v ↦ by
  classical
  exact Set.Finite.fintype
    ((Set.toFinite (G.neighborSet v.1)).preimage Subtype.val_injective.injOn)

/-- Every infinite connected simple graph has at least one edge. -/
theorem nonempty_edgeSet_of_infinite {T : SimpleGraph V} (hT : T.Connected) [Infinite V] :
    Nonempty T.edgeSet := by
  obtain ⟨u⟩ := hT.nonempty
  obtain ⟨v, hne⟩ := exists_ne u
  obtain ⟨p⟩ := hT u v
  cases p with
  | nil => exact (hne rfl).elim
  | cons hadj _ => exact ⟨⟨s(u, _), hadj⟩⟩

end InducedAndInfiniteBasics

/-! ### 1. Bounded Normalized Fixed Points, Supremum Norm, and Subtree Maps -/

section InfiniteTreeDefs

variable {V : Type*}

/-- A vector `x : T.edgeSet → ℝ` lies in `\mathcal F_b(T)` if it is a bounded normalized fixed
point of `distortionMap T`. -/
def IsBoundedNormFixedPoint (T : SimpleGraph V) [T.LocallyFinite] (x : T.edgeSet → ℝ) : Prop :=
  IsDistortionFixedPoint T x ∧ BddAbove (Set.range x) ∧ IsNormalizedWeight T x

lemma isBoundedNormFixedPoint_def (T : SimpleGraph V) [T.LocallyFinite] (x : T.edgeSet → ℝ) :
    IsBoundedNormFixedPoint T x =
      (IsDistortionFixedPoint T x ∧ BddAbove (Set.range x) ∧ IsNormalizedWeight T x) := by rfl

@[simp, grind =] lemma isBoundedNormFixedPoint_iff (T : SimpleGraph V) [T.LocallyFinite]
    (x : T.edgeSet → ℝ) :
    IsBoundedNormFixedPoint T x ↔
      IsDistortionFixedPoint T x ∧ BddAbove (Set.range x) ∧ IsNormalizedWeight T x := Iff.rfl

lemma IsBoundedNormFixedPoint.fixedPoint {T : SimpleGraph V} [T.LocallyFinite]
    {x : T.edgeSet → ℝ} (hx : IsBoundedNormFixedPoint T x) : IsDistortionFixedPoint T x :=
  ((isBoundedNormFixedPoint_iff T x).1 hx).1

lemma IsBoundedNormFixedPoint.bddAbove {T : SimpleGraph V} [T.LocallyFinite]
    {x : T.edgeSet → ℝ} (hx : IsBoundedNormFixedPoint T x) : BddAbove (Set.range x) :=
  ((isBoundedNormFixedPoint_iff T x).1 hx).2.1

lemma IsBoundedNormFixedPoint.normalized {T : SimpleGraph V} [T.LocallyFinite]
    {x : T.edgeSet → ℝ} (hx : IsBoundedNormFixedPoint T x) : IsNormalizedWeight T x :=
  ((isBoundedNormFixedPoint_iff T x).1 hx).2.2

lemma IsBoundedNormFixedPoint.admissible {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsAcyclic) {x : T.edgeSet → ℝ} (hx : IsBoundedNormFixedPoint T x) :
    IsAdmissibleWeight T x :=
  (hx.fixedPoint.admissible_and_zero_on_nonPendant hT).1

/-- The supremum norm `‖x‖_∞ = sup_{e ∈ E(T)} x_e` of an edge weight `x : T.edgeSet → ℝ`. -/
noncomputable def weightSupNorm (T : SimpleGraph V) (x : T.edgeSet → ℝ) : ℝ :=
  sSup (Set.range x)

lemma weightSupNorm_def (T : SimpleGraph V) (x : T.edgeSet → ℝ) :
    weightSupNorm T x = sSup (Set.range x) := by rfl

/-- On a graph with at least one edge, the distortion of a bounded normalized weight equals its
supremum norm `‖x‖_∞`. -/
theorem weightDistortion_eq_weightSupNorm {T : SimpleGraph V} [Nonempty T.edgeSet]
    {x : T.edgeSet → ℝ} (hx : IsNormalizedWeight T x) (hb : BddAbove (Set.range x)) :
    weightDistortion T x = ((weightSupNorm T x : ℝ) : EReal) := by
  rw [weightSupNorm_def]
  exact weightDistortion_eq_sSup_of_normalized hx hb

/-- Canonical inclusion of the edge set of an induced subgraph `T.induce S` into `T.edgeSet`. -/
def induceEdgeMap (T : SimpleGraph V) (S : Set V) (e : (T.induce S).edgeSet) : T.edgeSet :=
  ⟨e.1.map Subtype.val, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v => exact hs⟩

lemma induceEdgeMap_def (T : SimpleGraph V) (S : Set V) (e : (T.induce S).edgeSet) :
    induceEdgeMap T S e =
      ⟨e.1.map Subtype.val, by
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ u v => exact hs⟩ := by rfl

@[simp, grind =] lemma induceEdgeMap_mk (T : SimpleGraph V) (S : Set V) {u v : S}
    (h : (T.induce S).Adj u v) :
    induceEdgeMap T S ⟨s(u, v), h⟩ = ⟨s(u.1, v.1), h⟩ := by
  rw [induceEdgeMap_def]
  exact Subtype.ext (Sym2.map_mk _ _ _)

theorem induceEdgeMap_injective (T : SimpleGraph V) (S : Set V) :
    Function.Injective (induceEdgeMap T S) := by
  intro e₁ e₂ he
  apply Subtype.ext
  exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val he)

/-- An exhaustion of a graph `T` by finite induced subtrees `U 0 ⊆ U 1 ⊆ ⋯`. -/
def IsTreeExhaustion (T : SimpleGraph V) (U : ℕ → Set V) : Prop :=
  (∀ n, (U n).Finite) ∧ (∀ n, (T.induce (U n)).IsTree) ∧ Monotone U ∧ ⋃ n, U n = Set.univ

lemma isTreeExhaustion_def (T : SimpleGraph V) (U : ℕ → Set V) :
    IsTreeExhaustion T U =
      ((∀ n, (U n).Finite) ∧ (∀ n, (T.induce (U n)).IsTree) ∧
        Monotone U ∧ ⋃ n, U n = Set.univ) := by rfl

@[simp, grind =] lemma isTreeExhaustion_iff (T : SimpleGraph V) (U : ℕ → Set V) :
    IsTreeExhaustion T U ↔
      (∀ n, (U n).Finite) ∧ (∀ n, (T.induce (U n)).IsTree) ∧
        Monotone U ∧ ⋃ n, U n = Set.univ := Iff.rfl

lemma IsTreeExhaustion.nonempty {T : SimpleGraph V} {U : ℕ → Set V}
    (hU : IsTreeExhaustion T U) (n : ℕ) : (U n).Nonempty :=
  have : Nonempty (U n) := ((isTreeExhaustion_iff T U).1 hU).2.1 n |>.connected.nonempty
  Set.nonempty_coe_sort.1 this

end InfiniteTreeDefs

/-! ### 2. Restriction to a Subtree (Lemma 5.1) -/

section SubtreeRestriction

variable {V : Type*}

private lemma edgeWeightFun_induce_of_adj {T : SimpleGraph V} {S : Set V}
    (w : T.edgeSet → ℝ) {u v : S} (huv : (T.induce S).Adj u v) :
    (T.induce S).edgeWeightFun (w ∘ induceEdgeMap T S) u v = T.edgeWeightFun w u.1 v.1 := by
  have huvT : T.Adj u.1 v.1 := huv
  rw [(T.induce S).edgeWeightFun_of_adj _ huv, T.edgeWeightFun_of_adj w huvT,
    Function.comp_apply, induceEdgeMap_mk]

private lemma edgeWeightedDegree_induce_le {T : SimpleGraph V} [T.LocallyFinite] {S : Set V}
    {w : T.edgeSet → ℝ} (hw : T.IsPosEdgeSetWeight w) (x : S) :
    (T.induce S).edgeWeightedDegree (w ∘ induceEdgeMap T S) x ≤
      T.edgeWeightedDegree w x.1 := by
  classical
  rw [edgeWeightedDegree_def, edgeWeightedDegree_def]
  have hsub : ((T.induce S).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      T.neighborFinset x.1 := by
    intro z hz
    rcases Finset.mem_map.1 hz with ⟨y, hy, rfl⟩
    rw [mem_neighborFinset] at hy ⊢
    exact hy
  calc ∑ y ∈ (T.induce S).neighborFinset x,
          (T.induce S).edgeWeightFun (w ∘ induceEdgeMap T S) x y
      = ∑ y ∈ (T.induce S).neighborFinset x, T.edgeWeightFun w x.1 y.1 :=
          Finset.sum_congr rfl fun y hy ↦
            edgeWeightFun_induce_of_adj w (((T.induce S).mem_neighborFinset x y).1 hy)
    _ = ∑ z ∈ ((T.induce S).neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩,
          T.edgeWeightFun w x.1 z :=
          (Finset.sum_map ((T.induce S).neighborFinset x)
            ⟨Subtype.val, Subtype.val_injective⟩ (T.edgeWeightFun w x.1)).symm
    _ ≤ ∑ z ∈ T.neighborFinset x.1, T.edgeWeightFun w x.1 z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ T.edgeWeightFun_nonneg hw x.1 z

/-- Restricting a positive edge weight `w` on a locally finite tree `T` to an induced subtree `S`
cannot decrease the weighted Lin–Lu–Yau curvature on any edge of `S`. -/
theorem induced_subtree_weightedLinLuYau_ge {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {S : Set V} (hS : (T.induce S).IsTree) {w : T.edgeSet → ℝ}
    (hw : T.IsPosEdgeSetWeight w) {u v : S} (huv : (T.induce S).Adj u v) :
    T.weightedLinLuYau w u.1 v.1 ≤ (T.induce S).weightedLinLuYau (w ∘ induceEdgeMap T S) u v := by
  set wS := w ∘ induceEdgeMap T S
  have hwS : (T.induce S).IsPosEdgeSetWeight wS :=
    ((T.induce S).isPosEdgeSetWeight_iff _).2 fun e ↦ hw.pos (induceEdgeMap T S e)
  have huvT : T.Adj u.1 v.1 := huv
  have htlT : T.IsTreeLikeEdge u.1 v.1 := T.isTreeLikeEdge_of_isAcyclic hT.isAcyclic huvT
  have htlS : (T.induce S).IsTreeLikeEdge u v :=
    (T.induce S).isTreeLikeEdge_of_isAcyclic hS.isAcyclic huv
  rw [T.weightedLinLuYau_of_isTreeLikeEdge hw htlT,
    (T.induce S).weightedLinLuYau_of_isTreeLikeEdge hwS htlS, edgeWeightFun_induce_of_adj w huv]
  have hdu_pos : 0 < (T.induce S).edgeWeightedDegree wS u :=
    (T.induce S).edgeWeightedDegree_pos_of_adj hwS huv
  have hdv_pos : 0 < (T.induce S).edgeWeightedDegree wS v :=
    (T.induce S).edgeWeightedDegree_pos_of_adj hwS huv.symm
  have hdu_le : (T.induce S).edgeWeightedDegree wS u ≤ T.edgeWeightedDegree w u.1 :=
    edgeWeightedDegree_induce_le hw u
  have hdv_le : (T.induce S).edgeWeightedDegree wS v ≤ T.edgeWeightedDegree w v.1 :=
    edgeWeightedDegree_induce_le hw v
  have hinv_u : (T.edgeWeightedDegree w u.1)⁻¹ ≤ ((T.induce S).edgeWeightedDegree wS u)⁻¹ :=
    inv_anti₀ hdu_pos hdu_le
  have hinv_v : (T.edgeWeightedDegree w v.1)⁻¹ ≤ ((T.induce S).edgeWeightedDegree wS v)⁻¹ :=
    inv_anti₀ hdv_pos hdv_le
  have hw_nonneg : 0 ≤ 2 * T.edgeWeightFun w u.1 v.1 :=
    mul_nonneg zero_le_two (T.edgeWeightFun_nonneg hw u.1 v.1)
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (add_le_add hinv_u hinv_v) hw_nonneg) 2

/-- Restricting an admissible weight on a locally finite tree `T` to an induced subtree `S`
produces an admissible weight on `T.induce S`. -/
theorem isAdmissibleWeight_induce_of_isAdmissibleWeight {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {S : Set V} (hS : (T.induce S).IsTree) {w : T.edgeSet → ℝ}
    (hw : IsAdmissibleWeight T w) :
    IsAdmissibleWeight (T.induce S) (w ∘ induceEdgeMap T S) := by
  rw [isAdmissibleWeight_iff]
  refine ⟨((T.induce S).isPosEdgeSetWeight_iff _).2 fun e ↦ hw.pos.pos (induceEdgeMap T S e),
    fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : (T.induce S).Adj u v := he
    rw [(T.induce S).edgeWeightedLinLuYau_mk _ huv]
    refine le_trans ?_ (induced_subtree_weightedLinLuYau_ge hT hS hw.pos huv)
    have hcurv := hw.curv_nonneg ⟨s(u.1, v.1), huv⟩
    rwa [T.edgeWeightedLinLuYau_mk w (show T.Adj u.1 v.1 from huv)] at hcurv

/-- Restricting a finite-distortion positive weight to an induced subgraph does not increase
its multiplicative distortion. -/
theorem weightDistortion_induce_le {T : SimpleGraph V} {S : Set V} {w : T.edgeSet → ℝ}
    (hw : T.IsPosEdgeSetWeight w) (hfin : weightDistortion T w < ⊤) :
    weightDistortion (T.induce S) (w ∘ induceEdgeMap T S) ≤ weightDistortion T w := by
  by_cases hneS : Nonempty (T.induce S).edgeSet
  · have : Nonempty (T.induce S).edgeSet := hneS
    obtain ⟨e₀⟩ := hneS
    have : Nonempty T.edgeSet := ⟨induceEdgeMap T S e₀⟩
    obtain ⟨hb, hinf⟩ := weightDistortion_lt_top_iff.1 hfin
    have hbb : BddBelow (Set.range w) := ⟨0, by rintro _ ⟨e, rfl⟩; exact hw.nonneg e⟩
    rw [weightDistortion_of_bddAbove_pos_sInf hb hinf]
    refine weightDistortion_le_of_bounds hinf fun e ↦ ?_
    exact ⟨csInf_le hbb ⟨induceEdgeMap T S e, rfl⟩, le_csSup hb ⟨induceEdgeMap T S e, rfl⟩⟩
  · rw [weightDistortion_of_isEmpty (not_nonempty_iff.1 hneS)]
    exact one_le_weightDistortion hw

/-- For any induced subtree `S` of a locally finite tree `T`, `DN_LLY(T.induce S) ≤ DN_LLY(T)`. -/
theorem llyDistortion_induce_le {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {S : Set V} (hS : (T.induce S).IsTree) :
    llyDistortion (T.induce S) ≤ llyDistortion T := by
  by_cases hneS : Nonempty (T.induce S).edgeSet
  · have : Nonempty T.edgeSet := ⟨induceEdgeMap T S hneS.some⟩
    rw [llyDistortion_of_nonempty (G := T)]
    refine le_sInf ?_
    rintro d ⟨w, hw, rfl⟩
    by_cases hfin : weightDistortion T w < ⊤
    · exact (llyDistortion_le_of_admissible
        (isAdmissibleWeight_induce_of_isAdmissibleWeight hT hS hw)).trans
        (weightDistortion_induce_le hw.pos hfin)
    · exact le_of_le_of_eq le_top (top_unique (not_lt.1 hfin)).symm
  · rw [llyDistortion_of_isEmpty (not_nonempty_iff.1 hneS)]
    exact one_le_llyDistortion T

end SubtreeRestriction

/-! ### 3. Bounded Fixed-Point Criterion (Lemma 5.2) -/

section BoundedFixedPointCriterion

variable {V : Type*}

private lemma exists_boundedNormFixedPoint_le_of_admissible {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w : T.edgeSet → ℝ} (hw : IsAdmissibleWeight T w)
    (hfin : weightDistortion T w < ⊤) :
    ∃ x : T.edgeSet → ℝ,
      IsBoundedNormFixedPoint T x ∧ weightDistortion T x ≤ weightDistortion T w := by
  obtain ⟨c, hc, hynorm, hcdist⟩ := exists_normalized_smul hw.pos hfin
  set y : T.edgeSet → ℝ := c • w
  have hy_adm : IsAdmissibleWeight T y := hw.smul hc
  have hy_bdd : BddAbove (Set.range y) := by
    by_cases hne : Nonempty T.edgeSet
    · have : Nonempty T.edgeSet := hne
      exact (weightDistortion_lt_top_iff.1 (hcdist ▸ hfin)).1
    · rw [Set.range_eq_empty_iff.2 (not_nonempty_iff.1 hne)]; exact bddAbove_empty
  have hy_feas : IsDistortionFeasible T y :=
    (isDistortionFeasible_iff_admissible hT.isAcyclic (fun e ↦ hynorm.one_le e)).2 hy_adm
  obtain ⟨xStar, _, _, hxStar_fp, hxStar_bdd, hxStar_le, hxStar_norm_imp⟩ :=
    monotone_iteration_converges hy_feas hy_bdd
  have hxStar_norm : IsNormalizedWeight T xStar := hxStar_norm_imp hynorm
  have hxStar_bnfp : IsBoundedNormFixedPoint T xStar :=
    (isBoundedNormFixedPoint_iff T xStar).2 ⟨hxStar_fp, hxStar_bdd, hxStar_norm⟩
  refine ⟨xStar, hxStar_bnfp, ?_⟩
  by_cases hne : Nonempty T.edgeSet
  · have : Nonempty T.edgeSet := hne
    rw [weightDistortion_eq_weightSupNorm hxStar_norm hxStar_bdd,
      ← hcdist, weightDistortion_eq_weightSupNorm hynorm hy_bdd,
      weightSupNorm_def, weightSupNorm_def]
    have hsup_le : sSup (Set.range xStar) ≤ sSup (Set.range y) :=
      csSup_le (Set.range_nonempty xStar) (by
        rintro _ ⟨e, rfl⟩
        exact (hxStar_le e).trans (le_csSup hy_bdd ⟨e, rfl⟩))
    exact_mod_cast hsup_le
  · have hemp : IsEmpty T.edgeSet := not_nonempty_iff.1 hne
    rw [weightDistortion_of_isEmpty hemp, weightDistortion_of_isEmpty hemp]

/-- For a locally finite tree `T`, `DN_LLY(T) < ∞` if and only if `T` admits a bounded
normalized fixed point of `F_T`. -/
theorem llyDistortion_lt_top_iff_nonempty_boundedNormFixedPoint {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) :
    llyDistortion T < ⊤ ↔ ∃ x : T.edgeSet → ℝ, IsBoundedNormFixedPoint T x := by
  constructor
  · intro hfin
    obtain ⟨w, hw, hw_fin⟩ := llyDistortion_lt_top_iff.1 hfin
    obtain ⟨x, hx, _⟩ := exists_boundedNormFixedPoint_le_of_admissible hT hw hw_fin
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    have hadm : IsAdmissibleWeight T x := hx.admissible hT.isAcyclic
    by_cases hne : Nonempty T.edgeSet
    · have : Nonempty T.edgeSet := hne
      have hfin : weightDistortion T x < ⊤ := by
        rw [weightDistortion_eq_weightSupNorm hx.normalized hx.bddAbove]
        exact EReal.coe_lt_top _
      exact lt_of_le_of_lt (llyDistortion_le_of_admissible hadm) hfin
    · rw [llyDistortion_of_isEmpty (not_nonempty_iff.1 hne)]
      exact EReal.coe_lt_top 1

/-- When `E(T) ≠ ∅` and `DN_LLY(T) < ∞`, `DN_LLY(T) = inf_{x ∈ \mathcal F_b(T)} ‖x‖_∞`. -/
theorem llyDistortion_eq_sInf_boundedNormFixedPoint {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) [Nonempty T.edgeSet] (hfin : llyDistortion T < ⊤) :
    llyDistortion T =
      ((sInf {r : ℝ | ∃ x : T.edgeSet → ℝ,
        IsBoundedNormFixedPoint T x ∧ weightSupNorm T x = r} : ℝ) : EReal) := by
  let S : Set ℝ :=
    {r : ℝ | ∃ x : T.edgeSet → ℝ, IsBoundedNormFixedPoint T x ∧ weightSupNorm T x = r}
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := (llyDistortion_lt_top_iff_nonempty_boundedNormFixedPoint hT).1 hfin
    exact ⟨weightSupNorm T x, x, hx, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨1, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    obtain ⟨e₀⟩ := ‹Nonempty T.edgeSet›
    exact (hx.fixedPoint.one_le e₀).trans
      (le_csSup hx.bddAbove ⟨e₀, rfl⟩)
  refine le_antisymm ?_ ?_
  · have hbot : llyDistortion T ≠ ⊥ := by
      have h1 := one_le_llyDistortion T
      intro hbot_eq
      rw [hbot_eq] at h1
      exact not_le_of_gt (EReal.bot_lt_coe 1) h1
    have hcoe : llyDistortion T = ((llyDistortion T).toReal : EReal) :=
      (EReal.coe_toReal hfin.ne hbot).symm
    rw [hcoe]
    refine EReal.coe_le_coe_iff.2 (le_csInf hS_ne ?_)
    rintro r ⟨x, hx, rfl⟩
    have hle : llyDistortion T ≤ ((weightSupNorm T x : ℝ) : EReal) := by
      rw [← weightDistortion_eq_weightSupNorm hx.normalized hx.bddAbove]
      exact llyDistortion_le_of_admissible (hx.admissible hT.isAcyclic)
    rw [hcoe] at hle
    exact EReal.coe_le_coe_iff.1 hle
  · rw [le_llyDistortion_iff]
    intro w hw
    by_cases hw_fin : weightDistortion T w < ⊤
    · obtain ⟨x, hx, hdist_le⟩ := exists_boundedNormFixedPoint_le_of_admissible hT hw hw_fin
      have hle_sInf : sInf S ≤ weightSupNorm T x := csInf_le hS_bdd ⟨x, hx, rfl⟩
      have hdist_x : weightDistortion T x = ((weightSupNorm T x : ℝ) : EReal) :=
        weightDistortion_eq_weightSupNorm hx.normalized hx.bddAbove
      exact le_trans (EReal.coe_le_coe_iff.2 hle_sInf) (hdist_x ▸ hdist_le)
    · exact le_of_le_of_eq le_top (top_unique (not_lt.1 hw_fin)).symm

end BoundedFixedPointCriterion

/-! ### 4. Exhaustion by Finite Subtrees (Lemma 5.3) -/

section FiniteExhaustion

variable {V : Type*}

private lemma exists_forall_mem_exhaustion_of_finite {U : ℕ → Set V}
    (hmono : Monotone U) (huniv : ⋃ n, U n = Set.univ) (F : Finset V) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ F, z ∈ U n := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ _ hz ↦ (Finset.notMem_empty _ hz).elim⟩
  | @insert a s _ ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    have ha_univ : a ∈ ⋃ n, U n := by rw [huniv]; exact Set.mem_univ a
    obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.1 ha_univ
    refine ⟨max N₀ N₁, fun n hn z hz ↦ ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact hmono (le_trans (le_max_left N₀ N₁) hn) hN₀
    · exact hN₁ n (le_trans (le_max_right N₀ N₁) hn) z hzs

private lemma llyDistortion_exhaustion_monotone {T : SimpleGraph V} [T.LocallyFinite]
    {U : ℕ → Set V} (htree_U : ∀ n, (T.induce (U n)).IsTree) (hmono : Monotone U) :
    Monotone (fun n ↦ llyDistortion (T.induce (U n))) := by
  intro m n hmn
  dsimp only
  let S : Set (U n) := Subtype.val ⁻¹' U m
  let φ : T.induce (U m) ≃g (T.induce (U n)).induce S :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨⟨x.1, hmono hmn x.2⟩, x.2⟩
          invFun := fun y ↦ ⟨y.1.1, y.2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have hS_tree : ((T.induce (U n)).induce S).IsTree := (Iso.isTree_iff φ).1 (htree_U m)
  rw [llyDistortion_eq_of_iso φ]
  exact llyDistortion_induce_le (htree_U n) hS_tree

private lemma compLoad_induce_eq_of_neighborSet_subset {T : SimpleGraph V} [T.LocallyFinite]
    {S : Set V} {wS : (T.induce S).edgeSet → ℝ} {wT : T.edgeSet → ℝ}
    (hagree : ∀ eS : (T.induce S).edgeSet, wS eS = wT (induceEdgeMap T S eS))
    {u v : S} (huv : (T.induce S).Adj u v) (hsub : ∀ z ∈ T.neighborFinset u.1, z ∈ S) :
    compLoad (T.induce S) wS u v = compLoad T wT u.1 v.1 := by
  classical
  have huvT : T.Adj u.1 v.1 := huv
  rw [compLoad_eq_sum_erase _ wS huv, compLoad_eq_sum_erase _ wT huvT]
  have hmap : (((T.induce S).neighborFinset u).erase v).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (T.neighborFinset u.1).erase v.1 := by
    ext z
    simp only [Finset.mem_map, Finset.mem_erase, mem_neighborFinset,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, ⟨hyv, huy⟩, rfl⟩
      exact ⟨fun heq ↦ hyv (Subtype.ext heq), huy⟩
    · rintro ⟨hzv, huz⟩
      have hzS : z ∈ S := hsub z ((T.mem_neighborFinset u.1 z).2 huz)
      exact ⟨⟨z, hzS⟩, ⟨fun heq ↦ hzv (congrArg Subtype.val heq), huz⟩, rfl⟩
  calc ∑ y ∈ ((T.induce S).neighborFinset u).erase v, (T.induce S).edgeWeightFun wS u y
      = ∑ y ∈ ((T.induce S).neighborFinset u).erase v, T.edgeWeightFun wT u.1 y.1 := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have huy : (T.induce S).Adj u y :=
            ((T.induce S).mem_neighborFinset u y).1 (Finset.mem_of_mem_erase hy)
          have huyT : T.Adj u.1 y.1 := huy
          rw [(T.induce S).edgeWeightFun_of_adj wS huy, T.edgeWeightFun_of_adj wT huyT]
          exact hagree ⟨s(u, y), huy⟩
    _ = ∑ z ∈ (((T.induce S).neighborFinset u).erase v).map
          ⟨Subtype.val, Subtype.val_injective⟩, T.edgeWeightFun wT u.1 z :=
          (Finset.sum_map (((T.induce S).neighborFinset u).erase v)
            ⟨Subtype.val, Subtype.val_injective⟩ (T.edgeWeightFun wT u.1)).symm
    _ = ∑ z ∈ (T.neighborFinset u.1).erase v.1, T.edgeWeightFun wT u.1 z := by rw [hmap]

private lemma exhaustion_limit_of_iSup_lt_top {T : SimpleGraph V} [T.LocallyFinite] [Infinite V]
    (hT : T.IsTree) {U : ℕ → Set V} (hfin_U : ∀ n, (U n).Finite)
    (htree_U : ∀ n, (T.induce (U n)).IsTree) (hmono : Monotone U) (huniv : ⋃ n, U n = Set.univ)
    (hD_sup : (⨆ n, llyDistortion (T.induce (U n))) < ⊤) :
    ∃ (φ : ℕ → ℕ) (wInf : T.edgeSet → ℝ),
      StrictMono φ ∧ IsBoundedNormFixedPoint T wInf ∧
      weightDistortion T wInf = llyDistortion T ∧ IsOptimalWeight T wInf ∧
      llyDistortion T = ⨆ n, llyDistortion (T.induce (U n)) ∧
      ∀ e : T.edgeSet, ∃ N : ℕ,
        (∀ n ≥ N, ∃ e_n : (T.induce (U n)).edgeSet, induceEdgeMap T (U n) e_n = e) ∧
        Tendsto (fun k ↦
          @dite ℝ (∃ e_k, induceEdgeMap T (U (φ k)) e_k = e) (Classical.propDecidable _)
            (fun h ↦ let _ : Finite (U (φ k)) := (hfin_U (φ k)).to_subtype;
              canonicalTreeWeight (T.induce (U (φ k))) (htree_U (φ k)) h.choose)
            (fun _ ↦ 1)) atTop (nhds (wInf e)) := by
  classical
  set D_sup : EReal := ⨆ n, llyDistortion (T.induce (U n))
  have hD_ge_one : (1 : EReal) ≤ D_sup :=
    le_trans (one_le_llyDistortion (T.induce (U 0)))
      (le_iSup (fun n ↦ llyDistortion (T.induce (U n))) 0)
  have hD_bot : D_sup ≠ ⊥ := by
    intro hbot
    rw [hbot] at hD_ge_one
    exact not_le_of_gt (EReal.bot_lt_coe 1) hD_ge_one
  set D_inf : ℝ := D_sup.toReal
  have hD_eq : D_sup = (D_inf : EReal) := (EReal.coe_toReal hD_sup.ne hD_bot).symm
  have hD_inf_ge_one : 1 ≤ D_inf := by
    rw [hD_eq] at hD_ge_one
    exact EReal.coe_le_coe_iff.1 hD_ge_one
  let wExt : ℕ → T.edgeSet → ℝ := fun n e ↦
    @dite ℝ (∃ e_n, induceEdgeMap T (U n) e_n = e) (Classical.propDecidable _)
      (fun h ↦ let _ : Finite (U n) := (hfin_U n).to_subtype;
        canonicalTreeWeight (T.induce (U n)) (htree_U n) h.choose)
      (fun _ ↦ 1)
  have hwExt_mem : ∀ n e, wExt n e ∈ Set.Icc (1 : ℝ) D_inf := by
    intro n e
    by_cases h : ∃ e_n : (T.induce (U n)).edgeSet, induceEdgeMap T (U n) e_n = e
    · simp only [wExt, h, ↓reduceDIte]
      have : Finite (U n) := (hfin_U n).to_subtype
      have : Nonempty (T.induce (U n)).edgeSet := ⟨h.choose⟩
      have hge1 : 1 ≤ canonicalTreeWeight (T.induce (U n)) (htree_U n) h.choose :=
        one_le_canonicalTreeWeight (htree_U n) h.choose
      have hle_sup : canonicalTreeWeight (T.induce (U n)) (htree_U n) h.choose ≤
          sSup (Set.range (canonicalTreeWeight (T.induce (U n)) (htree_U n))) :=
        le_csSup (Set.finite_range _).bddAbove ⟨h.choose, rfl⟩
      have hle_D : ((sSup (Set.range (canonicalTreeWeight (T.induce (U n))
            (htree_U n))) : ℝ) : EReal) ≤ (D_inf : EReal) := by
        rw [← llyDistortion_eq_sSup_canonicalTreeWeight (htree_U n), ← hD_eq]
        exact le_iSup (fun m ↦ llyDistortion (T.induce (U m))) n
      exact ⟨hge1, hle_sup.trans (EReal.coe_le_coe_iff.1 hle_D)⟩
    · simp only [wExt, h, ↓reduceDIte]
      exact ⟨le_rfl, hD_inf_ge_one⟩
  have hcountV : Countable V :=
    hT.connected.countable_of_forall_countable_neighborSet fun v ↦
      (Set.toFinite (T.neighborSet v)).countable
  have hcountE : Countable T.edgeSet := Subtype.countable
  have hcompactIcc : CompactSpace (Set.Icc (1 : ℝ) D_inf) :=
    isCompact_iff_compactSpace.1 isCompact_Icc
  let xSeq : ℕ → T.edgeSet → Set.Icc (1 : ℝ) D_inf := fun n e ↦ ⟨wExt n e, hwExt_mem n e⟩
  obtain ⟨xLim, φ, hφ_mono, hφ_lim⟩ := SeqCompactSpace.tendsto_subseq xSeq
  let wInf : T.edgeSet → ℝ := fun e ↦ (xLim e).1
  have hwInf_mem : ∀ e, 1 ≤ wInf e ∧ wInf e ≤ D_inf := fun e ↦ (xLim e).2
  have hwExt_tendsto : ∀ e : T.edgeSet, Tendsto (fun k ↦ wExt (φ k) e) atTop (nhds (wInf e)) := by
    intro e
    have hcont : Continuous (fun f : T.edgeSet → Set.Icc (1 : ℝ) D_inf ↦ (f e).1) :=
      continuous_subtype_val.comp (continuous_apply e)
    exact (hcont.tendsto xLim).comp hφ_lim
  have hedge_tail : ∀ e : T.edgeSet, ∃ N : ℕ,
      ∀ n ≥ N, ∃ e_n : (T.induce (U n)).edgeSet, induceEdgeMap T (U n) e_n = e := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      obtain ⟨N, hN⟩ := exists_forall_mem_exhaustion_of_finite hmono huniv ({u, v} : Finset V)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hu : u ∈ U n := hN n hn u (Finset.mem_insert_self u {v})
      have hv : v ∈ U n := hN n hn v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      have huv : (T.induce (U n)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hs
      exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv⟩, induceEdgeMap_mk T (U n) huv⟩
  have hwExt_agree : ∀ n (e_n : (T.induce (U n)).edgeSet),
      (let _ : Finite (U n) := (hfin_U n).to_subtype;
        canonicalTreeWeight (T.induce (U n)) (htree_U n) e_n) =
        wExt n (induceEdgeMap T (U n) e_n) := by
    intro n e_n
    have hex : ∃ e', induceEdgeMap T (U n) e' = induceEdgeMap T (U n) e_n := ⟨e_n, rfl⟩
    simp only [wExt, hex, ↓reduceDIte]
    have heq : hex.choose = e_n := induceEdgeMap_injective T (U n) hex.choose_spec
    rw [heq]
  have hwInf_fp : IsDistortionFixedPoint T wInf := by
    refine (isDistortionFixedPoint_iff T wInf).2 ⟨fun e ↦ (hwInf_mem e).1, funext fun e ↦ ?_⟩
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := hs
      let F : Finset V := insert u (insert v (T.neighborFinset u ∪ T.neighborFinset v))
      obtain ⟨N, hN⟩ := exists_forall_mem_exhaustion_of_finite hmono huniv F
      have hev_eq : ∀ k ≥ N,
          wExt (φ k) ⟨s(u, v), huv⟩ = distortionMap T (wExt (φ k)) ⟨s(u, v), huv⟩ := by
        intro k hk
        have hnk : N ≤ φ k := le_trans hk (hφ_mono.id_le k)
        have hu : u ∈ U (φ k) := hN (φ k) hnk u (Finset.mem_insert_self _ _)
        have hv : v ∈ U (φ k) :=
          hN (φ k) hnk v (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hnu : ∀ z ∈ T.neighborFinset u, z ∈ U (φ k) := fun z hz ↦
          hN (φ k) hnk z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ hz)))
        have hnv : ∀ z ∈ T.neighborFinset v, z ∈ U (φ k) := fun z hz ↦
          hN (φ k) hnk z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ hz)))
        let u_k : U (φ k) := ⟨u, hu⟩
        let v_k : U (φ k) := ⟨v, hv⟩
        let T_k := T.induce (U (φ k))
        have huv_k : T_k.Adj u_k v_k := huv
        let e_k : T_k.edgeSet := ⟨s(u_k, v_k), huv_k⟩
        have : Finite (U (φ k)) := (hfin_U (φ k)).to_subtype
        let w_k := canonicalTreeWeight T_k (htree_U (φ k))
        have hfp_k := (isDistortionFixedPoint_canonicalTreeWeight (htree_U (φ k))).map_eq
        have hcomp_u : compLoad T_k w_k u_k v_k = compLoad T (wExt (φ k)) u v :=
          compLoad_induce_eq_of_neighborSet_subset (hwExt_agree (φ k)) huv_k hnu
        have hcomp_v : compLoad T_k w_k v_k u_k = compLoad T (wExt (φ k)) v u :=
          compLoad_induce_eq_of_neighborSet_subset (hwExt_agree (φ k)) huv_k.symm hnv
        calc wExt (φ k) ⟨s(u, v), huv⟩
            = w_k e_k := (hwExt_agree (φ k) e_k).symm
          _ = distortionMap T_k w_k e_k := (congrFun hfp_k e_k).symm
          _ = max 1 (Real.sqrt (compLoad T_k w_k u_k v_k * compLoad T_k w_k v_k u_k)) :=
                distortionMap_mk _ _ huv_k
          _ = distortionMap T (wExt (φ k)) ⟨s(u, v), huv⟩ := by
                rw [hcomp_u, hcomp_v, ← distortionMap_mk T (wExt (φ k)) huv]
      have hlim_load (a b : V) (hab : T.Adj a b) :
          Tendsto (fun k ↦ compLoad T (wExt (φ k)) a b) atTop (nhds (compLoad T wInf a b)) := by
        simp_rw [compLoad_eq_sum_erase T _ hab]
        refine tendsto_finsetSum _ fun z hz ↦ ?_
        have haz : T.Adj a z := (T.mem_neighborFinset a z).1 (Finset.mem_of_mem_erase hz)
        simp_rw [T.edgeWeightFun_of_adj _ haz]
        exact hwExt_tendsto ⟨s(a, z), haz⟩
      have hlim_F : Tendsto (fun k ↦ distortionMap T (wExt (φ k)) ⟨s(u, v), huv⟩) atTop
          (nhds (distortionMap T wInf ⟨s(u, v), huv⟩)) := by
        simp_rw [distortionMap_mk T _ huv]
        exact tendsto_const_nhds.max
          (((hlim_load u v huv).mul (hlim_load v u huv.symm)).sqrt)
      have hlim_lhs : Tendsto (fun k ↦ wExt (φ k) ⟨s(u, v), huv⟩) atTop
          (nhds (wInf ⟨s(u, v), huv⟩)) := hwExt_tendsto ⟨s(u, v), huv⟩
      have hev : (fun k ↦ wExt (φ k) ⟨s(u, v), huv⟩) =ᶠ[atTop]
          fun k ↦ distortionMap T (wExt (φ k)) ⟨s(u, v), huv⟩ :=
        eventually_atTop.2 ⟨N, hev_eq⟩
      exact tendsto_nhds_unique hlim_F (hlim_lhs.congr' hev)
  have hneT : Nonempty T.edgeSet := nonempty_edgeSet_of_infinite hT.connected
  have hwInf_pos : T.IsPosEdgeSetWeight wInf :=
    (T.isPosEdgeSetWeight_iff wInf).2 fun e ↦ lt_of_lt_of_le zero_lt_one (hwInf_mem e).1
  have hwInf_adm : IsAdmissibleWeight T wInf :=
    (hwInf_fp.admissible_and_zero_on_nonPendant hT.isAcyclic).1
  have hwInf_dist_le : weightDistortion T wInf ≤ (D_inf : EReal) := by
    simpa [div_one] using weightDistortion_le_of_bounds zero_lt_one hwInf_mem
  have hD_le_lly : D_sup ≤ llyDistortion T :=
    iSup_le fun n ↦ llyDistortion_induce_le hT (htree_U n)
  have hlly_eq_D : llyDistortion T = D_sup := by
    refine le_antisymm ?_ hD_le_lly
    rw [hD_eq]
    exact (llyDistortion_le_of_admissible hwInf_adm).trans hwInf_dist_le
  have hwInf_dist_eq : weightDistortion T wInf = (D_inf : EReal) :=
    le_antisymm hwInf_dist_le
      (by rw [← hD_eq, ← hlly_eq_D]; exact llyDistortion_le_of_admissible hwInf_adm)
  have hwInf_bdd : BddAbove (Set.range wInf) :=
    ⟨D_inf, by rintro _ ⟨e, rfl⟩; exact (hwInf_mem e).2⟩
  have hwInf_norm : IsNormalizedWeight T wInf := by
    refine (isNormalizedWeight_iff T wInf).2 ⟨hwInf_pos, fun _ ↦ ?_⟩
    have hfin_w : weightDistortion T wInf < ⊤ := hwInf_dist_eq ▸ EReal.coe_lt_top D_inf
    obtain ⟨_, hinf_pos⟩ := weightDistortion_lt_top_iff.1 hfin_w
    have hm_ge : 1 ≤ sInf (Set.range wInf) :=
      le_csInf (Set.range_nonempty wInf) (by rintro _ ⟨e, rfl⟩; exact (hwInf_mem e).1)
    have hM_le : sSup (Set.range wInf) ≤ D_inf :=
      csSup_le (Set.range_nonempty wInf) (by rintro _ ⟨e, rfl⟩; exact (hwInf_mem e).2)
    have hdiv_eq : sSup (Set.range wInf) / sInf (Set.range wInf) = D_inf := by
      rw [weightDistortion_of_bddAbove_pos_sInf hwInf_bdd hinf_pos] at hwInf_dist_eq
      exact EReal.coe_eq_coe_iff.1 hwInf_dist_eq
    have hD_inf_pos : 0 < D_inf := lt_of_lt_of_le zero_lt_one hD_inf_ge_one
    have hm_le : sInf (Set.range wInf) ≤ 1 := by
      have hmul : D_inf * sInf (Set.range wInf) ≤ D_inf * 1 := by
        calc D_inf * sInf (Set.range wInf)
            = sSup (Set.range wInf) / sInf (Set.range wInf) * sInf (Set.range wInf) := by
                rw [hdiv_eq]
          _ = sSup (Set.range wInf) := div_mul_cancel₀ _ hinf_pos.ne'
          _ ≤ D_inf * 1 := by simpa [mul_one] using hM_le
      exact le_of_mul_le_mul_left hmul hD_inf_pos
    exact le_antisymm hm_le hm_ge
  have hwInf_bnfp : IsBoundedNormFixedPoint T wInf :=
    (isBoundedNormFixedPoint_iff T wInf).2 ⟨hwInf_fp, hwInf_bdd, hwInf_norm⟩
  have hwInf_dist_lly : weightDistortion T wInf = llyDistortion T :=
    hwInf_dist_eq.trans (hD_eq.symm.trans hlly_eq_D.symm)
  have hwInf_opt : IsOptimalWeight T wInf :=
    (isOptimalWeight_iff T wInf).2 ⟨hwInf_adm, hwInf_dist_lly⟩
  refine ⟨φ, wInf, hφ_mono, hwInf_bnfp, hwInf_dist_lly, hwInf_opt, hlly_eq_D, fun e ↦ ?_⟩
  obtain ⟨N, hN⟩ := hedge_tail e
  exact ⟨N, hN, hwExt_tendsto e⟩

/-- For any exhaustion of a locally finite infinite tree `T` by finite subtrees `U n`,
`DN_LLY(T.induce (U n))` increases monotonically to `DN_LLY(T)`. -/
theorem tendsto_llyDistortion_exhaustion {T : SimpleGraph V} [T.LocallyFinite] [Infinite V]
    (hT : T.IsTree) {U : ℕ → Set V} (hfin_U : ∀ n, (U n).Finite)
    (htree_U : ∀ n, (T.induce (U n)).IsTree) (hmono : Monotone U) (huniv : ⋃ n, U n = Set.univ) :
    Monotone (fun n ↦ llyDistortion (T.induce (U n))) ∧
      Tendsto (fun n ↦ llyDistortion (T.induce (U n))) atTop (nhds (llyDistortion T)) := by
  have hmono_D : Monotone (fun n ↦ llyDistortion (T.induce (U n))) :=
    llyDistortion_exhaustion_monotone htree_U hmono
  have htend : Tendsto (fun n ↦ llyDistortion (T.induce (U n))) atTop
      (nhds (⨆ n, llyDistortion (T.induce (U n)))) := tendsto_atTop_iSup hmono_D
  have hsup_eq : (⨆ n, llyDistortion (T.induce (U n))) = llyDistortion T := by
    by_cases hlt : (⨆ n, llyDistortion (T.induce (U n))) < ⊤
    · obtain ⟨_, _, _, _, _, _, heq, _⟩ :=
        exhaustion_limit_of_iSup_lt_top hT hfin_U htree_U hmono huniv hlt
      exact heq.symm
    · have htop : (⨆ n, llyDistortion (T.induce (U n))) = ⊤ := top_unique (not_lt.1 hlt)
      have hle : (⨆ n, llyDistortion (T.induce (U n))) ≤ llyDistortion T :=
        iSup_le fun n ↦ llyDistortion_induce_le hT (htree_U n)
      rw [htop] at hle ⊢
      exact (top_unique hle).symm
  exact ⟨hmono_D, hsup_eq ▸ htend⟩

/-- If `DN_LLY(T) < ∞` on a locally finite infinite tree `T`, a subsequence of the canonical
weights `w_{T_n}^\star` of an exhaustion converges pointwise on `E(T)` to a bounded normalized
optimal fixed point of `F_T`. -/
theorem exists_subseq_canonicalTreeWeight_tendsto_of_llyDistortion_lt_top {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] (hT : T.IsTree) (hfin : llyDistortion T < ⊤)
    {U : ℕ → Set V} (hfin_U : ∀ n, (U n).Finite) (htree_U : ∀ n, (T.induce (U n)).IsTree)
    (hmono : Monotone U) (huniv : ⋃ n, U n = Set.univ) :
    ∃ (φ : ℕ → ℕ) (wInf : T.edgeSet → ℝ),
      StrictMono φ ∧ IsBoundedNormFixedPoint T wInf ∧
      weightDistortion T wInf = llyDistortion T ∧ IsOptimalWeight T wInf ∧
      ∀ e : T.edgeSet, ∃ N : ℕ,
        (∀ n ≥ N, ∃ e_n : (T.induce (U n)).edgeSet, induceEdgeMap T (U n) e_n = e) ∧
        Tendsto (fun k ↦
          @dite ℝ (∃ e_k, induceEdgeMap T (U (φ k)) e_k = e) (Classical.propDecidable _)
            (fun h ↦ let _ : Finite (U (φ k)) := (hfin_U (φ k)).to_subtype;
              canonicalTreeWeight (T.induce (U (φ k))) (htree_U (φ k)) h.choose)
            (fun _ ↦ 1)) atTop (nhds (wInf e)) := by
  have hD_sup : (⨆ n, llyDistortion (T.induce (U n))) < ⊤ :=
    lt_of_le_of_lt (iSup_le fun n ↦ llyDistortion_induce_le hT (htree_U n)) hfin
  obtain ⟨φ, wInf, hφ, hwInf, hdist, hopt, _, hconv⟩ :=
    exhaustion_limit_of_iSup_lt_top hT hfin_U htree_U hmono huniv hD_sup
  exact ⟨φ, wInf, hφ, hwInf, hdist, hopt, hconv⟩

end FiniteExhaustion

end Papers.arxiv_2609_12125
