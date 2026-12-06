module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2605_05388.Defs

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Combinatorics.Network.Decomposition

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Circulation Polytope Convexity, Krein--Milman, and Cycle Decompositions

Convexity and compactness of the circulation polytope `circPolytope S`, the Krein--Milman closure
identity, exact finite strictly-positive convex decomposition into normalized simple cycle flows
via `TauCeti.exists_pathCycleDecomposition` (with measure-level consequences), characterization of
extreme points as simple cycle flows (and dropping closure in Krein--Milman), and length-at-most-`2`
decomposition for symmetric/exchangeable laws (`Efron-Stein.tex`,
lines 196--205).

## Main declarations

* `Papers.arxiv_2605_05388.convex_circPolytope`,
  `Papers.arxiv_2605_05388.isCompact_circPolytope`,
  `Papers.arxiv_2605_05388.closure_convexHull_extremePoints_circPolytope`:
  convexity, compactness, and Krein--Milman closure identity for `circPolytope S`.
* `Papers.arxiv_2605_05388.exists_convex_cycle_decomp_of_mem_circPolytope`,
  `Papers.arxiv_2605_05388.exists_convex_cycle_measure_decomp_of_mem_circPolytope`,
  `Papers.arxiv_2605_05388.exists_convex_cycle_measure_decomp_of_map_fst_eq_map_snd`:
  exact finite strictly-positive convex decomposition into simple cycle flows and measures.
* `Papers.arxiv_2605_05388.extremePoints_circPolytope`,
  `Papers.arxiv_2605_05388.convexHull_extremePoints_circPolytope`:
  characterization of extreme points of `circPolytope S` as simple cycle flows and unclosed
  convex hull identity.
* `Papers.arxiv_2605_05388.exists_two_cycle_decomp_of_symmetric`,
  `Papers.arxiv_2605_05388.exists_two_cycle_measure_decomp_of_symmetric`:
  length-at-most-`2` convex decomposition for symmetric circulations and exchangeable probability
  measures (Remark 1).

## Source correspondence

* `Efron-Stein.tex`:
  - Proof of Theorem 5, Part 2 (line 196): circulation polytope,
    Krein--Milman characterization, and convex decomposition into simple cycle laws.
  - Remark 1 (lines 199--205): length-at-most-`2` decomposition for symmetric/exchangeable pairs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05388

open Finset MeasureTheory
open scoped BigOperators ENNReal

section CirculationPolytope

variable {S : Type*}

/-- The circulation polytope `circPolytope S` is convex. -/
theorem convex_circPolytope [Fintype S] : Convex ℝ (circPolytope S) := by
  intro p hp q hq a b ha hb hab
  rw [mem_circPolytope, isNormalizedCirculation_iff] at hp hq ⊢
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hp.1 e)) (mul_nonneg hb (hq.1 e)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.2.1, hq.2.1]
    linarith
  · intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.2.2 x, hq.2.2 x]

/-- The circulation polytope `circPolytope S` is compact in the product topology on
`S × S → ℝ`. -/
theorem isCompact_circPolytope [Fintype S] : IsCompact (circPolytope S) := by
  have hbox : IsCompact (Set.univ.pi fun _ : S × S ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : circPolytope S ⊆ Set.univ.pi fun _ : S × S ↦ Set.Icc (0 : ℝ) 1 := fun p hp e _ ↦ by
    rw [mem_circPolytope] at hp; exact ⟨hp.nonneg e, hp.le_one e⟩
  have hclosed : IsClosed (circPolytope S) := by
    have hset : circPolytope S = (⋂ e : S × S, {p : S × S → ℝ | 0 ≤ p e}) ∩
        {p : S × S → ℝ | ∑ e, p e = 1} ∩
        (⋂ x : S, {p : S × S → ℝ | ∑ y, p (x, y) = ∑ y, p (y, x)}) := by
      ext p; simp [mem_circPolytope, isNormalizedCirculation_iff, and_assoc]
    rw [hset]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) (by fun_prop)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Krein–Milman closure identity for the circulation polytope `circPolytope S`. -/
theorem closure_convexHull_extremePoints_circPolytope [Fintype S] :
    closure (convexHull ℝ ((circPolytope S).extremePoints ℝ)) = circPolytope S :=
  closure_convexHull_extremePoints isCompact_circPolytope convex_circPolytope

/-! #### Bridging `TauCeti.PathCycleDecomposition` to `SimpleCycle` -/

section TauCetiBridge

private abbrev CompleteQuiver (S : Type*) : S → S → Type := fun _ _ ↦ Unit

private noncomputable def toAssignment (p : S × S → ℝ) :
    TauCeti.Assignment (CompleteQuiver S) ℝ :=
  fun x y _ ↦ p (x, y)

private lemma toAssignment_nonneg {p : S × S → ℝ} (hp : ∀ e, 0 ≤ p e) : 0 ≤ toAssignment p :=
  fun x y _ ↦ hp (x, y)

private lemma isCirculation_toAssignment [Fintype S] {p : S × S → ℝ}
    (hp : IsNormalizedCirculation p) : TauCeti.IsCirculation (toAssignment p) := by
  rw [TauCeti.isCirculation_iff]
  intro v; rw [TauCeti.excessAt_def]; simp only [toAssignment, Fintype.sum_unique]
  rw [sub_eq_zero]; exact (hp.balance v).symm

private lemma arrowWalk_map_fst {s t : S} (w : TauCeti.ArrowWalk (CompleteQuiver S) s t) :
    w.arrows.map Sigma.fst = w.vertices.dropLast := by
  induction w with
  | nil => simp
  | @cons u v p e ih =>
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, ih, List.map_singleton]
    simp only [Quiver.Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    exact @Quiver.Path.dropLast_append_end_eq S ⟨CompleteQuiver S⟩ _ _ p

private lemma arrowWalk_arrows_getElem {s t : S}
    (w : TauCeti.ArrowWalk (CompleteQuiver S) s t)
    (k : ℕ) (hk : k < @Quiver.Path.length S ⟨CompleteQuiver S⟩ s t w) :
    w.arrows[k]'(by rw [TauCeti.ArrowWalk.length_arrows]; exact hk) =
      ⟨w.vertices[k]'(by rw [@Quiver.Path.vertices_length S ⟨CompleteQuiver S⟩]; omega),
       w.vertices[k + 1]'(by
          rw [@Quiver.Path.vertices_length S ⟨CompleteQuiver S⟩]; omega), ()⟩ := by
  have hk_arr : k < w.arrows.length := by rw [TauCeti.ArrowWalk.length_arrows]; exact hk
  have hfst : (w.arrows[k]'hk_arr).1 =
      w.vertices[k]'(by rw [@Quiver.Path.vertices_length S ⟨CompleteQuiver S⟩]; omega) := by
    have h1 : (w.arrows.map Sigma.fst)[k]'(by rw [List.length_map]; exact hk_arr) =
        w.vertices.dropLast[k]'(by
          rw [List.length_dropLast, @Quiver.Path.vertices_length S ⟨CompleteQuiver S⟩]; omega) := by
      simp_rw [arrowWalk_map_fst w]
    rw [List.getElem_map, List.getElem_dropLast] at h1
    exact h1
  have hsnd : (w.arrows[k]'hk_arr).2.1 =
      w.vertices[k + 1]'(by rw [@Quiver.Path.vertices_length S ⟨CompleteQuiver S⟩]; omega) := by
    have h2 : (w.arrows.map fun a ↦ a.2.1)[k]'(by rw [List.length_map]; exact hk_arr) =
        w.vertices.tail[k]'(by
          rw [List.length_tail, @Quiver.Path.vertices_length S ⟨CompleteQuiver S⟩]; omega) := by
      simp_rw [TauCeti.ArrowWalk.map_target_arrows w]
    rw [List.getElem_map, List.getElem_tail] at h2
    exact h2
  rcases ha_eq : w.arrows[k]'hk_arr with ⟨a1, a2, ⟨⟩⟩
  rw [ha_eq] at hfst hsnd
  dsimp only at hfst hsnd
  rw [hfst, hsnd]

private def cycleOfClosedWalk (wc : TauCeti.WeightedClosedWalk (CompleteQuiver S) ℝ)
    (hwc : wc.walk.IsCycle) : SimpleCycle S where
  verts := wc.walk.vertices.dropLast
  nonempty := by
    rw [← List.length_pos_iff_ne_nil, List.length_dropLast,
      @Quiver.Path.vertices_length S ⟨CompleteQuiver S⟩]
    have hpos := (TauCeti.ArrowWalk.isCycle_def wc.walk).1 hwc
    change 0 < @Quiver.Path.length S ⟨CompleteQuiver S⟩ _ _ wc.walk ∧ _ at hpos; omega
  nodup := by
    have htail_nodup := ((TauCeti.ArrowWalk.isCycle_def wc.walk).1 hwc).2
    have hdrop : wc.walk.vertices.dropLast ++ [wc.base] = wc.walk.vertices :=
      @Quiver.Path.dropLast_append_end_eq S ⟨CompleteQuiver S⟩ _ _ wc.walk
    have hhead : wc.walk.vertices = wc.base :: wc.walk.vertices.tail := by
      have hne := @Quiver.Path.vertices_ne_nil S ⟨CompleteQuiver S⟩ _ _ wc.walk
      have hhd := @Quiver.Path.vertices_head_eq S ⟨CompleteQuiver S⟩ _ _ wc.walk hne
      calc wc.walk.vertices
          = (@Quiver.Path.vertices S ⟨CompleteQuiver S⟩ _ _ wc.walk).head hne ::
              (@Quiver.Path.vertices S ⟨CompleteQuiver S⟩ _ _ wc.walk).tail :=
            (List.cons_head_tail hne).symm
        _ = wc.base :: wc.walk.vertices.tail := by rw [hhd]
    have hperm : (wc.base :: wc.walk.vertices.dropLast).Perm (wc.base :: wc.walk.vertices.tail) :=
      (List.perm_append_singleton wc.base wc.walk.vertices.dropLast).symm.trans (by
        conv_lhs => rw [hdrop, hhead])
    exact ((List.Perm.cons_inv hperm).nodup_iff).2 htail_nodup

private lemma cycleOfClosedWalk_len (wc : TauCeti.WeightedClosedWalk (CompleteQuiver S) ℝ)
    (hwc : wc.walk.IsCycle) :
    (cycleOfClosedWalk wc hwc).len = @Quiver.Path.length S ⟨CompleteQuiver S⟩ _ _ wc.walk := by
  rw [SimpleCycle.len_def]
  change (@Quiver.Path.vertices S ⟨CompleteQuiver S⟩ _ _ wc.walk).dropLast.length = _
  rw [List.length_dropLast, @Quiver.Path.vertices_length S ⟨CompleteQuiver S⟩]; omega

private lemma cycleOfClosedWalk_edge (wc : TauCeti.WeightedClosedWalk (CompleteQuiver S) ℝ)
    (hwc : wc.walk.IsCycle) (k : Fin (cycleOfClosedWalk wc hwc).len) :
    let a := wc.walk.arrows[k.val]'(by
      rw [TauCeti.ArrowWalk.length_arrows]
      change k.val < @Quiver.Path.length S ⟨CompleteQuiver S⟩ _ _ wc.walk
      rw [← cycleOfClosedWalk_len wc hwc]; exact k.isLt)
    ((cycleOfClosedWalk wc hwc).vertex k, (cycleOfClosedWalk wc hwc).nextVertex k) =
      (a.1, a.2.1) := by
  have hk_lt : k.val < @Quiver.Path.length S ⟨CompleteQuiver S⟩ _ _ wc.walk := by
    rw [← cycleOfClosedWalk_len wc hwc]; exact k.isLt
  have ha := arrowWalk_arrows_getElem wc.walk k.val hk_lt
  have hverts : (cycleOfClosedWalk wc hwc).verts = wc.walk.vertices.dropLast := rfl
  intro a
  have ha₁ : a.1 = wc.walk.vertices[k.val]'(by
      rw [@Quiver.Path.vertices_length S ⟨CompleteQuiver S⟩]; omega) := congrArg Sigma.fst ha
  have ha₂ : a.2.1 = wc.walk.vertices[k.val + 1]'(by
      rw [@Quiver.Path.vertices_length S ⟨CompleteQuiver S⟩]; omega) :=
    congrArg (fun z : Σ x y, CompleteQuiver S x y ↦ z.2.1) ha
  apply Prod.ext
  · rw [SimpleCycle.vertex_def, ha₁]; simp only [hverts]
    exact List.getElem_dropLast (by rw [← hverts, ← SimpleCycle.len_def]; exact k.isLt)
  · rw [SimpleCycle.nextVertex_def, ha₂]; simp only [hverts]
    have hmod : (k.val + 1) % (cycleOfClosedWalk wc hwc).len <
        wc.walk.vertices.dropLast.length := by
      rw [← hverts, ← SimpleCycle.len_def]; exact Nat.mod_lt _ (cycleOfClosedWalk wc hwc).len_pos
    rw [List.getElem_dropLast hmod]; simp only [cycleOfClosedWalk_len wc hwc]
    rcases Nat.lt_or_eq_of_le (Nat.add_one_le_iff.mpr hk_lt) with hlt | heq
    · simp only [Nat.mod_eq_of_lt hlt]
    · simp only [heq, Nat.mod_self, @Quiver.Path.getElem_vertices_zero S ⟨CompleteQuiver S⟩]
      have hl := @Quiver.Path.vertices_getLast S ⟨CompleteQuiver S⟩ _ _ wc.walk
        (@Quiver.Path.vertices_ne_nil S ⟨CompleteQuiver S⟩ _ _ wc.walk)
      rw [List.getLast_eq_getElem] at hl
      have hidx : wc.walk.vertices.length - 1 = k.val + 1 := by
        rw [@Quiver.Path.vertices_length S ⟨CompleteQuiver S⟩, ← heq]; omega
      simp_rw [hidx, heq] at hl; exact hl.symm

private lemma mem_arrows_iff_exists_cycleOfClosedWalk
    (wc : TauCeti.WeightedClosedWalk (CompleteQuiver S) ℝ) (hwc : wc.walk.IsCycle) (x y : S) :
    (⟨x, y, ()⟩ : Σ a b, CompleteQuiver S a b) ∈ wc.walk.arrows ↔
      ∃ k : Fin (cycleOfClosedWalk wc hwc).len,
        ((cycleOfClosedWalk wc hwc).vertex k, (cycleOfClosedWalk wc hwc).nextVertex k) =
          (x, y) := by
  constructor
  · intro ha
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.1 ha
    have hk' : k < (cycleOfClosedWalk wc hwc).len := by
      rw [cycleOfClosedWalk_len wc hwc]
      change k < wc.walk.length
      rw [← TauCeti.ArrowWalk.length_arrows wc.walk]; exact hk
    exact ⟨⟨k, hk'⟩, by rw [cycleOfClosedWalk_edge wc hwc ⟨k, hk'⟩, heq]⟩
  · rintro ⟨k, hk⟩
    have hk_arr : k.val < wc.walk.arrows.length := by
      rw [TauCeti.ArrowWalk.length_arrows]
      change k.val < @Quiver.Path.length S ⟨CompleteQuiver S⟩ _ _ wc.walk
      rw [← cycleOfClosedWalk_len wc hwc]; exact k.isLt
    have hedge := cycleOfClosedWalk_edge wc hwc k
    rw [hk] at hedge
    have ha_mem : wc.walk.arrows[k.val]'hk_arr ∈ wc.walk.arrows := List.getElem_mem _
    obtain ⟨a1, a2, ⟨⟩⟩ := wc.walk.arrows[k.val]'hk_arr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hedge
    exact ha_mem

private lemma weightedClosedWalk_assignment_eq
    (wc : TauCeti.WeightedClosedWalk (CompleteQuiver S) ℝ) (hwc : wc.walk.IsCycle) (x y : S) :
    wc.assignment (x := x) (y := y) () =
      (wc.weight * ((cycleOfClosedWalk wc hwc).len : ℝ)) *
        (cycleOfClosedWalk wc hwc).edgeFlow (x, y) := by
  classical
  rw [TauCeti.WeightedClosedWalk.assignment_def]
  by_cases ha : (⟨x, y, ()⟩ : Σ a b, CompleteQuiver S a b) ∈ wc.walk.arrows
  · rw [TauCeti.walkAssignment_eq_of_mem hwc.nodup_arrows _ ha]
    obtain ⟨k, hk⟩ := (mem_arrows_iff_exists_cycleOfClosedWalk wc hwc x y).1 ha
    rw [← hk, SimpleCycle.edgeFlow_apply_edge]
    have hlen : ((cycleOfClosedWalk wc hwc).len : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (cycleOfClosedWalk wc hwc).len_pos.ne'
    field_simp [hlen]
  · rw [TauCeti.walkAssignment_eq_zero_of_notMem _ _ ha]
    have hnot : ∀ k : Fin (cycleOfClosedWalk wc hwc).len,
        ((cycleOfClosedWalk wc hwc).vertex k, (cycleOfClosedWalk wc hwc).nextVertex k) ≠
          (x, y) := fun k hk ↦
      ha ((mem_arrows_iff_exists_cycleOfClosedWalk wc hwc x y).2 ⟨k, hk⟩)
    rw [SimpleCycle.edgeFlow_apply_of_notMem _ hnot, mul_zero]

end TauCetiBridge

private lemma sum_weights_eq_one_of_eq_sum_edgeFlow [Fintype S] {p : S × S → ℝ}
    (hp : IsNormalizedCirculation p) {R : ℕ} {w : Fin R → ℝ} {c : Fin R → SimpleCycle S}
    (hp_eq : p = ∑ r, w r • (c r).edgeFlow) : ∑ r, w r = 1 := by
  calc ∑ r, w r
      = ∑ r, w r * ∑ e : S × S, (c r).edgeFlow e :=
        Finset.sum_congr rfl fun r _ ↦ by rw [(c r).sum_edgeFlow, mul_one]
    _ = ∑ e : S × S, ∑ r, w r * (c r).edgeFlow e := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ e : S × S, p e := Finset.sum_congr rfl fun e _ ↦ by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hp_eq e).symm
    _ = 1 := hp.sum_eq_one

/-- **Cycle decomposition of normalized circulations.** Every `p ∈ circPolytope S` is a finite
strictly-positive convex combination of normalized simple cycle flows supported entirely on the
positive-mass edges `{e | 0 < p e}`. -/
theorem exists_convex_cycle_decomp_of_mem_circPolytope [Fintype S]
    {p : S × S → ℝ} (hp : p ∈ circPolytope S) :
    ∃ (R : ℕ) (w : Fin R → ℝ) (c : Fin R → SimpleCycle S),
      (∀ r, 0 < w r) ∧ (∑ r, w r = 1) ∧ p = (∑ r, w r • (c r).edgeFlow) ∧
      (∀ r (k : Fin (c r).len), 0 < p ((c r).vertex k, (c r).nextVertex k)) := by
  rw [mem_circPolytope] at hp
  obtain ⟨D, -, -, -⟩ := TauCeti.exists_pathCycleDecomposition (V := S) (Q := CompleteQuiver S)
    (⊤ : AddSubgroup ℝ) (toAssignment_nonneg hp.nonneg) (fun _ _ _ ↦ AddSubgroup.mem_top _)
  have hpaths : D.paths = [] := D.paths_eq_nil (isCirculation_toAssignment hp)
  have hcyc : D.cycleAssignment = toAssignment p := by
    have hsum := D.pathAssignment_add_cycleAssignment
    rw [D.pathAssignment_def, hpaths, List.map_nil, List.sum_nil, zero_add] at hsum; exact hsum
  let R : ℕ := D.cycles.length
  let c : Fin R → SimpleCycle S := fun r ↦
    cycleOfClosedWalk D.cycles[r.val] (D.isCycle_walk _ (List.getElem_mem _))
  let w : Fin R → ℝ := fun r ↦ D.cycles[r.val].weight * ((c r).len : ℝ)
  have hp_eq : p = ∑ r, w r • (c r).edgeFlow := by
    funext ⟨x, y⟩
    have hval : D.cycleAssignment (x := x) (y := y) () = p (x, y) :=
      congrArg (fun a : TauCeti.Assignment (CompleteQuiver S) ℝ ↦ a (x := x) (y := y) ()) hcyc
    rw [Finset.sum_apply, ← hval, D.cycleAssignment_def]
    simp only [Pi.list_sum_apply, List.map_map, Function.comp_def, Pi.smul_apply, smul_eq_mul]
    rw [← Fin.sum_univ_fun_getElem D.cycles (fun wc ↦ wc.assignment (x := x) (y := y) ())]
    exact Finset.sum_congr rfl fun r _ ↦ weightedClosedWalk_assignment_eq D.cycles[r.val]
      (D.isCycle_walk _ (List.getElem_mem _)) x y
  refine ⟨R, w, c, fun r ↦ mul_pos (D.weight_pos_of_mem_cycles _ (List.getElem_mem _))
    (Nat.cast_pos.mpr (c r).len_pos), sum_weights_eq_one_of_eq_sum_edgeFlow hp hp_eq, hp_eq, ?_⟩
  intro r k
  have hmem := (mem_arrows_iff_exists_cycleOfClosedWalk D.cycles[r.val]
    (D.isCycle_walk _ (List.getElem_mem _)) ((c r).vertex k) ((c r).nextVertex k)).2 ⟨k, rfl⟩
  exact D.pos_of_mem_arrows_of_mem_cycles (List.getElem_mem _) hmem

private lemma circMeasure_eq_sum_cycleMeasure [Fintype S] [MeasurableSpace S]
    {p : S × S → ℝ} {R : ℕ} {w : Fin R → ℝ} {c : Fin R → SimpleCycle S}
    (hwpos : ∀ r, 0 < w r) (hp_eq : p = ∑ r, w r • (c r).edgeFlow) :
    circMeasure p = ∑ r, ENNReal.ofReal (w r) • (c r).measure := by
  have hpe : ∀ e : S × S, ENNReal.ofReal (p e) =
      ∑ r : Fin R, ENNReal.ofReal (w r) * ENNReal.ofReal ((c r).edgeFlow e) := by
    intro e
    have hpe' : p e = ∑ r : Fin R, w r * (c r).edgeFlow e := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hp_eq e
    rw [hpe', ENNReal.ofReal_sum_of_nonneg
      (fun r _ ↦ mul_nonneg (hwpos r).le ((c r).edgeFlow_nonneg e))]
    exact Finset.sum_congr rfl fun r _ ↦ ENNReal.ofReal_mul (hwpos r).le
  rw [circMeasure_def]
  simp_rw [hpe, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.smul_sum, SimpleCycle.measure_def]

/-- Measure-level convex decomposition of `circMeasure p` into normalized simple cycle laws. -/
theorem exists_convex_cycle_measure_decomp_of_mem_circPolytope [Fintype S] [MeasurableSpace S]
    {p : S × S → ℝ} (hp : p ∈ circPolytope S) :
    ∃ (R : ℕ) (w : Fin R → ℝ) (c : Fin R → SimpleCycle S),
      (∀ r, 0 < w r) ∧ (∑ r, w r = 1) ∧
      circMeasure p = (∑ r, ENNReal.ofReal (w r) • (c r).measure) ∧
      (∀ r (k : Fin (c r).len), 0 < p ((c r).vertex k, (c r).nextVertex k)) := by
  obtain ⟨R, w, c, hwpos, hwsum, hp_eq, hpos⟩ :=
    exists_convex_cycle_decomp_of_mem_circPolytope hp
  exact ⟨R, w, c, hwpos, hwsum, circMeasure_eq_sum_cycleMeasure hwpos hp_eq, hpos⟩

private lemma isNormalizedCirculation_measureReal
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : Measure (S × S)) [IsProbabilityMeasure μ] (hμ : μ.map Prod.fst = μ.map Prod.snd) :
    IsNormalizedCirculation (fun e : S × S ↦ μ.real {e}) := by
  classical
  refine ⟨fun _ ↦ measureReal_nonneg, ?_, ?_⟩
  · have hsum : ∑ e : S × S, μ {e} = μ Set.univ := by
      rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun x _ ↦ measurableSet_singleton x)]
      congr 1; ext e; simp
    have hreal : ∑ e : S × S, μ.real {e} = μ.real Set.univ := by
      simp_rw [measureReal_def, ← ENNReal.toReal_sum (fun e _ ↦ measure_ne_top μ {e}), hsum]
    simp [hreal]
  · intro x
    have hfst : (μ.map Prod.fst) {x} = ∑ y : S, μ {(x, y)} := by
      rw [Measure.map_apply measurable_fst (measurableSet_singleton x),
        show Prod.fst ⁻¹' ({x} : Set S) = ⋃ y ∈ (Finset.univ : Finset S), {(x, y)} by
          ext ⟨a, b⟩; simp [eq_comm], measure_biUnion_finset]
      · intro a _ b _ hab; simp [hab]
      · intro a _; exact measurableSet_singleton (x, a)
    have hsnd : (μ.map Prod.snd) {x} = ∑ y : S, μ {(y, x)} := by
      rw [Measure.map_apply measurable_snd (measurableSet_singleton x),
        show Prod.snd ⁻¹' ({x} : Set S) = ⋃ y ∈ (Finset.univ : Finset S), {(y, x)} by
          ext ⟨a, b⟩; simp [eq_comm], measure_biUnion_finset]
      · intro a _ b _ hab; simp [hab]
      · intro a _; exact measurableSet_singleton (a, x)
    have hEq : ∑ y : S, μ {(x, y)} = ∑ y : S, μ {(y, x)} := by rw [← hfst, ← hsnd, hμ]
    simpa only [measureReal_def,
      ENNReal.toReal_sum (fun y _ ↦ measure_ne_top μ {(x, y)}),
      ENNReal.toReal_sum (fun y _ ↦ measure_ne_top μ {(y, x)})] using
      congrArg ENNReal.toReal hEq

/-- Measure-level convex decomposition of any joint probability measure `μ` on `S × S` with
identical marginals (`μ.map Prod.fst = μ.map Prod.snd`) into normalized simple cycle laws. -/
theorem exists_convex_cycle_measure_decomp_of_map_fst_eq_map_snd
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : Measure (S × S)) [IsProbabilityMeasure μ]
    (hμ : μ.map Prod.fst = μ.map Prod.snd) :
    ∃ (R : ℕ) (w : Fin R → ℝ) (c : Fin R → SimpleCycle S),
      (∀ r, 0 < w r) ∧ (∑ r, w r = 1) ∧ μ = (∑ r, ENNReal.ofReal (w r) • (c r).measure) ∧
      (∀ r (k : Fin (c r).len), 0 < μ.real {((c r).vertex k, (c r).nextVertex k)}) := by
  have hp_mem : (fun e : S × S ↦ μ.real {e}) ∈ circPolytope S :=
    mem_circPolytope.2 (isNormalizedCirculation_measureReal μ hμ)
  obtain ⟨R, w, c, hwpos, hwsum, hmeas, hpos⟩ :=
    exists_convex_cycle_measure_decomp_of_mem_circPolytope hp_mem
  refine ⟨R, w, c, hwpos, hwsum, ?_, hpos⟩
  rw [← hmeas, circMeasure_eq_of_isFiniteMeasure μ]

private lemma simpleCycle_edge_eq_const_of_support {S : Type*} [Fintype S]
    (c : SimpleCycle S) {p : S × S → ℝ} (hp : IsNormalizedCirculation p)
    (hsupp : ∀ e, (∀ k : Fin c.len, (c.vertex k, c.nextVertex k) ≠ e) → p e = 0) :
    p = c.edgeFlow := by
  have step : ∀ k : Fin c.len,
      p (c.vertex (c.nextIdx k), c.nextVertex (c.nextIdx k)) =
        p (c.vertex k, c.nextVertex k) := by
    intro k; let x := c.vertex (c.nextIdx k)
    have hout : ∑ y : S, p (x, y) = p (x, c.nextVertex (c.nextIdx k)) := by
      rw [Finset.sum_eq_single (c.nextVertex (c.nextIdx k))]
      · intro y _ hy; refine hsupp _ fun j hj ↦ ?_
        obtain ⟨hj1, hj2⟩ := Prod.mk.inj hj; exact hy ((c.vertex_injective hj1 ▸ hj2).symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hin : ∑ y : S, p (y, x) = p (c.vertex k, x) := by
      rw [Finset.sum_eq_single (c.vertex k)]
      · intro y _ hy; refine hsupp _ fun j hj ↦ ?_
        obtain ⟨hj1, hj2⟩ := Prod.mk.inj hj
        have hjk : c.nextIdx j = c.nextIdx k := c.vertex_injective (by
          rw [← SimpleCycle.nextVertex_eq_vertex_nextIdx]; exact hj2)
        obtain rfl : j = k := c.nextIdx_bijective.1 hjk; exact hy hj1.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    have hbal := hp.balance x; rw [hout, hin] at hbal
    exact hbal.trans (by rw [SimpleCycle.nextVertex_eq_vertex_nextIdx])
  have hconst_nat : ∀ n : ℕ,
      p (c.vertex ⟨n % c.len, Nat.mod_lt _ c.len_pos⟩,
         c.nextVertex ⟨n % c.len, Nat.mod_lt _ c.len_pos⟩) =
        p (c.vertex ⟨0, c.len_pos⟩, c.nextVertex ⟨0, c.len_pos⟩) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hnext : (⟨(n + 1) % c.len, Nat.mod_lt _ c.len_pos⟩ : Fin c.len) =
          c.nextIdx ⟨n % c.len, Nat.mod_lt _ c.len_pos⟩ :=
        Fin.ext (Nat.mod_add_mod n c.len 1).symm
      rw [hnext, step, ih]
  have hconst : ∀ k : Fin c.len,
      p (c.vertex k, c.nextVertex k) =
        p (c.vertex ⟨0, c.len_pos⟩, c.nextVertex ⟨0, c.len_pos⟩) := fun k ↦ by
    conv_lhs => rw [show k = ⟨k.val % c.len, Nat.mod_lt _ c.len_pos⟩ from
      Fin.ext (Nat.mod_eq_of_lt k.isLt).symm]
    exact hconst_nat k.val
  set t : ℝ := p (c.vertex ⟨0, c.len_pos⟩, c.nextVertex ⟨0, c.len_pos⟩)
  have hsum : ∑ e : S × S, p e = (c.len : ℝ) * t := by
    classical
    let f : Fin c.len → S × S := fun k ↦ (c.vertex k, c.nextVertex k)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun i _ j _ h ↦ c.edge_injective h)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hconst]
    · exact fun e _ he ↦ hsupp e fun k hk ↦ he (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)
  have hlen : (c.len : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.len_pos.ne'
  have ht : t = (c.len : ℝ)⁻¹ := by
    have h1 := hp.sum_eq_one; rw [hsum] at h1; field_simp [hlen]; linarith
  funext e
  by_cases he : ∃ k : Fin c.len, (c.vertex k, c.nextVertex k) = e
  · obtain ⟨k, rfl⟩ := he; rw [hconst k, ht, SimpleCycle.edgeFlow_apply_edge]
  · push Not at he; rw [hsupp e he, SimpleCycle.edgeFlow_apply_of_notMem c he]

/-- The extreme points of `circPolytope S` are precisely the normalized simple cycle flows. -/
theorem extremePoints_circPolytope [Fintype S] :
    (circPolytope S).extremePoints ℝ = Set.range (SimpleCycle.edgeFlow (S := S)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨R, w, c, hwpos, hwsum, hp_eq, -⟩ :=
      exists_convex_cycle_decomp_of_mem_circPolytope (extremePoints_subset hp)
    have hR : 0 < R := by
      by_contra! hR0; have hR_eq : R = 0 := Nat.eq_zero_of_le_zero hR0
      subst hR_eq; simp at hwsum
    let r₀ : Fin R := ⟨0, hR⟩
    by_cases hw1 : w r₀ = 1
    · have huniq : ∀ r : Fin R, r = r₀ := fun r ↦ by
        by_contra hr
        have hle : w r₀ + w r ≤ ∑ i : Fin R, w i :=
          Finset.add_le_sum (fun i _ ↦ (hwpos i).le) (Finset.mem_univ _) (Finset.mem_univ _)
            (Ne.symm hr)
        linarith [hwpos r, hwsum, hw1]
      exact ⟨c r₀, by rw [hp_eq, Finset.sum_eq_single r₀] <;> simp [hw1, huniq]⟩
    · have hw_lt : w r₀ < 1 := lt_of_le_of_ne
        ((Finset.single_le_sum (fun r _ ↦ (hwpos r).le) (Finset.mem_univ r₀)).trans_eq hwsum) hw1
      let b : ℝ := 1 - w r₀
      have hb : 0 < b := sub_pos.mpr hw_lt
      let q : S × S → ℝ := b⁻¹ • ∑ r ∈ Finset.univ.erase r₀, w r • (c r).edgeFlow
      have hq_mem : q ∈ circPolytope S := by
        have hb_sum : ∑ r ∈ Finset.univ.erase r₀, (b⁻¹ * w r) = 1 := by
          rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ r₀), hwsum]
          dsimp [b]; field_simp [hb.ne']
        rw [show q = ∑ r ∈ Finset.univ.erase r₀, (b⁻¹ * w r) • (c r).edgeFlow by
          simp only [q, Finset.smul_sum, smul_smul]]
        exact convex_circPolytope.sum_mem
          (fun r _ ↦ mul_nonneg (inv_nonneg.mpr hb.le) (hwpos r).le)
          hb_sum fun r _ ↦ (c r).edgeFlow_mem_circPolytope
      have hp_comb : w r₀ • (c r₀).edgeFlow + b • q = p := by
        have hb_eq : b • q = ∑ r ∈ Finset.univ.erase r₀, w r • (c r).edgeFlow := by
          simp only [q, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
        rw [hb_eq, hp_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
      exact ⟨c r₀, hp.2 (c r₀).edgeFlow_mem_circPolytope hq_mem
        ⟨w r₀, b, hwpos r₀, hb, by dsimp [b]; ring, hp_comb⟩⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c.edgeFlow_mem_circPolytope, fun p hp q hq ⟨a, b, ha, hb, _, hpq⟩ ↦ ?_⟩
    rw [mem_circPolytope] at hp hq
    refine simpleCycle_edge_eq_const_of_support c hp fun e he ↦ ?_
    have h0 : a * p e + b * q e = 0 := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        c.edgeFlow_apply_of_notMem he] using congrFun hpq e
    have hpa : a * p e = 0 := by nlinarith [hp.nonneg e, hq.nonneg e]
    exact (mul_eq_zero.1 hpa).resolve_left ha.ne'

/-- Every normalized circulation lies in the exact (unclosed) convex hull of the extreme points
of `circPolytope S`. -/
theorem convexHull_extremePoints_circPolytope [Fintype S] :
    convexHull ℝ ((circPolytope S).extremePoints ℝ) = circPolytope S := by
  refine Set.Subset.antisymm
    (convex_circPolytope.convexHull_subset_iff.2
      (extremePoints_subset : (circPolytope S).extremePoints ℝ ⊆ circPolytope S)) ?_
  intro p hp
  obtain ⟨R, w, c, hwpos, hwsum, hp_eq, -⟩ := exists_convex_cycle_decomp_of_mem_circPolytope hp
  rw [hp_eq]
  refine (convex_convexHull ℝ _).sum_mem (fun r _ ↦ (hwpos r).le) hwsum fun r _ ↦ ?_
  apply subset_convexHull; rw [extremePoints_circPolytope]; exact ⟨c r, rfl⟩

section SymmetricTwoCycle

private def diagCycle (x : S) : SimpleCycle S := ⟨[x], List.cons_ne_nil _ _, List.nodup_singleton x⟩
private def pairCycle (q : S × S) (hne : q.1 ≠ q.2) : SimpleCycle S :=
  ⟨[q.1, q.2], List.cons_ne_nil _ _, by simp [hne]⟩
private noncomputable def edgeCycle [DecidableEq S] (q : S × S) : SimpleCycle S :=
  if h : q.1 = q.2 then diagCycle q.1 else pairCycle q h

private lemma diagCycle_len (x : S) : (diagCycle x).len = 1 := rfl
private lemma pairCycle_len (q : S × S) (hne : q.1 ≠ q.2) : (pairCycle q hne).len = 2 := rfl
private lemma diagCycle_edge_eq (x : S) (k : Fin (diagCycle x).len) :
    ((diagCycle x).vertex k, (diagCycle x).nextVertex k) = (x, x) := by
  have hk0 : k.val = 0 := by have hlt : k.val < 1 := k.isLt; omega
  simp only [SimpleCycle.vertex_def, SimpleCycle.nextVertex_def]
  simp [diagCycle, SimpleCycle.len_def, hk0]
private lemma pairCycle_edge_eq (q : S × S) (hne : q.1 ≠ q.2) (k : Fin (pairCycle q hne).len) :
    ((pairCycle q hne).vertex k, (pairCycle q hne).nextVertex k) = (q.1, q.2) ∨
      ((pairCycle q hne).vertex k, (pairCycle q hne).nextVertex k) = (q.2, q.1) := by
  have hlt : k.val < 2 := k.isLt
  rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h0 | h1
  · have hk0 : k.val = 0 := by omega
    left; simp only [SimpleCycle.vertex_def, SimpleCycle.nextVertex_def]
    simp [pairCycle, SimpleCycle.len_def, hk0]
  · right; simp only [SimpleCycle.vertex_def, SimpleCycle.nextVertex_def]
    simp [pairCycle, SimpleCycle.len_def, h1]
private lemma diagCycle_edge [DecidableEq S] (x a b : S) :
    (diagCycle x).edgeFlow (a, b) = if (a, b) = (x, x) then 1 else 0 := by
  split_ifs with h
  · rw [h, ← diagCycle_edge_eq x ⟨0, (diagCycle x).len_pos⟩,
      SimpleCycle.edgeFlow_apply_edge, diagCycle_len]; norm_num
  · exact SimpleCycle.edgeFlow_apply_of_notMem _
      fun k hk ↦ h ((diagCycle_edge_eq x k).symm.trans hk).symm
private lemma pairCycle_edge [DecidableEq S] (q : S × S) (hne : q.1 ≠ q.2) (a b : S) :
    (pairCycle q hne).edgeFlow (a, b) =
      if (a, b) = (q.1, q.2) ∨ (a, b) = (q.2, q.1) then (2 : ℝ)⁻¹ else 0 := by
  have h0 : ((pairCycle q hne).vertex ⟨0, (pairCycle q hne).len_pos⟩,
      (pairCycle q hne).nextVertex ⟨0, (pairCycle q hne).len_pos⟩) = (q.1, q.2) := by
    simp only [SimpleCycle.vertex_def, SimpleCycle.nextVertex_def]
    simp [pairCycle, SimpleCycle.len_def]
  have h1 : ((pairCycle q hne).vertex ⟨1, by rw [pairCycle_len]; decide⟩,
      (pairCycle q hne).nextVertex ⟨1, by rw [pairCycle_len]; decide⟩) = (q.2, q.1) := by
    simp only [SimpleCycle.vertex_def, SimpleCycle.nextVertex_def]
    simp [pairCycle, SimpleCycle.len_def]
  split_ifs with h
  · rcases h with h | h
    · rw [h, ← h0, SimpleCycle.edgeFlow_apply_edge, pairCycle_len]; norm_num
    · rw [h, ← h1, SimpleCycle.edgeFlow_apply_edge, pairCycle_len]; norm_num
  · exact SimpleCycle.edgeFlow_apply_of_notMem _ fun k hk ↦ h (by
      rcases pairCycle_edge_eq q hne k with he | he <;> simp [← hk, he])

private lemma mul_diagCycle_edge [DecidableEq S] (x : S) (r : ℝ) (a b : S) :
    r * (diagCycle x).edgeFlow (a, b) = if (a, b) = (x, x) then r else 0 := by
  rw [diagCycle_edge]; split_ifs <;> ring

private lemma two_mul_edgeCycle_edge [DecidableEq S] {q : S × S} (hne : q.1 ≠ q.2)
    (x : ℝ) (a b : S) :
    2 * x * (edgeCycle q).edgeFlow (a, b) =
      if (a, b) = (q.1, q.2) ∨ (a, b) = (q.2, q.1) then x else 0 := by
  simp only [edgeCycle, hne, ↓reduceDIte, pairCycle_edge]; split_ifs <;> ring

private lemma edgeCycle_edge_eq [DecidableEq S] {q : S × S} (hne : q.1 ≠ q.2)
    (k : Fin (edgeCycle q).len) :
    ((edgeCycle q).vertex k, (edgeCycle q).nextVertex k) = (q.1, q.2) ∨
      ((edgeCycle q).vertex k, (edgeCycle q).nextVertex k) = (q.2, q.1) := by
  have hlt : k.val < 2 := by
    have hk := k.isLt; simp only [edgeCycle, hne, ↓reduceDIte, pairCycle_len] at hk; exact hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h0 | h1
  · have hk0 : k.val = 0 := by omega
    left; simp only [SimpleCycle.vertex_def, SimpleCycle.nextVertex_def]
    simp [edgeCycle, hne, pairCycle, SimpleCycle.len_def, hk0]
  · right; simp only [SimpleCycle.vertex_def, SimpleCycle.nextVertex_def]
    simp [edgeCycle, hne, pairCycle, SimpleCycle.len_def, h1]

end SymmetricTwoCycle

/-- **Exchangeable / symmetric 2-cycle decomposition (Remark 1).** Every symmetric normalized
circulation `p ∈ circPolytope S` (`∀ x y, p (x, y) = p (y, x)`) is a finite strictly-positive
convex combination of simple cycles of length at most `2`. -/
theorem exists_two_cycle_decomp_of_symmetric [Fintype S]
    {p : S × S → ℝ} (hp : p ∈ circPolytope S) (hsym : ∀ x y, p (x, y) = p (y, x)) :
    ∃ (R : ℕ) (w : Fin R → ℝ) (c : Fin R → SimpleCycle S),
      (∀ r, 0 < w r) ∧ (∑ r, w r = 1) ∧ (∀ r, (c r).len ≤ 2) ∧
      p = (∑ r, w r • (c r).edgeFlow) ∧
      (∀ r (k : Fin (c r).len), 0 < p ((c r).vertex k, (c r).nextVertex k)) := by
  classical
  rw [mem_circPolytope] at hp
  let ι : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let diags : Finset S := Finset.univ.filter fun x ↦ 0 < p (x, x)
  let pairs : Finset (S × S) := Finset.univ.filter fun q : S × S ↦ ι q.1 < ι q.2 ∧ 0 < p q
  let J := diags ⊕ pairs
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let wJ : J → ℝ := Sum.elim (fun x ↦ p (x.1, x.1)) (fun q ↦ 2 * p q.1)
  let cJ : J → SimpleCycle S := Sum.elim (fun x ↦ diagCycle x.1) (fun q ↦ edgeCycle q.1)
  have hq_ne : ∀ q ∈ pairs, q.1 ≠ q.2 :=
    fun q hq h ↦ lt_irrefl (ι q.1) (by simpa [h] using (Finset.mem_filter.1 hq).2.1)
  have hp_eq : p = ∑ r : Fin (Fintype.card J), wJ (eJ.symm r) • (cJ (eJ.symm r)).edgeFlow := by
    funext ⟨a, b⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_equiv eJ.symm
      (fun r ↦ wJ (eJ.symm r) * (cJ (eJ.symm r)).edgeFlow (a, b))
      (fun z ↦ wJ z * (cJ z).edgeFlow (a, b)) (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp only [wJ, cJ, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_coe_sort diags (fun x ↦ p (x, x) * (diagCycle x).edgeFlow (a, b)),
      Finset.sum_coe_sort pairs (fun q ↦ 2 * p q * (edgeCycle q).edgeFlow (a, b)),
      Finset.sum_congr rfl fun x _ ↦ mul_diagCycle_edge x (p (x, x)) a b,
      Finset.sum_congr rfl fun q hq ↦ two_mul_edgeCycle_edge (hq_ne q hq) (p q) a b]
    by_cases hab : a = b
    · subst hab
      have hpair0 : ∑ q ∈ pairs,
          (if (a, a) = (q.1, q.2) ∨ (a, a) = (q.2, q.1) then p q else 0) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by
          rw [ite_eq_right_iff]; rintro (h | h) <;>
            [exact absurd ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2) (hq_ne q hq);
             exact absurd ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1) (hq_ne q hq)]
      rw [hpair0, add_zero]
      by_cases hpa : 0 < p (a, a)
      · rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hxa; simp [hxa.symm]
        · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ a, hpa⟩) h
      · have hp0 : p (a, a) = 0 := le_antisymm (not_lt.1 hpa) (hp.nonneg (a, a))
        rw [hp0]; refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
        split_ifs with h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h; exact hp0
        · rfl
    · have hdiag0 : ∑ x ∈ diags, (if (a, b) = (x, x) then p (x, x) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [ite_eq_right_iff]; intro h
          exact absurd ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm) hab
      rw [hdiag0, zero_add]
      have hpair_sum : ∀ (u v : S) (huv : ι u < ι v),
          (∑ q ∈ pairs, if (u, v) = (q.1, q.2) ∨ (u, v) = (q.2, q.1) then p q else 0) =
            p (u, v) := by
        intro u v huv; by_cases hpuv : 0 < p (u, v)
        · rw [Finset.sum_eq_single (u, v)]
          · simp
          · intro q hq hqne; simp only [ite_eq_right_iff]; rintro (h | h)
            · exact absurd h.symm hqne
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact absurd huv (lt_asymm (Finset.mem_filter.1 hq).2.1)
          · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, hpuv⟩) h
        · have hp0 : p (u, v) = 0 := le_antisymm (not_lt.1 hpuv) (hp.nonneg (u, v))
          rw [hp0]; refine Finset.sum_eq_zero fun q hq ↦ ?_
          split_ifs with h
          · rcases h with h | h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hp0
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact absurd (Finset.mem_filter.1 hq).2.1 (lt_asymm huv)
          · rfl
      rcases lt_trichotomy (ι a) (ι b) with hlt | heq | hgt
      · exact (hpair_sum a b hlt).symm
      · exact absurd (ι.injective heq) hab
      · rw [hsym a b]
        simp_rw [show ∀ q : S × S, ((a, b) = (q.1, q.2) ∨ (a, b) = (q.2, q.1)) ↔
            ((b, a) = (q.1, q.2) ∨ (b, a) = (q.2, q.1)) from fun q ↦ by
          simp only [Prod.ext_iff]; tauto]
        exact (hpair_sum b a hgt).symm
  refine ⟨Fintype.card J, fun r ↦ wJ (eJ.symm r), fun r ↦ cJ (eJ.symm r), ?_,
    sum_weights_eq_one_of_eq_sum_edgeFlow hp hp_eq, ?_, hp_eq, ?_⟩
  · intro r; rcases hx : eJ.symm r with x | q
    · simpa [wJ, hx] using (Finset.mem_filter.1 x.2).2
    · simpa [wJ, hx] using mul_pos two_pos (Finset.mem_filter.1 q.2).2.2
  · intro r; rcases hx : eJ.symm r with x | q
    · simp [cJ, hx, diagCycle_len]
    · simp [cJ, hx, edgeCycle, hq_ne q.1 q.2, ↓reduceDIte, pairCycle_len]
  · intro r k
    have hpos_J : ∀ (z : J) (k' : Fin (cJ z).len),
        0 < p ((cJ z).vertex k', (cJ z).nextVertex k') := by
      rintro (x | q) k'
      · simpa [cJ, diagCycle_edge_eq x.1 k'] using (Finset.mem_filter.1 x.2).2
      · rcases edgeCycle_edge_eq (hq_ne q.1 q.2) k' with he | he <;>
          simpa [cJ, he, hsym] using (Finset.mem_filter.1 q.2).2.2
    exact hpos_J (eJ.symm r) k

/-- Measure-level 2-cycle decomposition for symmetric/exchangeable probability measures on
`S × S`. -/
theorem exists_two_cycle_measure_decomp_of_symmetric
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : Measure (S × S)) [IsProbabilityMeasure μ] (hμ : μ.map Prod.swap = μ) :
    ∃ (R : ℕ) (w : Fin R → ℝ) (c : Fin R → SimpleCycle S),
      (∀ r, 0 < w r) ∧ (∑ r, w r = 1) ∧ (∀ r, (c r).len ≤ 2) ∧
      μ = (∑ r, ENNReal.ofReal (w r) • (c r).measure) ∧
      (∀ r (k : Fin (c r).len), 0 < μ.real {((c r).vertex k, (c r).nextVertex k)}) := by
  have hswap : ∀ x y : S, μ {(x, y)} = μ {(y, x)} := fun x y ↦ by
    calc μ {(x, y)} = (μ.map Prod.swap) {(x, y)} := by rw [hμ]
      _ = μ (Prod.swap ⁻¹' {(x, y)}) :=
          Measure.map_apply measurable_swap (measurableSet_singleton (x, y))
      _ = μ {(y, x)} := by congr 1; ext ⟨a, b⟩; simp [Prod.swap, eq_comm]; tauto
  have hmarg : μ.map Prod.fst = μ.map Prod.snd := by
    calc μ.map Prod.fst = (μ.map Prod.swap).map Prod.fst := by rw [hμ]
      _ = μ.map (Prod.fst ∘ Prod.swap) := Measure.map_map measurable_fst measurable_swap
      _ = μ.map Prod.snd := rfl
  obtain ⟨R, w, c, hwpos, hwsum, hlen, hp_eq, hpos⟩ :=
    exists_two_cycle_decomp_of_symmetric
      (mem_circPolytope.2 (isNormalizedCirculation_measureReal μ hmarg))
      (fun x y ↦ by simp only [measureReal_def, hswap x y])
  refine ⟨R, w, c, hwpos, hwsum, hlen, ?_, hpos⟩
  rw [← circMeasure_eq_of_isFiniteMeasure μ]
  exact circMeasure_eq_sum_cycleMeasure hwpos hp_eq

end CirculationPolytope

end Papers.arxiv_2605_05388
