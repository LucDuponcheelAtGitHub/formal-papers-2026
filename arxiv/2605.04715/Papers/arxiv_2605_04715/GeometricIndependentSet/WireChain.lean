module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, Ksenia
   Pereverdieva, André Deutz, "On the Complexity of Minimum Riesz s-Energy Subset Selection in
   Euclidean and Ultrametric Spaces", arXiv:2605.04715, https://arxiv.org/abs/2605.04715.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04715.GeometricIndependentSet.Gadgets
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Geometric Independent Set: Subdivided Orthogonal Routes and Wire-Chain Geometry

Establishes the topological invariants of unit-subdivided variable-to-clause orthogonal routes
(`occUnitRoute_props`, `unit_steps_disjoint_across_routes`, `interior_point_isolated`,
`step_segment_subset_support`, `step_segment_rev_subset_support`) and the induced-path geometry and
half-edge bounding-box ownership classification of every even-length wire gadget
(`wireChain_geometry`).
-/

public section

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Orthogonal

namespace Papers.arxiv_2605_04715.GISGadget

variable {B : ℕ} {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing}

/-- Equal indices select the same list element regardless of bound proofs. -/
theorem getElem_eq_of_idx_eq {α : Type*} (l : List α) {i j : ℕ}
    {hi : i < l.length} {hj : j < l.length} (h : i = j) :
    l[i]'hi = l[j]'hj := by
  cases h
  rfl

/-- Extract `r[0] = q` from `r.head? = some q` when `r` has length at least `2`. -/
theorem route_getElem_zero_of_head? {r : Route} {q : Point}
    (hl : 2 ≤ r.length) (hh : r.head? = some q) :
    r[0]'(by omega) = q := by
  have hne : r ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.head?_eq_some_head hne, List.head_eq_getElem] at hh
  exact Option.some.inj hh

/-- Extract `r[r.length - 1] = q` from `r.getLast? = some q` when `r` has length at least `2`. -/
theorem route_getElem_last_of_getLast? {r : Route} {q : Point}
    (hl : 2 ≤ r.length) (hh : r.getLast? = some q) :
    r[r.length - 1]'(by omega) = q := by
  have hne : r ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem] at hh
  exact Option.some.inj hh

/-- Oriented variable-to-clause route before unit subdivision. -/
private def occRawRoute (ψ : CNF ℕ) (d : Graph.OrthogonalDrawing) (i : ℕ) : Route :=
  (Graph.OrthogonalDrawing.sourceRoute (SAT.incidenceGraph ψ) d i).reverse

private theorem occUnitRoute_eq_subdivide
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) {i : ℕ}
    (hi : i < (Cslib.Logic.PL.occurrences ψ).length) :
    occUnitRoute B ψ d i = subdivide (occRawRoute ψ d i) := by
  have hi' : i < (SAT.incidenceGraph ψ).edges.length := by
    simp only [SAT.incidenceGraph, List.length_map]
    exact hi
  have ho : IsOrthogonal (occRawRoute ψ d i) :=
    (isOrthogonal_reverse_iff _).mpr (Graph.OrthogonalDrawing.sourceRoute_regular hd hi').1
  have hwl : wireLength (occRawRoute ψ d i) ≤ B := by
    rw [occRawRoute, wireLength_reverse, Graph.OrthogonalDrawing.wireLength_sourceRoute]
    have hi_d : i < d.2.length := hd.edgeCount ▸ hi'
    have hgd : d.2.getD i [] = d.2[i]'hi_d := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_d, Option.getD_some]
    rw [hgd]
    exact (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hi_d))).trans hB
  exact subdivideWithin_eq_of_wireLength_le ho hwl

/-- Basic invariants of the unit-subdivided variable-to-clause route `occUnitRoute B ψ d i`:
length at least `2`, no duplicate vertices, exact variable start and clause end, preserved geometric
support, and unit Manhattan length on every consecutive step. -/
theorem occUnitRoute_props
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) {i : ℕ}
    (hi : i < (Cslib.Logic.PL.occurrences ψ).length) :
    let G := SAT.incidenceGraph ψ
    let o := (Cslib.Logic.PL.occurrences ψ)[i]
    let sub := occUnitRoute B ψ d i
    let pv := Graph.drawingPosition G d (ψ.distinctVars.idxOf o.lit.1)
    let pc := Graph.drawingPosition G d (ψ.distinctVars.length + o.clause)
    2 ≤ sub.length ∧
      sub.Nodup ∧
      sub.head? = some pv ∧
      sub.getLast? = some pc ∧
      support sub = support (d.2.getD i []) ∧
      ∀ e ∈ sub.consecutivePairs, Orthogonal.length e.1 e.2 = 1 := by
  have hi' : i < (SAT.incidenceGraph ψ).edges.length := by
    simp only [SAT.incidenceGraph, List.length_map]
    exact hi
  have hgd_edge : (SAT.incidenceGraph ψ).edges.getD i (0, 0) =
      (ψ.distinctVars.idxOf (Cslib.Logic.PL.occurrences ψ)[i].lit.1,
       ψ.distinctVars.length + (Cslib.Logic.PL.occurrences ψ)[i].clause) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    simp only [SAT.incidenceGraph, List.getElem_map]
  obtain ⟨ho_src, hs_src⟩ := Graph.OrthogonalDrawing.sourceRoute_regular hd hi'
  have ho : IsOrthogonal (occRawRoute ψ d i) := (isOrthogonal_reverse_iff _).mpr ho_src
  have hs : IsSimple (occRawRoute ψ d i) := (isSimple_reverse_iff _).mpr hs_src
  obtain ⟨hh_src, hl_src⟩ := Graph.OrthogonalDrawing.sourceRoute_endpoints hd hi'
  have hsub := occUnitRoute_eq_subdivide hd hB hi
  dsimp only
  rw [hsub]
  have hhead : (subdivide (occRawRoute ψ d i)).head? =
      some (Graph.drawingPosition (SAT.incidenceGraph ψ) d
        (ψ.distinctVars.idxOf (Cslib.Logic.PL.occurrences ψ)[i].lit.1)) := by
    rw [subdivide_head, occRawRoute, List.head?_reverse, hl_src,
      Graph.OrthogonalDrawing.sourceFinish, hgd_edge]
  have hlast : (subdivide (occRawRoute ψ d i)).getLast? =
      some (Graph.drawingPosition (SAT.incidenceGraph ψ) d
        (ψ.distinctVars.length + (Cslib.Logic.PL.occurrences ψ)[i].clause)) := by
    rw [subdivide_last ho, occRawRoute, List.getLast?_reverse, hh_src,
      Graph.OrthogonalDrawing.sourceStart, hgd_edge]
  have hpv_ne_pc :
      Graph.drawingPosition (SAT.incidenceGraph ψ) d
        (ψ.distinctVars.idxOf (Cslib.Logic.PL.occurrences ψ)[i].lit.1) ≠
      Graph.drawingPosition (SAT.incidenceGraph ψ) d
        (ψ.distinctVars.length + (Cslib.Logic.PL.occurrences ψ)[i].clause) := by
    have hne := (Graph.OrthogonalDrawing.sourceStart_ne_finish hd hi').symm
    simpa only [Graph.OrthogonalDrawing.sourceStart, Graph.OrthogonalDrawing.sourceFinish,
      hgd_edge] using hne
  have hlen2 : 2 ≤ (subdivide (occRawRoute ψ d i)).length := by
    rcases hr : subdivide (occRawRoute ψ d i) with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp only [hr, List.head?_nil, reduceCtorEq] at hhead
    · simp only [hr, List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
      exact (hpv_ne_pc (hhead.symm.trans hlast)).elim
    · exact Nat.le_add_left 2 rest.length
  refine ⟨hlen2, subdivide_nodup ho hs, hhead, hlast, ?_, fun e he ↦ subdivide_unit ho he⟩
  rw [support_subdivide ho, occRawRoute, support_reverse,
    Graph.OrthogonalDrawing.support_sourceRoute]

/-- Two unit steps from distinct occurrence routes never share the same directed or reversed unit
grid edge, because their shared non-integral midpoint would contradict `hd.contacts`. -/
theorem unit_steps_disjoint_across_routes
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    {i j : ℕ} (hi : i < (SAT.incidenceGraph ψ).edges.length)
    (hj : j < (SAT.incidenceGraph ψ).edges.length) (hij : i ≠ j)
    {a₁ b₁ a₂ b₂ : Point}
    (hu₁ : UnitVector (b₁.1 - a₁.1, b₁.2 - a₁.2))
    (hs₁ : Orthogonal.segment a₁ b₁ ⊆ support (d.2.getD i []))
    (hs₂ : Orthogonal.segment a₂ b₂ ⊆ support (d.2.getD j [])) :
    ¬(a₁ = a₂ ∧ b₁ = b₂) ∧ ¬(a₁ = b₂ ∧ b₁ = a₂) := by
  let mid : ℝ × ℝ := (((a₁.1 : ℝ) + (b₁.1 : ℝ)) / 2, ((a₁.2 : ℝ) + (b₁.2 : ℝ)) / 2)
  have hmid_seg : mid ∈ Orthogonal.segment a₁ b₁ := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> simp only [mid, realPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  have hmid_nonint : ∀ q : Point, mid ≠ realPoint q := by
    intro ⟨qx, qy⟩ h
    have h1 : ((a₁.1 : ℝ) + (b₁.1 : ℝ)) / 2 = (qx : ℝ) := congrArg Prod.fst h
    have h2 : ((a₁.2 : ℝ) + (b₁.2 : ℝ)) / 2 = (qy : ℝ) := congrArg Prod.snd h
    have hz1 : a₁.1 + b₁.1 = 2 * qx := by
      exact_mod_cast (show (a₁.1 : ℝ) + b₁.1 = 2 * qx by linarith)
    have hz2 : a₁.2 + b₁.2 = 2 * qy := by
      exact_mod_cast (show (a₁.2 : ℝ) + b₁.2 = 2 * qy by linarith)
    simp only [UnitVector, Prod.mk.injEq] at hu₁
    omega
  constructor
  · rintro ⟨rfl, rfl⟩
    obtain ⟨_, _, _, _, hv⟩ := hd.contacts i hi j hj hij mid (hs₁ hmid_seg) (hs₂ hmid_seg)
    exact hmid_nonint _ hv
  · rintro ⟨rfl, rfl⟩
    have hmid2 : mid ∈ Orthogonal.segment b₁ a₁ := by
      change mid ∈ _root_.segment ℝ (realPoint b₁) (realPoint a₁)
      rw [_root_.segment_symm]
      exact hmid_seg
    obtain ⟨_, _, _, _, hv⟩ := hd.contacts i hi j hj hij mid (hs₁ hmid_seg) (hs₂ hmid2)
    exact hmid_nonint _ hv

/-- An interior point `0 < t < sub.length - 1` of the subdivided route of occurrence `i` cannot
equal `drawingPosition G d w` for any declared vertex `w`, nor can it lie on any other occurrence
route `j ≠ i`. -/
theorem interior_point_isolated
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) {i : ℕ}
    (hi : i < (Cslib.Logic.PL.occurrences ψ).length)
    {t : ℕ} (ht0 : 0 < t) (ht1 : t + 1 < (occUnitRoute B ψ d i).length) :
    let G := SAT.incidenceGraph ψ
    let p := (occUnitRoute B ψ d i)[t]'(Nat.lt_of_succ_lt ht1)
    (∀ w ∈ G.vertices, p ≠ Graph.drawingPosition G d w) ∧
      (∀ j (_hj : j < (Cslib.Logic.PL.occurrences ψ).length), j ≠ i →
        p ∉ occUnitRoute B ψ d j) := by
  obtain ⟨hlen2, hnd, hhead, hlast, hsupp, _⟩ := occUnitRoute_props hd hB hi
  set sub := occUnitRoute B ψ d i
  have hi' : i < (SAT.incidenceGraph ψ).edges.length := by
    simp only [SAT.incidenceGraph, List.length_map]
    exact hi
  have hedge : (SAT.incidenceGraph ψ).edges[i] =
      (ψ.distinctVars.idxOf (Cslib.Logic.PL.occurrences ψ)[i].lit.1,
       ψ.distinctVars.length + (Cslib.Logic.PL.occurrences ψ)[i].clause) := by
    simp only [SAT.incidenceGraph, List.getElem_map]
  have h0_eq : sub[0]'(by omega) =
      Graph.drawingPosition (SAT.incidenceGraph ψ) d (SAT.incidenceGraph ψ).edges[i].1 := by
    rw [hedge]
    exact route_getElem_zero_of_head? hlen2 hhead
  have hL_eq : sub[sub.length - 1]'(by omega) =
      Graph.drawingPosition (SAT.incidenceGraph ψ) d (SAT.incidenceGraph ψ).edges[i].2 := by
    rw [hedge]
    exact route_getElem_last_of_getLast? hlen2 hlast
  have hp_supp : realPoint (sub[t]'(by omega)) ∈ support (d.2.getD i []) :=
    hsupp ▸ Or.inl ⟨sub[t], List.getElem_mem _, rfl⟩
  have hnot_v : ∀ w ∈ (SAT.incidenceGraph ψ).vertices,
      sub[t]'(by omega) ≠ Graph.drawingPosition (SAT.incidenceGraph ψ) d w := by
    intro w hw heq
    rcases hd.avoidsVertices i hi' w hw (heq ▸ hp_supp) with rfl | rfl
    · have : t = 0 := hnd.getElem_inj_iff.mp (heq.trans h0_eq.symm)
      omega
    · have : t = sub.length - 1 := hnd.getElem_inj_iff.mp (heq.trans hL_eq.symm)
      omega
  refine ⟨hnot_v, fun j hj hji hmemj ↦ ?_⟩
  have hj' : j < (SAT.incidenceGraph ψ).edges.length := by
    simp only [SAT.incidenceGraph, List.length_map]
    exact hj
  obtain ⟨_, _, _, _, hsuppj, _⟩ := occUnitRoute_props hd hB hj
  have hp_suppj : realPoint (sub[t]'(by omega)) ∈ support (d.2.getD j []) :=
    hsuppj ▸ Or.inl ⟨_, hmemj, rfl⟩
  obtain ⟨v, hv, _, _, hv_eq⟩ := hd.contacts i hi' j hj' hji.symm _ hp_supp hp_suppj
  exact hnot_v v hv (realPoint_injective hv_eq)

/-- Every forward step `(sub[t], sub[t+1])` has unit direction and segment inside
`support (d.2.getD i [])`. -/
theorem step_segment_subset_support
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B)
    {i : ℕ} (hi : i < (Cslib.Logic.PL.occurrences ψ).length)
    {t : ℕ} (ht : t + 1 < (occUnitRoute B ψ d i).length) :
    let sub := occUnitRoute B ψ d i
    UnitVector (sub[t + 1].1 - sub[t].1, sub[t + 1].2 - sub[t].2) ∧
      Orthogonal.segment sub[t] sub[t + 1] ⊆ support (d.2.getD i []) := by
  obtain ⟨_, _, _, _, hsupp, hunit⟩ := occUnitRoute_props hd hB hi
  set sub := occUnitRoute B ψ d i
  have hmem : (sub[t], sub[t + 1]) ∈ sub.consecutivePairs := by
    have hidx : t < sub.consecutivePairs.length := by
      simp only [List.consecutivePairs, List.length_zip, List.length_tail]
      omega
    have hget : sub.consecutivePairs[t]'hidx = (sub[t], sub[t + 1]) := by
      simp only [List.consecutivePairs, List.getElem_zip, List.getElem_tail]
    exact hget ▸ List.getElem_mem hidx
  exact ⟨unitVector_sub_of_length_one (hunit _ hmem),
    fun p hp ↦ hsupp ▸ Or.inr ⟨_, hmem, hp⟩⟩

/-- Every reversed step `(sub[t], sub[t-1])` has unit direction and segment inside
`support (d.2.getD i [])`. -/
theorem step_segment_rev_subset_support
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B)
    {i : ℕ} (hi : i < (Cslib.Logic.PL.occurrences ψ).length)
    {t : ℕ} (ht0 : 0 < t) (ht1 : t < (occUnitRoute B ψ d i).length) :
    let sub := occUnitRoute B ψ d i
    UnitVector (sub[t - 1].1 - sub[t].1, sub[t - 1].2 - sub[t].2) ∧
      Orthogonal.segment sub[t] sub[t - 1] ⊆ support (d.2.getD i []) := by
  obtain ⟨hu, hs⟩ := step_segment_subset_support hd hB hi (t := t - 1) (by omega)
  set sub := occUnitRoute B ψ d i
  have helem : sub[t - 1 + 1]'(by omega) = sub[t]'ht1 := getElem_eq_of_idx_eq _ (by omega)
  refine ⟨?_, fun p hp ↦ hs ?_⟩
  · have hneg := unitVector_neg hu
    rw [helem] at hneg
    simpa only [neg_sub] using hneg
  · change p ∈ _root_.segment ℝ (realPoint sub[t - 1]) (realPoint (sub[t - 1 + 1]'(by omega)))
    rw [helem, _root_.segment_symm]
    exact hp

/-- Indexing into `(List.range m).flatMap f` when every chunk `f j` has fixed length `6`. -/
private theorem getElem_range_flatMap_six (m : ℕ) (f : ℕ → List Point)
    (hf : ∀ j < m, (f j).length = 6)
    (hl : ((List.range m).flatMap f).length = 6 * m)
    (idx : ℕ) (hidx : idx < 6 * m) :
    ((List.range m).flatMap f)[idx]'(hl ▸ hidx) =
      (f (idx / 6))[idx % 6]'(by rw [hf (idx / 6) (by omega)]; omega) := by
  induction m with
  | zero => omega
  | succ m ih =>
      have hlm : ((List.range m).flatMap f).length = 6 * m := by
        simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.length_append, hf m (Nat.lt_succ_self m)] at hl
        omega
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hlt : idx < 6 * m
      · rw [List.getElem_append_left (hlm ▸ hlt), ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
          hlm hlt]
      · rw [List.getElem_append_right (hlm ▸ not_lt.mp hlt)]
        have hdiv : idx / 6 = m := by omega
        have hmod : idx - ((List.range m).flatMap f).length = idx % 6 := by omega
        simp only [hdiv, hmod]

/-- Exact index-and-coordinate description of an element `p` at index `r` of `wireChain pos sub`. -/
private def IsWireSlot (pos : Bool) (sub : Route) (hlen : 2 ≤ sub.length) (r : ℕ)
    (p : Point) : Prop :=
  let sLen := (startStubOffsets pos).length
  let L := sub.length - 1
  (∃ (k : ℕ) (hk : k < sLen),
    r = k ∧ p = placed sub[0] (sub[1].1 - sub[0].1, sub[1].2 -
      sub[0].2) (startStubOffsets pos)[k]) ∨
  (∃ (t : ℕ) (ht : 0 < t ∧ t < L),
    r = sLen + 6 * (t - 1) + 2 ∧ p = (18 * sub[t].1, 18 * sub[t].2)) ∨
  (∃ (t : ℕ) (ht : 0 < t ∧ t < L) (m : Fin 3),
    r = sLen + 6 * (t - 1) + 3 + m.1 ∧
    p = placed sub[t] (sub[t + 1].1 - sub[t].1, sub[t + 1].2 - sub[t].2)
      (3 * (m.1 + 1 : ℤ), 0)) ∨
  (∃ (t : ℕ) (ht : 0 < t ∧ t < L) (m : Fin 2),
    r = sLen + 6 * (t - 1) + m.1 ∧
    p = placed sub[t] (sub[t - 1].1 - sub[t].1, sub[t - 1].2 - sub[t].2)
      (6 - 3 * (m.1 : ℤ), 0)) ∨
  (∃ m : Fin 2,
    r = sLen + 6 * (L - 1) + m.1 ∧
    p = placed sub[L] (sub[L - 1].1 - sub[L].1, sub[L - 1].2 - sub[L].2)
      (6 - 2 * (m.1 : ℤ), 0))

private theorem fin2_mem_6341a (m : Fin 2) : 6 - 3 * (m.1 : ℤ) ∈ ([6, 4, 3, 1] : List ℤ) := by
  have hm : m.1 = 0 ∨ m.1 = 1 := by omega
  rcases hm with h | h <;> rw [h] <;> decide

private theorem fin2_mem_6341b (m : Fin 2) : 6 - 2 * (m.1 : ℤ) ∈ ([6, 4, 3, 1] : List ℤ) := by
  have hm : m.1 = 0 ∨ m.1 = 1 := by omega
  rcases hm with h | h <;> rw [h] <;> decide

private theorem fin2_mem_63 (m : Fin 2) : 6 - 3 * (m.1 : ℤ) ∈ ([6, 3] : List ℤ) := by
  have hm : m.1 = 0 ∨ m.1 = 1 := by omega
  rcases hm with h | h <;> rw [h] <;> decide

private theorem fin2_mem_64 (m : Fin 2) : 6 - 2 * (m.1 : ℤ) ∈ ([6, 4] : List ℤ) := by
  have hm : m.1 = 0 ∨ m.1 = 1 := by omega
  rcases hm with h | h <;> rw [h] <;> decide

private theorem fin3_mem_369 (m : Fin 3) : 3 * (m.1 + 1 : ℤ) ∈ ([3, 6, 9] : List ℤ) := by
  have hm : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2 := by omega
  rcases hm with h | h | h <;> rw [h] <;> decide

private theorem fin2_box_63 (m : Fin 2) : inHalfBox (6 - 3 * (m.1 : ℤ), 0) :=
  axial_inHalfBox (by have := m.2; omega)

private theorem fin2_box_64 (m : Fin 2) : inHalfBox (6 - 2 * (m.1 : ℤ), 0) :=
  axial_inHalfBox (by have := m.2; omega)

private theorem fin3_box_369 (m : Fin 3) : inHalfBox (3 * (m.1 + 1 : ℤ), 0) :=
  axial_inHalfBox (by have := m.2; omega)

/-- Separation between a half-edge box at `g₁` and a grid corner `18 • g₂` at `g₂ ≠ g₁`. -/
theorem sixteen_le_intDistSq_halfBox_corner {g₁ g₂ u₁ p₁ : Point}
    (hu₁ : UnitVector u₁) (hp₁ : inHalfBox p₁) (hg : g₁ ≠ g₂) :
    16 ≤ intDistSq (placed g₁ u₁ p₁) (18 * g₂.1, 18 * g₂.2) := by
  have h := sixteen_le_intDistSq_halfBox_vertexBox (q := (0, 0)) hu₁ hp₁ (by decide) hg
  simpa only [add_zero] using h

/-- Separation between a grid corner `18 • g₁` and a `[-4, 4]²` vertex box at `g₂ ≠ g₁`. -/
theorem sixteen_le_intDistSq_corner_vertexBox {g₁ g₂ q : Point}
    (hq : -4 ≤ q.1 ∧ q.1 ≤ 4 ∧ -4 ≤ q.2 ∧ q.2 ≤ 4) (hg : g₁ ≠ g₂) :
    16 ≤ intDistSq (18 * g₁.1, 18 * g₁.2) (18 * g₂.1 + q.1, 18 * g₂.2 + q.2) := by
  have h := sixteen_le_intDistSq_vertexBoxes (g₁ := g₁) (q₁ := (0, 0)) (by decide) hq hg
  simpa only [add_zero] using h

/-- Separation between distinct grid corners `18 • g₁` and `18 • g₂` (`g₁ ≠ g₂`). -/
theorem sixteen_le_intDistSq_corners {g₁ g₂ : Point} (hg : g₁ ≠ g₂) :
    16 ≤ intDistSq (18 * g₁.1, 18 * g₁.2) (18 * g₂.1, 18 * g₂.2) := by
  have h := sixteen_le_intDistSq_corner_vertexBox (g₂ := g₂) (q := (0, 0)) (by decide) hg
  simpa only [add_zero] using h

/-- Non-consecutive slots `r + 1 < s` in `wireChain pos sub` satisfy `16 ≤ intDistSq p q`. -/
private theorem wireChain_nonadj_of_slots {pos : Bool} {sub : Route}
    (hlen : 2 ≤ sub.length) (hnd : sub.Nodup)
    (hstep_unit : ∀ t (ht : t < sub.length - 1),
      UnitVector ((sub[t + 1]'(by omega)).1 - (sub[t]'(by omega)).1,
        (sub[t + 1]'(by omega)).2 - (sub[t]'(by omega)).2))
    {r s : ℕ} {p q : Point} (hrs : r + 1 < s)
    (hpr : IsWireSlot pos sub hlen r p) (hqs : IsWireSlot pos sub hlen s q) :
    16 ≤ intDistSq p q := by
  dsimp only [IsWireSlot] at hpr hqs
  have hsLen_pos : 2 ≤ (startStubOffsets pos).length := by cases pos <;> decide
  have hmk_eq : ∀ {a b : Point}, a = b → a.1 = b.1 ∧ a.2 = b.2 :=
    fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hu_bwd : ∀ t (ht : 0 < t ∧ t ≤ sub.length - 1),
      UnitVector ((sub[t - 1]'(by omega)).1 - (sub[t]'(by omega)).1,
        (sub[t - 1]'(by omega)).2 - (sub[t]'(by omega)).2) := fun t ht ↦ by
    have hneg := unitVector_neg (hstep_unit (t - 1) (by omega))
    have helem : sub[t - 1 + 1]'(by omega) = sub[t]'(by omega) := getElem_eq_of_idx_eq _ (by omega)
    rw [helem] at hneg
    simpa only [neg_sub] using hneg
  have hopp_placed : ∀ t (ht : t < sub.length - 1) (x : ℤ),
      placed (sub[t + 1]'(by omega))
        ((sub[t]'(by omega)).1 - (sub[t + 1]'(by omega)).1,
         (sub[t]'(by omega)).2 - (sub[t + 1]'(by omega)).2) (x, 0) =
      placed (sub[t]'(by omega))
        ((sub[t + 1]'(by omega)).1 - (sub[t]'(by omega)).1,
         (sub[t + 1]'(by omega)).2 - (sub[t]'(by omega)).2) (18 - x, 0) :=
    fun t ht x ↦ placed_rev_step (hstep_unit t ht) x
  have hopp_start : ∀ (x : ℤ),
      placed (sub[1]'(by omega))
        ((sub[0]'(by omega)).1 - (sub[1]'(by omega)).1,
         (sub[0]'(by omega)).2 - (sub[1]'(by omega)).2) (x, 0) =
      placed ((sub[0]'(by omega)).1 + ((sub[1]'(by omega)).1 - (sub[0]'(by omega)).1),
          (sub[0]'(by omega)).2 + ((sub[1]'(by omega)).2 - (sub[0]'(by omega)).2))
        (-((sub[1]'(by omega)).1 - (sub[0]'(by omega)).1),
         -((sub[1]'(by omega)).2 - (sub[0]'(by omega)).2)) (x, 0) := fun x ↦
    congrArg₂ (placed · · (x, 0)) (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))
  have hsub_ne : ∀ (i j : ℕ) (hi : i ≤ sub.length - 1) (hj : j ≤ sub.length - 1), i ≠ j →
      (sub[i]'(by omega)) ≠ (sub[j]'(by omega)) :=
    fun _ _ _ _ h ↦ hnd.getElem_inj_iff.not.mpr h
  have hnot_opp_fwd_fwd : ∀ {t₁ t₂ : ℕ} (ht₁ : t₁ < sub.length - 1) (ht₂ : t₂ < sub.length - 1),
      ¬((sub[t₂]'(by omega)) =
          ((sub[t₁]'(by omega)).1 + ((sub[t₁ + 1]'(by omega)).1 - (sub[t₁]'(by omega)).1),
           (sub[t₁]'(by omega)).2 + ((sub[t₁ + 1]'(by omega)).2 - (sub[t₁]'(by omega)).2)) ∧
        ((sub[t₂ + 1]'(by omega)).1 - (sub[t₂]'(by omega)).1,
         (sub[t₂ + 1]'(by omega)).2 - (sub[t₂]'(by omega)).2) =
        (-((sub[t₁ + 1]'(by omega)).1 - (sub[t₁]'(by omega)).1),
         -((sub[t₁ + 1]'(by omega)).2 - (sub[t₁]'(by omega)).2))) := by
    rintro t₁ t₂ ht₁ ht₂ ⟨hg, hu⟩
    obtain ⟨hg1, hg2⟩ := hmk_eq hg
    have ht : t₂ = t₁ + 1 := hnd.getElem_inj_iff.mp (Prod.ext (by omega) (by omega))
    subst ht
    obtain ⟨hu1, hu2⟩ := Prod.mk.inj hu
    have hback : (sub[t₁ + 1 + 1]'(by omega)) = (sub[t₁]'(by omega)) :=
      Prod.ext (by omega) (by omega)
    exact (by omega : t₁ + 1 + 1 ≠ t₁) (hnd.getElem_inj_iff.mp hback)
  have hnot_opp_bwd_bwd : ∀ {t₁ t₂ : ℕ}
      (ht₁ : 0 < t₁ ∧ t₁ ≤ sub.length - 1) (ht₂ : 0 < t₂ ∧ t₂ ≤ sub.length - 1),
      ¬((sub[t₂]'(by omega)) =
          ((sub[t₁]'(by omega)).1 + ((sub[t₁ - 1]'(by omega)).1 - (sub[t₁]'(by omega)).1),
           (sub[t₁]'(by omega)).2 + ((sub[t₁ - 1]'(by omega)).2 - (sub[t₁]'(by omega)).2)) ∧
        ((sub[t₂ - 1]'(by omega)).1 - (sub[t₂]'(by omega)).1,
         (sub[t₂ - 1]'(by omega)).2 - (sub[t₂]'(by omega)).2) =
        (-((sub[t₁ - 1]'(by omega)).1 - (sub[t₁]'(by omega)).1),
         -((sub[t₁ - 1]'(by omega)).2 - (sub[t₁]'(by omega)).2))) := by
    rintro t₁ t₂ ht₁ ht₂ ⟨hg, hu⟩
    obtain ⟨hg1, hg2⟩ := hmk_eq hg
    have ht : t₂ = t₁ - 1 := hnd.getElem_inj_iff.mp (Prod.ext (by omega) (by omega))
    obtain ⟨hu1, hu2⟩ := Prod.mk.inj hu
    have hback : (sub[t₂ - 1]'(by omega)) = (sub[t₁]'(by omega)) :=
      Prod.ext (by linarith) (by linarith)
    have : t₂ - 1 = t₁ := hnd.getElem_inj_iff.mp hback
    omega
  have hopp_fwd_bwd_imp : ∀ {t₁ t₂ : ℕ}
      (ht₁ : t₁ < sub.length - 1) (ht₂ : 0 < t₂ ∧ t₂ ≤ sub.length - 1),
      ((sub[t₂]'(by omega)) =
          ((sub[t₁]'(by omega)).1 + ((sub[t₁ + 1]'(by omega)).1 - (sub[t₁]'(by omega)).1),
           (sub[t₁]'(by omega)).2 + ((sub[t₁ + 1]'(by omega)).2 - (sub[t₁]'(by omega)).2)) ∧
        ((sub[t₂ - 1]'(by omega)).1 - (sub[t₂]'(by omega)).1,
         (sub[t₂ - 1]'(by omega)).2 - (sub[t₂]'(by omega)).2) =
        (-((sub[t₁ + 1]'(by omega)).1 - (sub[t₁]'(by omega)).1),
         -((sub[t₁ + 1]'(by omega)).2 - (sub[t₁]'(by omega)).2))) →
      t₂ = t₁ + 1 := by
    rintro t₁ t₂ ht₁ ht₂ ⟨hg, _⟩
    obtain ⟨hg1, hg2⟩ := hmk_eq hg
    exact hnd.getElem_inj_iff.mp (Prod.ext (by omega) (by omega))
  have hturn_ne : ∀ t (ht : 0 < t ∧ t < sub.length - 1),
      ((sub[t - 1]'(by omega)).1 - (sub[t]'(by omega)).1,
       (sub[t - 1]'(by omega)).2 - (sub[t]'(by omega)).2) ≠
      ((sub[t + 1]'(by omega)).1 - (sub[t]'(by omega)).1,
       (sub[t + 1]'(by omega)).2 - (sub[t]'(by omega)).2) := by
    intro t ht heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hsame : (sub[t - 1]'(by omega)) = (sub[t + 1]'(by omega)) :=
      Prod.ext (by omega) (by omega)
    exact (by omega : t - 1 ≠ t + 1) (hnd.getElem_inj_iff.mp hsame)
  rcases hpr with
    ⟨k, hk, hr_eq, rfl⟩ | ⟨t, ht, hr_eq, rfl⟩ | ⟨t, ht, m, hr_eq, rfl⟩ |
    ⟨t, ht, m, hr_eq, rfl⟩ | ⟨m, hr_eq, rfl⟩ <;>
  rcases hqs with
    ⟨k', hk', hs_eq, rfl⟩ | ⟨t', ht', hs_eq, rfl⟩ | ⟨t', ht', m', hs_eq, rfl⟩ |
    ⟨t', ht', m', hs_eq, rfl⟩ | ⟨m', hs_eq, rfl⟩
  · exact startStub_internal sub[0] (hstep_unit 0 (by omega)) pos hk hk' (by omega)
  · exact sixteen_le_intDistSq_halfBox_corner (hstep_unit 0 (by omega))
      (startStub_inHalfBox pos (List.getElem_mem hk))
      (hsub_ne 0 t' (by omega) ht'.2.le (by omega))
  · exact sixteen_le_intDistSq_halfBox (hstep_unit 0 (by omega)) (hstep_unit t' ht'.2)
      (startStub_inHalfBox pos (List.getElem_mem hk)) (fin3_box_369 m')
      (hsub_ne 0 t' (by omega) ht'.2.le (by omega)) (hnot_opp_fwd_fwd (by omega) ht'.2)
  · by_cases ht1 : t' = 1
    · subst ht1
      have hnot : ¬(k + 1 = (startStubOffsets pos).length ∧ (6 - 3 * (m'.1 : ℤ)) = 6) := by
        have hm := m'.2; omega
      have hiff := startStub_vs_oppHalf sub[0] (hstep_unit 0 (by omega)) pos hk (fin2_mem_6341a m')
      simp only [Nat.sub_self, hopp_start]
      exact not_lt.mp (hiff.not.mpr hnot)
    · exact sixteen_le_intDistSq_halfBox (hstep_unit 0 (by omega))
        (hu_bwd t' ⟨ht'.1, ht'.2.le⟩) (startStub_inHalfBox pos (List.getElem_mem hk))
        (fin2_box_63 m') (hsub_ne 0 t' (by omega) ht'.2.le (by omega))
        (fun h ↦ ht1 (hopp_fwd_bwd_imp (by omega) ⟨ht'.1, ht'.2.le⟩ h))
  · by_cases hL_one : sub.length - 1 = 1
    · have hnot : ¬(k + 1 = (startStubOffsets pos).length ∧ (6 - 2 * (m'.1 : ℤ)) = 6) := by
        have hm := m'.2; omega
      have hiff := startStub_vs_oppHalf sub[0] (hstep_unit 0 (by omega)) pos hk (fin2_mem_6341b m')
      have hre1 : sub[sub.length - 1] = sub[1]'(by omega) := getElem_eq_of_idx_eq _ hL_one
      have hre0 : sub[sub.length - 1 - 1] = sub[0]'(by omega) := getElem_eq_of_idx_eq _ (by omega)
      rw [hre1, hre0, hopp_start]
      exact not_lt.mp (hiff.not.mpr hnot)
    · exact sixteen_le_intDistSq_halfBox (hstep_unit 0 (by omega))
        (hu_bwd (sub.length - 1) ⟨by omega, le_rfl⟩) (startStub_inHalfBox pos (List.getElem_mem hk))
        (fin2_box_64 m') (hsub_ne 0 (sub.length - 1) (by omega) le_rfl (by omega))
        (fun h ↦ hL_one (hopp_fwd_bwd_imp (by omega) ⟨by omega, le_rfl⟩ h))
  · omega
  · exact sixteen_le_intDistSq_corners (hsub_ne t t' ht.2.le ht'.2.le (by omega))
  · by_cases htt : t = t'
    · subst htt
      rw [intDistSq_corner_ray (hstep_unit t ht.2)]
      have hm : m'.1 = 1 ∨ m'.1 = 2 := by have := m'.2; omega
      rcases hm with h | h <;> rw [h] <;> norm_num
    · rw [intDistSq_symm]
      exact sixteen_le_intDistSq_halfBox_corner (hstep_unit t' ht'.2) (fin3_box_369 m')
        (hsub_ne t' t ht'.2.le ht.2.le (Ne.symm htt))
  · rw [intDistSq_symm]
    exact sixteen_le_intDistSq_halfBox_corner (hu_bwd t' ⟨ht'.1, ht'.2.le⟩) (fin2_box_63 m')
      (hsub_ne t' t ht'.2.le ht.2.le (by omega))
  · rw [intDistSq_symm]
    exact sixteen_le_intDistSq_halfBox_corner (hu_bwd (sub.length - 1) ⟨by omega, le_rfl⟩)
      (fin2_box_64 m') (hsub_ne (sub.length - 1) t le_rfl ht.2.le (by omega))
  · omega
  · exact sixteen_le_intDistSq_halfBox_corner (hstep_unit t ht.2) (fin3_box_369 m)
      (hsub_ne t t' ht.2.le ht'.2.le (by omega))
  · by_cases htt : t = t'
    · subst htt
      rw [intDistSq_placed_ray (hstep_unit t ht.2)]
      have hm : m.1 = 0 ∧ m'.1 = 2 := by have := m.2; have := m'.2; omega
      rw [hm.1, hm.2]; norm_num
    · exact sixteen_le_intDistSq_halfBox (hstep_unit t ht.2) (hstep_unit t' ht'.2)
        (fin3_box_369 m) (fin3_box_369 m')
        (hsub_ne t t' ht.2.le ht'.2.le htt) (hnot_opp_fwd_fwd ht.2 ht'.2)
  · by_cases htt : t' = t + 1
    · subst htt
      simp only [Nat.add_sub_cancel]
      rw [hopp_placed t ht.2, intDistSq_placed_ray (hstep_unit t ht.2)]
      have ha : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2 := by omega
      have hb : m'.1 = 0 ∨ m'.1 = 1 := by omega
      have hnot : ¬(m.1 = 2 ∧ m'.1 = 0) := by omega
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb <;>
        first | exact (hnot ⟨ha, hb⟩).elim | (rw [ha, hb]; norm_num)
    · exact sixteen_le_intDistSq_halfBox (hstep_unit t ht.2) (hu_bwd t' ⟨ht'.1, ht'.2.le⟩)
        (fin3_box_369 m) (fin2_box_63 m')
        (hsub_ne t t' ht.2.le ht'.2.le (by omega))
        (fun h ↦ htt (hopp_fwd_bwd_imp ht.2 ⟨ht'.1, ht'.2.le⟩ h))
  · by_cases htt : sub.length - 1 = t + 1
    · have hre1 : sub[sub.length - 1] = sub[t + 1]'(by omega) := getElem_eq_of_idx_eq _ htt
      have hre0 : sub[sub.length - 1 - 1] = sub[t]'(by omega) := getElem_eq_of_idx_eq _ (by omega)
      rw [hre1, hre0, hopp_placed t ht.2, intDistSq_placed_ray (hstep_unit t ht.2)]
      have ha : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2 := by omega
      have hb : m'.1 = 0 ∨ m'.1 = 1 := by omega
      have hnot : ¬(m.1 = 2 ∧ m'.1 = 0) := by omega
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb <;>
        first | exact (hnot ⟨ha, hb⟩).elim | (rw [ha, hb]; norm_num)
    · exact sixteen_le_intDistSq_halfBox (hstep_unit t ht.2)
        (hu_bwd (sub.length - 1) ⟨by omega, le_rfl⟩)
        (fin3_box_369 m) (fin2_box_64 m')
        (hsub_ne t (sub.length - 1) ht.2.le le_rfl (by omega))
        (fun h ↦ htt (hopp_fwd_bwd_imp ht.2 ⟨by omega, le_rfl⟩ h))
  · omega
  · by_cases htt : t = t'
    · subst htt
      have hm0 : m.1 = 0 := by omega
      rw [intDistSq_symm, intDistSq_corner_ray (hu_bwd t ⟨ht.1, ht.2.le⟩), hm0]; norm_num
    · exact sixteen_le_intDistSq_halfBox_corner (hu_bwd t ⟨ht.1, ht.2.le⟩) (fin2_box_63 m)
        (hsub_ne t t' ht.2.le ht'.2.le htt)
  · by_cases htt : t = t'
    · subst htt
      exact corner_turn_sep sub[t] (hu_bwd t ⟨ht.1, ht.2.le⟩) (hstep_unit t ht.2)
        (hturn_ne t ht) (fin2_mem_63 m) (fin3_mem_369 m')
    · rw [intDistSq_symm]
      exact sixteen_le_intDistSq_halfBox (hstep_unit t' ht'.2) (hu_bwd t ⟨ht.1, ht.2.le⟩)
        (fin3_box_369 m') (fin2_box_63 m)
        (hsub_ne t' t ht'.2.le ht.2.le (Ne.symm htt))
        (fun h ↦ (by omega : t ≠ t' + 1) (hopp_fwd_bwd_imp ht'.2 ⟨ht.1, ht.2.le⟩ h))
  · have htt : t ≠ t' := by have := m.2; have := m'.2; omega
    exact sixteen_le_intDistSq_halfBox (hu_bwd t ⟨ht.1, ht.2.le⟩) (hu_bwd t' ⟨ht'.1, ht'.2.le⟩)
      (fin2_box_63 m) (fin2_box_63 m')
      (hsub_ne t t' ht.2.le ht'.2.le htt)
      (hnot_opp_bwd_bwd ⟨ht.1, ht.2.le⟩ ⟨ht'.1, ht'.2.le⟩)
  · exact sixteen_le_intDistSq_halfBox (hu_bwd t ⟨ht.1, ht.2.le⟩)
      (hu_bwd (sub.length - 1) ⟨by omega, le_rfl⟩)
      (fin2_box_63 m) (fin2_box_64 m')
      (hsub_ne t (sub.length - 1) ht.2.le le_rfl (by omega))
      (hnot_opp_bwd_bwd ⟨ht.1, ht.2.le⟩ ⟨by omega, le_rfl⟩)
  · omega
  · have := m.2; omega
  · have := m.2; omega
  · have := m.2; omega
  · have := m.2; have := m'.2; omega

/-- Clause-point interaction: `intDistSq p cPt < 16` iff `r = sLen + 6 * (L - 1) + 1`. -/
private theorem wireChain_clause_iff_of_slot {pos : Bool} {sub : Route}
    (hlen : 2 ≤ sub.length) (hnd : sub.Nodup)
    (hstep_unit : ∀ t (ht : t < sub.length - 1),
      UnitVector ((sub[t + 1]'(by omega)).1 - (sub[t]'(by omega)).1,
        (sub[t + 1]'(by omega)).2 - (sub[t]'(by omega)).2))
    {r : ℕ} {p : Point} (hpr : IsWireSlot pos sub hlen r p) :
    let L := sub.length - 1
    intDistSq p
      (placed sub[L] (sub[L - 1].1 - sub[L].1, sub[L - 1].2 - sub[L].2) (1, 0)) < 16 ↔
      r = (startStubOffsets pos).length + 6 * (L - 1) + 1 := by
  dsimp only [IsWireSlot] at hpr ⊢
  have hmk_eq : ∀ {a b : Point}, a = b → a.1 = b.1 ∧ a.2 = b.2 :=
    fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hu_bwd : ∀ t (ht : 0 < t ∧ t ≤ sub.length - 1),
      UnitVector ((sub[t - 1]'(by omega)).1 - (sub[t]'(by omega)).1,
        (sub[t - 1]'(by omega)).2 - (sub[t]'(by omega)).2) := fun t ht ↦ by
    have hneg := unitVector_neg (hstep_unit (t - 1) (by omega))
    have helem : sub[t - 1 + 1]'(by omega) = sub[t]'(by omega) := getElem_eq_of_idx_eq _ (by omega)
    rw [helem] at hneg
    simpa only [neg_sub] using hneg
  have hsub_ne : ∀ (i j : ℕ) (hi : i ≤ sub.length - 1) (hj : j ≤ sub.length - 1), i ≠ j →
      (sub[i]'(by omega)) ≠ (sub[j]'(by omega)) :=
    fun _ _ _ _ h ↦ hnd.getElem_inj_iff.not.mpr h
  have hopp_fwd_bwd_imp : ∀ {t₁ t₂ : ℕ}
      (ht₁ : t₁ < sub.length - 1) (ht₂ : 0 < t₂ ∧ t₂ ≤ sub.length - 1),
      ((sub[t₂]'(by omega)) =
          ((sub[t₁]'(by omega)).1 + ((sub[t₁ + 1]'(by omega)).1 - (sub[t₁]'(by omega)).1),
           (sub[t₁]'(by omega)).2 + ((sub[t₁ + 1]'(by omega)).2 - (sub[t₁]'(by omega)).2)) ∧
        ((sub[t₂ - 1]'(by omega)).1 - (sub[t₂]'(by omega)).1,
         (sub[t₂ - 1]'(by omega)).2 - (sub[t₂]'(by omega)).2) =
        (-((sub[t₁ + 1]'(by omega)).1 - (sub[t₁]'(by omega)).1),
         -((sub[t₁ + 1]'(by omega)).2 - (sub[t₁]'(by omega)).2))) →
      t₂ = t₁ + 1 := by
    rintro t₁ t₂ ht₁ ht₂ ⟨hg, _⟩
    obtain ⟨hg1, hg2⟩ := hmk_eq hg
    exact hnd.getElem_inj_iff.mp (Prod.ext (by omega) (by omega))
  have hnot_opp_bwd_bwd : ∀ {t₁ t₂ : ℕ}
      (ht₁ : 0 < t₁ ∧ t₁ ≤ sub.length - 1) (ht₂ : 0 < t₂ ∧ t₂ ≤ sub.length - 1),
      ¬((sub[t₂]'(by omega)) =
          ((sub[t₁]'(by omega)).1 + ((sub[t₁ - 1]'(by omega)).1 - (sub[t₁]'(by omega)).1),
           (sub[t₁]'(by omega)).2 + ((sub[t₁ - 1]'(by omega)).2 - (sub[t₁]'(by omega)).2)) ∧
        ((sub[t₂ - 1]'(by omega)).1 - (sub[t₂]'(by omega)).1,
         (sub[t₂ - 1]'(by omega)).2 - (sub[t₂]'(by omega)).2) =
        (-((sub[t₁ - 1]'(by omega)).1 - (sub[t₁]'(by omega)).1),
         -((sub[t₁ - 1]'(by omega)).2 - (sub[t₁]'(by omega)).2))) := by
    rintro t₁ t₂ ht₁ ht₂ ⟨hg, hu⟩
    obtain ⟨hg1, hg2⟩ := hmk_eq hg
    have ht : t₂ = t₁ - 1 := hnd.getElem_inj_iff.mp (Prod.ext (by omega) (by omega))
    obtain ⟨hu1, hu2⟩ := Prod.mk.inj hu
    have hback : (sub[t₂ - 1]'(by omega)) = (sub[t₁]'(by omega)) :=
      Prod.ext (by linarith) (by linarith)
    have : t₂ - 1 = t₁ := hnd.getElem_inj_iff.mp hback
    omega
  rcases hpr with
    ⟨k, hk, hr_eq, rfl⟩ | ⟨t, ht, hr_eq, rfl⟩ | ⟨t, ht, m, hr_eq, rfl⟩ |
    ⟨t, ht, m, hr_eq, rfl⟩ | ⟨m, hr_eq, rfl⟩
  · have hge : 16 ≤ intDistSq
        (placed sub[0] (sub[1].1 - sub[0].1, sub[1].2 - sub[0].2) (startStubOffsets pos)[k])
        (placed sub[sub.length - 1]
          (sub[sub.length - 1 - 1].1 - sub[sub.length - 1].1,
           sub[sub.length - 1 - 1].2 - sub[sub.length - 1].2) (1, 0)) := by
      by_cases hL_one : sub.length - 1 = 1
      · have hiff := startStub_vs_oppHalf sub[0] (hstep_unit 0 (by omega)) pos hk
          (x := 1) (by decide)
        have hre1 : sub[sub.length - 1] = sub[1]'(by omega) := getElem_eq_of_idx_eq _ hL_one
        have hre0 : sub[sub.length - 1 - 1] = sub[0]'(by omega) := getElem_eq_of_idx_eq _ (by omega)
        have hpl : placed sub[1] (sub[0].1 - sub[1].1, sub[0].2 - sub[1].2) (1, 0) =
            placed (sub[0].1 + (sub[1].1 - sub[0].1), sub[0].2 + (sub[1].2 - sub[0].2))
              (-(sub[1].1 - sub[0].1), -(sub[1].2 - sub[0].2)) (1, 0) :=
          congrArg₂ (placed · · (1, 0)) (Prod.ext (by omega) (by omega))
            (Prod.ext (by omega) (by omega))
        rw [hre1, hre0, hpl]
        exact not_lt.mp fun hlt ↦ absurd (hiff.mp hlt).2 (by norm_num)
      · exact sixteen_le_intDistSq_halfBox (hstep_unit 0 (by omega))
          (hu_bwd (sub.length - 1) ⟨by omega, le_rfl⟩)
          (startStub_inHalfBox pos (List.getElem_mem hk)) cPt_inHalfBox
          (hsub_ne 0 (sub.length - 1) (by omega) le_rfl (by omega))
          (fun h ↦ hL_one (hopp_fwd_bwd_imp (by omega) ⟨by omega, le_rfl⟩ h))
    exact ⟨fun hlt ↦ (not_lt_of_ge hge hlt).elim, fun _ ↦ by omega⟩
  · rw [intDistSq_symm]
    have hge := sixteen_le_intDistSq_halfBox_corner (hu_bwd (sub.length - 1) ⟨by omega, le_rfl⟩)
      cPt_inHalfBox (hsub_ne (sub.length - 1) t le_rfl ht.2.le (by omega))
    exact ⟨fun hlt ↦ (not_lt_of_ge hge hlt).elim, fun _ ↦ by omega⟩
  · have hge : 16 ≤ intDistSq
        (placed sub[t] (sub[t + 1].1 - sub[t].1, sub[t + 1].2 - sub[t].2)
          (3 * (m.1 + 1 : ℤ), 0))
        (placed sub[sub.length - 1]
          (sub[sub.length - 1 - 1].1 - sub[sub.length - 1].1,
           sub[sub.length - 1 - 1].2 - sub[sub.length - 1].2) (1, 0)) := by
      by_cases htt : sub.length - 1 = t + 1
      · have hre1 : sub[sub.length - 1] = sub[t + 1]'(by omega) := getElem_eq_of_idx_eq _ htt
        have hre0 : sub[sub.length - 1 - 1] = sub[t]'(by omega) := getElem_eq_of_idx_eq _ (by omega)
        rw [hre1, hre0, placed_rev_step (hstep_unit t ht.2) 1,
          intDistSq_placed_ray (hstep_unit t ht.2)]
        have ha : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2 := by omega
        rcases ha with ha | ha | ha <;> rw [ha] <;> norm_num
      · exact sixteen_le_intDistSq_halfBox (hstep_unit t ht.2)
          (hu_bwd (sub.length - 1) ⟨by omega, le_rfl⟩)
          (fin3_box_369 m) cPt_inHalfBox
          (hsub_ne t (sub.length - 1) ht.2.le le_rfl (by omega))
          (fun h ↦ htt (hopp_fwd_bwd_imp ht.2 ⟨by omega, le_rfl⟩ h))
    exact ⟨fun hlt ↦ (not_lt_of_ge hge hlt).elim, fun _ ↦ by have := m.2; omega⟩
  · have hge := sixteen_le_intDistSq_halfBox (hu_bwd t ⟨ht.1, ht.2.le⟩)
      (hu_bwd (sub.length - 1) ⟨by omega, le_rfl⟩)
      (fin2_box_63 m) cPt_inHalfBox
      (hsub_ne t (sub.length - 1) ht.2.le le_rfl (by omega))
      (hnot_opp_bwd_bwd ⟨ht.1, ht.2.le⟩ ⟨by omega, le_rfl⟩)
    exact ⟨fun hlt ↦ (not_lt_of_ge hge hlt).elim, fun _ ↦ by have := m.2; omega⟩
  · rw [intDistSq_placed_ray (hu_bwd (sub.length - 1) ⟨by omega, le_rfl⟩)]
    have hm : m.1 = 0 ∨ m.1 = 1 := by omega
    rcases hm with hm | hm <;> rw [hm] at hr_eq ⊢
    · exact ⟨fun h ↦ by norm_num at h, fun _ ↦ by omega⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ by norm_num⟩

/-- Classification of every point in `wireChain pos sub` by its geometric half-edge or interior
corner box, plus internal induced-path structure and clause-point boundary contacts. -/
theorem wireChain_geometry {pos : Bool} {sub : Route}
    (hlen : 2 ≤ sub.length) (hnd : sub.Nodup)
    (hunit : ∀ e ∈ sub.consecutivePairs, Orthogonal.length e.1 e.2 = 1) :
    let wc := wireChain pos sub
    let L := sub.length - 1
    let pv := sub[0]'(by omega)
    let p1 := sub[1]'(by omega)
    let pPrev := sub[L - 1]'(by omega)
    let pc := sub[L]'(by omega)
    let uStart : Point := (p1.1 - pv.1, p1.2 - pv.2)
    let uCl : Point := (pPrev.1 - pc.1, pPrev.2 - pc.2)
    let cPt : Point := placed pc uCl (1, 0)
    wc.length = 2 * wireHalfLen pos sub ∧
    0 < wc.length ∧
    (∀ r (hr : r + 1 < wc.length),
      0 < intDistSq wc[r] wc[r + 1] ∧ intDistSq wc[r] wc[r + 1] < 16) ∧
    (∀ r s (hr : r < wc.length) (hs : s < wc.length), r + 1 < s → 16 ≤ intDistSq wc[r] wc[s]) ∧
    (∀ r (hr : r < wc.length), intDistSq wc[r] cPt < 16 ↔ r = wc.length - 1) ∧
    (∀ r (hr : r < wc.length),
      (∃ (k : ℕ) (hk : k < (startStubOffsets pos).length),
        r = k ∧ r ≠ wc.length - 1 ∧ wc[r] = placed pv uStart (startStubOffsets pos)[k]) ∨
      (∃ (t : ℕ) (ht : 0 < t ∧ t < L),
        r ≠ 0 ∧ r ≠ wc.length - 1 ∧ wc[r] = (18 * sub[t].1, 18 * sub[t].2)) ∨
      (∃ (t : ℕ) (ht : 0 < t ∧ t < L) (x : ℤ),
        r ≠ 0 ∧ r ≠ wc.length - 1 ∧ x ∈ ([3, 6, 9] : List ℤ) ∧
        wc[r] = placed sub[t] (sub[t + 1].1 - sub[t].1, sub[t + 1].2 - sub[t].2) (x, 0)) ∨
      (∃ (t : ℕ) (ht : 0 < t ∧ t < L) (x : ℤ),
        r ≠ 0 ∧ r ≠ wc.length - 1 ∧ x ∈ ([6, 3] : List ℤ) ∧
        wc[r] = placed sub[t] (sub[t - 1].1 - sub[t].1, sub[t - 1].2 - sub[t].2) (x, 0)) ∨
      (∃ x ∈ ([6, 4] : List ℤ), r ≠ 0 ∧ wc[r] = placed pc uCl (x, 0))) := by
  dsimp only
  set L := sub.length - 1
  have hL_def : L = sub.length - 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hcp_len : sub.consecutivePairs.length = L := by
    simp only [List.consecutivePairs, List.length_zip, List.length_tail]
    omega
  have hcp_get : ∀ t (ht : t < sub.consecutivePairs.length),
      sub.consecutivePairs[t] = (sub[t]'(by omega), sub[t + 1]'(by omega)) := fun _ _ ↦ by
    simp only [List.consecutivePairs, List.getElem_zip, List.getElem_tail]
  have hstep_unit : ∀ t (ht : t < L),
      UnitVector (sub[t + 1].1 - sub[t].1, sub[t + 1].2 - sub[t].2) := fun t ht ↦ by
    have hmem : (sub[t], sub[t + 1]) ∈ sub.consecutivePairs :=
      hcp_get t (hcp_len ▸ ht) ▸ List.getElem_mem (hcp_len ▸ ht)
    exact unitVector_sub_of_length_one (hunit _ hmem)
  have hu_bwd : ∀ t (ht : 0 < t ∧ t ≤ L),
      UnitVector (sub[t - 1].1 - sub[t].1, sub[t - 1].2 - sub[t].2) := fun t ht ↦ by
    have hneg := unitVector_neg (hstep_unit (t - 1) (by omega))
    have helem : sub[t - 1 + 1]'(by omega) = sub[t]'(by omega) := getElem_eq_of_idx_eq _ (by omega)
    rw [helem] at hneg
    simpa only [neg_sub] using hneg
  have hhead_cp : sub.consecutivePairs.head? = some (sub[0], sub[1]) := by
    have hne : sub.consecutivePairs ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.head?_eq_some_head hne, List.head_eq_getElem, hcp_get 0 (by omega)]
  have hlast_cp : sub.consecutivePairs.getLast? = some (sub[L - 1], sub[L]) := by
    have hne : sub.consecutivePairs ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem,
      hcp_get (sub.consecutivePairs.length - 1) (by omega)]
    exact congrArg some (Prod.ext (getElem_eq_of_idx_eq _ (by omega))
      (getElem_eq_of_idx_eq _ (by omega)))
  set sLen := (startStubOffsets pos).length
  have hsLen_def : sLen = (startStubOffsets pos).length := rfl
  have hsLen_pos : 2 ≤ sLen := by rw [hsLen_def]; cases pos <;> decide
  let trChunk : ℕ → List Point := fun j ↦
    if hj : j < L - 1 then
      transitPoints (sub[j]'(by omega)) (sub[j + 1]'(by omega)) (sub[j + 2]'(by omega))
    else []
  have htrChunk_len : ∀ j < L - 1, (trChunk j).length = 6 := fun j hj ↦ by
    simp only [trChunk, hj, ↓reduceDIte, length_transitPoints]
  have htr_eq : sub.consecutivePairs.consecutivePairs.flatMap
      (fun p ↦ transitPoints p.1.1 p.1.2 p.2.2) = (List.range (L - 1)).flatMap trChunk := by
    have hcp2 : sub.consecutivePairs.consecutivePairs =
        (List.range (L - 1)).map fun j ↦
          if hj : j < L - 1 then
            ((sub[j]'(by omega), sub[j + 1]'(by omega)),
             (sub[j + 1]'(by omega), sub[j + 2]'(by omega)))
          else ((0, 0), (0, 0)) := by
      refine List.ext_getElem ?_ fun j hj1 hj2 ↦ ?_
      · simp only [List.consecutivePairs, List.length_zip, List.length_tail, List.length_map,
          List.length_range]
        omega
      · simp only [List.length_map, List.length_range] at hj2
        simp only [List.getElem_map, List.getElem_range, hj2, ↓reduceDIte]
        have h1 : sub.consecutivePairs.consecutivePairs[j] =
            (sub.consecutivePairs[j]'(by omega), sub.consecutivePairs[j + 1]'(by omega)) := by
          simp only [List.consecutivePairs, List.getElem_zip, List.getElem_tail]
        rw [h1, hcp_get j (by omega), hcp_get (j + 1) (by omega)]
    rw [hcp2, List.flatMap_map]
    refine List.flatMap_congr fun j hj ↦ ?_
    have hj' := List.mem_range.mp hj
    simp only [trChunk, hj', ↓reduceDIte]
  have hwc_eq : wireChain pos sub =
      startStubPoints pos sub[0] sub[1] ++
        (List.range (L - 1)).flatMap trChunk ++
        endStubPoints sub[L - 1] sub[L] := by
    rw [wireChain_eq_append hhead_cp hlast_cp, htr_eq]
  have htr_len : ((List.range (L - 1)).flatMap trChunk).length = 6 * (L - 1) := by
    rw [List.length_flatMap]
    have h6 : List.map (fun j ↦ (trChunk j).length) (List.range (L - 1)) =
        List.replicate (L - 1) 6 := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_range,
        List.length_replicate]) fun j hj1 hj2 ↦ ?_
      simp only [List.length_replicate] at hj2
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, htrChunk_len j hj2]
    rw [h6, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hsl : (startStubPoints pos sub[0] sub[1]).length = sLen :=
    length_startStubPoints pos sub[0] sub[1]
  have hwc_len : (wireChain pos sub).length = sLen + 6 * (L - 1) + 2 := by
    simp only [hwc_eq, List.length_append, hsl, htr_len, length_endStubPoints]
  have hget_start : ∀ r (hr : r < sLen),
      (wireChain pos sub)[r]'(by omega) =
        placed sub[0] (sub[1].1 - sub[0].1, sub[1].2 - sub[0].2) (startStubOffsets pos)[r] := by
    intro r hr
    simp only [hwc_eq]
    rw [List.getElem_append_left (by simp only [List.length_append, hsl, htr_len]; omega),
      List.getElem_append_left (by rw [hsl]; exact hr)]
    exact getElem_startStubPoints pos sub[0] sub[1] hr
  have hget_tr : ∀ idx (hidx : idx < 6 * (L - 1)),
      (wireChain pos sub)[sLen + idx]'(by omega) =
        (transitPoints (sub[idx / 6]'(by omega)) (sub[idx / 6 + 1]'(by omega))
          (sub[idx / 6 + 2]'(by omega)))[idx % 6]'(by
            rw [length_transitPoints]; omega) := by
    intro idx hidx
    simp only [hwc_eq]
    rw [List.getElem_append_left (by rw [List.length_append, hsl, htr_len]; omega),
      List.getElem_append_right (by rw [hsl]; omega)]
    simp only [hsl, Nat.add_sub_cancel_left]
    have heq := getElem_range_flatMap_six (L - 1) trChunk htrChunk_len htr_len idx hidx
    have hdiv : idx / 6 < L - 1 := by omega
    simpa only [trChunk, hdiv, ↓reduceDIte] using heq
  have hget_tr_jm : ∀ (j m : ℕ) (hj : j < L - 1) (hm : m < 6),
      (wireChain pos sub)[sLen + (6 * j + m)]'(by omega) =
        (transitPoints (sub[j]'(by omega)) (sub[j + 1]'(by omega))
          (sub[j + 2]'(by omega)))[m]'(by rw [length_transitPoints]; exact hm) := by
    intro j m hj hm
    have h := hget_tr (6 * j + m) (by omega)
    have hd : (6 * j + m) / 6 = j := by omega
    have hr : (6 * j + m) % 6 = m := by omega
    simpa only [hd, hr] using h
  have hget_end0 : (wireChain pos sub)[sLen + 6 * (L - 1)]'(by omega) =
      placed sub[L] (sub[L - 1].1 - sub[L].1, sub[L - 1].2 - sub[L].2) (6, 0) := by
    simp only [hwc_eq]
    have hpre : (startStubPoints pos sub[0] sub[1] ++
        (List.range (L - 1)).flatMap trChunk).length = sLen + 6 * (L - 1) := by
      simp only [List.length_append, hsl, htr_len]
    rw [List.getElem_append_right (by rw [hpre])]
    simp only [hpre, Nat.sub_self, getElem_endStubPoints_zero]
  have hget_end1 : (wireChain pos sub)[sLen + 6 * (L - 1) + 1]'(by omega) =
      placed sub[L] (sub[L - 1].1 - sub[L].1, sub[L - 1].2 - sub[L].2) (4, 0) := by
    simp only [hwc_eq]
    have hpre : (startStubPoints pos sub[0] sub[1] ++
        (List.range (L - 1)).flatMap trChunk).length = sLen + 6 * (L - 1) := by
      simp only [List.length_append, hsl, htr_len]
    rw [List.getElem_append_right (by rw [hpre]; omega)]
    have hsub1 : sLen + 6 * (L - 1) + 1 - (sLen + 6 * (L - 1)) = 1 := by omega
    simp only [hpre, hsub1, getElem_endStubPoints_one]
  have hopp_placed : ∀ t (ht : t < L) (x : ℤ),
      placed (sub[t + 1]'(by omega))
        ((sub[t]'(by omega)).1 - (sub[t + 1]'(by omega)).1,
         (sub[t]'(by omega)).2 - (sub[t + 1]'(by omega)).2) (x, 0) =
      placed (sub[t]'(by omega))
        ((sub[t + 1]'(by omega)).1 - (sub[t]'(by omega)).1,
         (sub[t + 1]'(by omega)).2 - (sub[t]'(by omega)).2) (18 - x, 0) :=
    fun t ht x ↦ placed_rev_step (hstep_unit t ht) x
  have hmid_last : (startStubOffsets pos)[sLen - 1]'(by omega) = (9, 0) := by
    have hm : ∀ b : Bool,
        (startStubOffsets b)[(startStubOffsets b).length - 1]'(by cases b <;> decide) = (9, 0) := by
      intro b; cases b <;> rfl
    exact hm pos
  have hown : ∀ r (hr : r < (wireChain pos sub).length),
      IsWireSlot pos sub hlen r ((wireChain pos sub)[r]'hr) := by
    intro r hr
    by_cases h1 : r < sLen
    · exact Or.inl ⟨r, h1, rfl, hget_start r h1⟩
    by_cases h2 : r < sLen + 6 * (L - 1)
    · let idx := r - sLen
      have hidx : idx < 6 * (L - 1) := by omega
      let j := idx / 6
      have hj : j < L - 1 := by omega
      have hdm : r = (startStubOffsets pos).length + 6 * j + idx % 6 := by
        have := Nat.div_add_mod idx 6; rw [← hsLen_def]; omega
      have hpt : (wireChain pos sub)[r]'hr =
          (transitPoints (sub[j]'(by omega)) (sub[j + 1]'(by omega))
            (sub[j + 2]'(by omega)))[idx % 6]'(by
              rw [length_transitPoints]; omega) :=
        (getElem_eq_of_idx_eq _ (by omega)).trans (hget_tr idx hidx)
      obtain ⟨htr0, htr1, htr2, htr3, htr4, htr5⟩ :=
        getElem_transitPoints (sub[j]'(by omega)) (sub[j + 1]'(by omega)) (sub[j + 2]'(by omega))
      have hj1 : j + 1 - 1 = j := Nat.add_sub_cancel j 1
      have hj_pos : 0 < j + 1 ∧ j + 1 < sub.length - 1 := ⟨Nat.succ_pos j, by omega⟩
      have hmod : idx % 6 = 0 ∨ idx % 6 = 1 ∨ idx % 6 = 2 ∨
          idx % 6 = 3 ∨ idx % 6 = 4 ∨ idx % 6 = 5 := by omega
      rcases hmod with hm | hm | hm | hm | hm | hm
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨j + 1, hj_pos, 0,
          by simp only [Fin.val_zero, hj1, hdm, hm], ?_⟩)))
        simp only [hpt, hm, htr0, hj1, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨j + 1, hj_pos, 1,
          by simp only [Fin.val_one, hj1, hdm, hm], ?_⟩)))
        simp only [hpt, hm, htr1, hj1, Fin.val_one, Nat.cast_one, mul_one, Int.reduceSub]
      · refine Or.inr (Or.inl ⟨j + 1, hj_pos, by rw [hj1, hdm, hm], ?_⟩)
        simp only [hpt, hm, htr2]
      · refine Or.inr (Or.inr (Or.inl ⟨j + 1, hj_pos, 0,
          by simp only [Fin.val_zero, hj1, hdm, hm, add_zero], ?_⟩))
        simp only [hpt, hm, htr3, Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
      · refine Or.inr (Or.inr (Or.inl ⟨j + 1, hj_pos, 1,
          by simp only [Fin.val_one, hj1, hdm, hm], ?_⟩))
        simp only [hpt, hm, htr4, Fin.val_one, Nat.cast_one, Int.reduceAdd, Int.reduceMul]
      · refine Or.inr (Or.inr (Or.inl ⟨j + 1, hj_pos, 2,
          by change r = _ + 2; rw [hj1, hdm, hm], ?_⟩))
        simp only [hpt, hm, htr5]
        change _ = placed _ _ (3 * ((2 : ℤ) + 1), 0); norm_num
    · have hrend : r = sLen + 6 * (L - 1) ∨ r = sLen + 6 * (L - 1) + 1 := by omega
      rcases hrend with hr0 | hr1
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨0,
          by simp only [Fin.val_zero, add_zero, hr0, ← hsLen_def, ← hL_def], ?_⟩)))
        rw [getElem_eq_of_idx_eq (wireChain pos sub) (hj := by omega) hr0, hget_end0]
        simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]; rfl
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨1,
          by simp only [Fin.val_one, hr1, ← hsLen_def, ← hL_def], ?_⟩)))
        rw [getElem_eq_of_idx_eq (wireChain pos sub) (hj := by omega) hr1, hget_end1]
        simp only [Fin.val_one, Nat.cast_one, mul_one, Int.reduceSub]; rfl
  refine ⟨wireChain_length pos sub, by omega, ?_,
    fun r s hr hs hrs ↦
      wireChain_nonadj_of_slots hlen hnd hstep_unit hrs (hown r hr) (hown s hs),
    fun r hr ↦ (wireChain_clause_iff_of_slot hlen hnd hstep_unit (hown r hr)).trans
      (by rw [← hsLen_def, ← hL_def]; omega),
    ?_⟩
  · -- (1) Consecutive pairs satisfy `0 < intDistSq < 16`.
    intro r hr
    rcases hown r (by omega) with
      ⟨k, hk, hr_eq, hgr⟩ | ⟨t, ht, hr_eq, hgr⟩ | ⟨t, ht, m, hr_eq, hgr⟩ |
      ⟨t, ht, m, hr_eq, hgr⟩ | ⟨m, hr_eq, hgr⟩
    · subst k
      rw [hgr]
      rw [← hsLen_def] at hk
      by_cases hk1 : r + 1 < sLen
      · rw [hget_start (r + 1) hk1]
        exact startStub_adj sub[0] (hstep_unit 0 (by omega)) pos hk1
      · have hklast : r = sLen - 1 := by omega
        have hlast_off : (startStubOffsets pos)[r] = (9, 0) :=
          (getElem_eq_of_idx_eq _ hklast).trans hmid_last
        rcases eq_or_lt_of_le hL1 with hL_eq | hL_gt
        · have hre : (wireChain pos sub)[r + 1] =
              (wireChain pos sub)[sLen + 6 * (L - 1)]'(by omega) :=
            getElem_eq_of_idx_eq _ (by omega)
          rw [hre, hget_end0]
          have h1eq : L = 1 := hL_eq.symm
          simp only [h1eq, Nat.sub_self]
          rw [hopp_placed 0 (by omega) 6, hlast_off,
            intDistSq_placed_ray (hstep_unit 0 (by omega))]
          norm_num
        · have hre : (wireChain pos sub)[r + 1] =
              (wireChain pos sub)[sLen + (6 * 0 + 0)]'(by omega) :=
            getElem_eq_of_idx_eq _ (by omega)
          rw [hre, hget_tr_jm 0 0 (by omega) (by omega),
            (getElem_transitPoints (sub[0]'(by omega)) (sub[1]'(by omega)) (sub[2]'(by omega))).1,
            hopp_placed 0 (by omega) 6, hlast_off, intDistSq_placed_ray (hstep_unit 0 (by omega))]
          norm_num
    · rw [hgr]; rw [← hsLen_def] at hr_eq
      have hre : (wireChain pos sub)[r + 1] =
          (wireChain pos sub)[sLen + (6 * (t - 1) + 3)]'(by omega) :=
        getElem_eq_of_idx_eq _ (by omega)
      have ht1 : t - 1 + 1 = t := by omega
      have ht2 : t - 1 + 2 = t + 1 := by omega
      rw [hre, hget_tr_jm (t - 1) 3 (by omega) (by omega),
        (getElem_transitPoints _ _ _).2.2.2.1]
      simp only [ht1, ht2]
      rw [intDistSq_corner_ray (hstep_unit t ht.2) sub[t] 3]; norm_num
    · rw [hgr]; rw [← hsLen_def] at hr_eq
      have ht1 : t - 1 + 1 = t := by omega
      have ht2 : t - 1 + 2 = t + 1 := by omega
      fin_cases m
      · have hre : (wireChain pos sub)[r + 1] =
            (wireChain pos sub)[sLen + (6 * (t - 1) + 4)]'(by omega) :=
          getElem_eq_of_idx_eq _ (by dsimp only at hr_eq; omega)
        rw [hre, hget_tr_jm (t - 1) 4 (by omega) (by omega),
          (getElem_transitPoints _ _ _).2.2.2.2.1]
        simp only [ht1, ht2]
        rw [intDistSq_placed_ray (hstep_unit t ht.2)]; norm_num
      · have hre : (wireChain pos sub)[r + 1] =
            (wireChain pos sub)[sLen + (6 * (t - 1) + 5)]'(by omega) :=
          getElem_eq_of_idx_eq _ (by dsimp only at hr_eq; omega)
        rw [hre, hget_tr_jm (t - 1) 5 (by omega) (by omega),
          (getElem_transitPoints _ _ _).2.2.2.2.2]
        simp only [ht1, ht2]
        rw [intDistSq_placed_ray (hstep_unit t ht.2)]; norm_num
      · by_cases htL : t + 1 = L
        · have hre : (wireChain pos sub)[r + 1] =
              (wireChain pos sub)[sLen + 6 * (L - 1)]'(by omega) :=
            getElem_eq_of_idx_eq _ (by dsimp only at hr_eq; omega)
          rw [hre, hget_end0]
          simp only [← htL, Nat.add_sub_cancel]
          rw [hopp_placed t ht.2 6, intDistSq_placed_ray (hstep_unit t ht.2)]; norm_num
        · have hre : (wireChain pos sub)[r + 1] =
              (wireChain pos sub)[sLen + (6 * t + 0)]'(by omega) :=
            getElem_eq_of_idx_eq _ (by dsimp only at hr_eq; omega)
          rw [hre, hget_tr_jm t 0 (by omega) (by omega), (getElem_transitPoints _ _ _).1,
            hopp_placed t ht.2 6, intDistSq_placed_ray (hstep_unit t ht.2)]; norm_num
    · rw [hgr]; rw [← hsLen_def] at hr_eq
      have ht1 : t - 1 + 1 = t := by omega
      fin_cases m
      · have hre : (wireChain pos sub)[r + 1] =
            (wireChain pos sub)[sLen + (6 * (t - 1) + 1)]'(by omega) :=
          getElem_eq_of_idx_eq _ (by dsimp only at hr_eq; omega)
        rw [hre, hget_tr_jm (t - 1) 1 (by omega) (by omega), (getElem_transitPoints _ _ _).2.1]
        simp only [ht1]
        rw [intDistSq_placed_ray (hu_bwd t ⟨ht.1, ht.2.le⟩)]; norm_num
      · have hre : (wireChain pos sub)[r + 1] =
            (wireChain pos sub)[sLen + (6 * (t - 1) + 2)]'(by omega) :=
          getElem_eq_of_idx_eq _ (by dsimp only at hr_eq; omega)
        rw [hre, hget_tr_jm (t - 1) 2 (by omega) (by omega), (getElem_transitPoints _ _ _).2.2.1]
        simp only [ht1]
        rw [intDistSq_symm, intDistSq_corner_ray (hu_bwd t ⟨ht.1, ht.2.le⟩)]; norm_num
    · rw [← hsLen_def, ← hL_def] at hr_eq
      fin_cases m
      · rw [hgr]
        have hre : (wireChain pos sub)[r + 1] =
            (wireChain pos sub)[sLen + 6 * (L - 1) + 1]'(by omega) :=
          getElem_eq_of_idx_eq _ (by dsimp only at hr_eq; omega)
        rw [hre, hget_end1, intDistSq_placed_ray (hu_bwd L ⟨by omega, le_rfl⟩)]; norm_num
      · dsimp only at hr_eq; omega
  · -- (4) Ownership disjunction with endpoint index exclusions.
    intro r hr
    rcases hown r hr with
      ⟨k, hk, hr_eq, hgr⟩ | ⟨t, ht, hr_eq, hgr⟩ | ⟨t, ht, m, hr_eq, hgr⟩ |
      ⟨t, ht, m, hr_eq, hgr⟩ | ⟨m, hr_eq, hgr⟩
    · exact Or.inl ⟨k, hk, hr_eq, by rw [← hsLen_def] at hk; omega, hgr⟩
    · rw [← hsLen_def] at hr_eq
      exact Or.inr (Or.inl ⟨t, ht, by omega, by omega, hgr⟩)
    · rw [← hsLen_def] at hr_eq
      exact Or.inr (Or.inr (Or.inl ⟨t, ht, 3 * (m.1 + 1 : ℤ), by omega,
        by have := m.2; omega, fin3_mem_369 m, hgr⟩))
    · rw [← hsLen_def] at hr_eq
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, 6 - 3 * (m.1 : ℤ), by omega,
        by have := m.2; omega, fin2_mem_63 m, hgr⟩)))
    · rw [← hsLen_def, ← hL_def] at hr_eq
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨6 - 2 * (m.1 : ℤ), fin2_mem_64 m, by omega, hgr⟩)))

end Papers.arxiv_2605_04715.GISGadget
