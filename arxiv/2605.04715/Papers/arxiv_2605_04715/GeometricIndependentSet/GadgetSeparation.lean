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

public import Papers.arxiv_2605_04715.GeometricIndependentSet.WireChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Planar Geometric Independent Set: Cross-Gadget Euclidean Separation

Proves that across any valid planar orthogonal drawing `(ψ, d)` of a `PlanarThreeSATThree`
incidence graph within wire-length budget `B`, all distinct variable `C_8` rings, even-length wire
chains, and clause-clique gadgets are separated by squared Euclidean distance at least `δ² = 16`,
except at their intended variable-port and clause-clique contacts (`gadget_separation`).
-/

public section

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Orthogonal

namespace Papers.arxiv_2605_04715.GISGadget

variable {B : ℕ} {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing}

/-- Two distinct occurrences leaving the same variable vertex exit in distinct unit directions. -/
private theorem var_exit_dir_ne
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B)
    {i j : ℕ} (hi : i < (Cslib.Logic.PL.occurrences ψ).length)
    (hj : j < (Cslib.Logic.PL.occurrences ψ).length) (hij : i ≠ j)
    (hvar : ψ.distinctVars.idxOf (Cslib.Logic.PL.occurrences ψ)[i].lit.1 =
      ψ.distinctVars.idxOf (Cslib.Logic.PL.occurrences ψ)[j].lit.1) :
    let si := occUnitRoute B ψ d i
    let sj := occUnitRoute B ψ d j
    have _hli : 2 ≤ si.length := (occUnitRoute_props hd hB hi).1
    have _hlj : 2 ≤ sj.length := (occUnitRoute_props hd hB hj).1
    (si[1].1 - si[0].1, si[1].2 - si[0].2) ≠ (sj[1].1 - sj[0].1, sj[1].2 - sj[0].2) := by
  obtain ⟨hli, _, hhi, _, _, _⟩ := occUnitRoute_props hd hB hi
  obtain ⟨hlj, _, hhj, _, _, _⟩ := occUnitRoute_props hd hB hj
  obtain ⟨hui, hsi⟩ := step_segment_subset_support hd hB hi (t := 0) (by omega)
  obtain ⟨_, hsj⟩ := step_segment_subset_support hd hB hj (t := 0) (by omega)
  dsimp only
  intro heq
  set si := occUnitRoute B ψ d i
  set sj := occUnitRoute B ψ d j
  have hi0 := route_getElem_zero_of_head? hli hhi
  have hj0 : sj[0] = si[0] :=
    (route_getElem_zero_of_head? hlj hhj).trans (hvar ▸ hi0.symm)
  obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
  have hj1 : sj[1] = si[1] := by
    rw [hj0] at heq1 heq2
    exact Prod.ext (by linarith) (by linarith)
  have hi' : i < (SAT.incidenceGraph ψ).edges.length := by
    simp only [SAT.incidenceGraph, List.length_map]; exact hi
  have hj' : j < (SAT.incidenceGraph ψ).edges.length := by
    simp only [SAT.incidenceGraph, List.length_map]; exact hj
  exact (unit_steps_disjoint_across_routes hd hi' hj' hij hui hsi hsj).1 ⟨hj0.symm, hj1.symm⟩

/-- Two distinct occurrences entering the same clause arrive from distinct unit directions. -/
private theorem clause_entry_dir_ne
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B)
    {i j : ℕ} (hi : i < (Cslib.Logic.PL.occurrences ψ).length)
    (hj : j < (Cslib.Logic.PL.occurrences ψ).length) (hij : i ≠ j)
    (hcl : (Cslib.Logic.PL.occurrences ψ)[i].clause =
      (Cslib.Logic.PL.occurrences ψ)[j].clause) :
    let si := occUnitRoute B ψ d i
    let sj := occUnitRoute B ψ d j
    have _hli : 2 ≤ si.length := (occUnitRoute_props hd hB hi).1
    have _hlj : 2 ≤ sj.length := (occUnitRoute_props hd hB hj).1
    (si[si.length - 2].1 - si[si.length - 1].1, si[si.length - 2].2 - si[si.length - 1].2) ≠
    (sj[sj.length - 2].1 - sj[sj.length - 1].1, sj[sj.length - 2].2 - sj[sj.length - 1].2) := by
  obtain ⟨hli, _, _, hlasti, _, _⟩ := occUnitRoute_props hd hB hi
  obtain ⟨hlj, _, _, hlastj, _, _⟩ := occUnitRoute_props hd hB hj
  obtain ⟨hui, hsi⟩ := step_segment_subset_support hd hB hi
    (t := (occUnitRoute B ψ d i).length - 2) (by omega)
  obtain ⟨_, hsj⟩ := step_segment_subset_support hd hB hj
    (t := (occUnitRoute B ψ d j).length - 2) (by omega)
  dsimp only
  intro heq
  set si := occUnitRoute B ψ d i
  set sj := occUnitRoute B ψ d j
  have heli : si[si.length - 2 + 1]'(by omega) = si[si.length - 1]'(by omega) :=
    getElem_eq_of_idx_eq _ (by omega)
  have helj : sj[sj.length - 2 + 1]'(by omega) = sj[sj.length - 1]'(by omega) :=
    getElem_eq_of_idx_eq _ (by omega)
  rw [heli] at hui hsi
  rw [helj] at hsj
  have hiL := route_getElem_last_of_getLast? hli hlasti
  have hjL : sj[sj.length - 1] = si[si.length - 1] :=
    (route_getElem_last_of_getLast? hlj hlastj).trans (hcl ▸ hiL.symm)
  obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
  have hjP : sj[sj.length - 2] = si[si.length - 2] := by
    rw [hjL] at heq1 heq2
    exact Prod.ext (by linarith) (by linarith)
  have hi' : i < (SAT.incidenceGraph ψ).edges.length := by
    simp only [SAT.incidenceGraph, List.length_map]; exact hi
  have hj' : j < (SAT.incidenceGraph ψ).edges.length := by
    simp only [SAT.incidenceGraph, List.length_map]; exact hj
  exact (unit_steps_disjoint_across_routes hd hi' hj' hij hui hsi hsj).1 ⟨hjP.symm, hjL.symm⟩

/-- Clause-clique point `18 • pc + u_cl` of occurrence `i`. -/
def occClausePoint (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) {i : ℕ}
    (hi : i < (Cslib.Logic.PL.occurrences ψ).length) : Point :=
  let sub := occUnitRoute B ψ d i
  have _hl : 2 ≤ sub.length := (occUnitRoute_props hd hB hi).1
  placed sub[sub.length - 1]
    (sub[sub.length - 2].1 - sub[sub.length - 1].1,
     sub[sub.length - 2].2 - sub[sub.length - 1].2) (1, 0)

/-- `wireClausePoint` of occurrence `i` is the singleton `[occClausePoint hd hB hi]`. -/
theorem wireClausePoint_occ_eq (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) {i : ℕ}
    (hi : i < (Cslib.Logic.PL.occurrences ψ).length) :
    wireClausePoint (occUnitRoute B ψ d i) = [occClausePoint hd hB hi] :=
  wireClausePoint_eq_singleton (occUnitRoute_props hd hB hi).1

/-- Any half-edge of occurrence `i` and any half-edge of a distinct occurrence `j ≠ i` cannot be
opposite halves of the same unit grid edge. -/
private theorem no_opp_half_across_routes
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    {i j : ℕ} (hi : i < (Cslib.Logic.PL.occurrences ψ).length)
    (hj : j < (Cslib.Logic.PL.occurrences ψ).length) (hij : i ≠ j)
    {a₁ b₁ a₂ b₂ : Point}
    (hu₁ : UnitVector (b₁.1 - a₁.1, b₁.2 - a₁.2))
    (hs₁ : Orthogonal.segment a₁ b₁ ⊆ support (d.2.getD i []))
    (hs₂ : Orthogonal.segment a₂ b₂ ⊆ support (d.2.getD j [])) :
    ¬(a₂ = (a₁.1 + (b₁.1 - a₁.1), a₁.2 + (b₁.2 - a₁.2)) ∧
      (b₂.1 - a₂.1, b₂.2 - a₂.2) = (-(b₁.1 - a₁.1), -(b₁.2 - a₁.2))) := by
  rintro ⟨hg, hu⟩
  have hi' : i < (SAT.incidenceGraph ψ).edges.length := by
    simp only [SAT.incidenceGraph, List.length_map]; exact hi
  have hj' : j < (SAT.incidenceGraph ψ).edges.length := by
    simp only [SAT.incidenceGraph, List.length_map]; exact hj
  have ha₂ : a₂ = b₁ := Prod.ext (by have := congrArg Prod.fst hg; omega)
    (by have := congrArg Prod.snd hg; omega)
  obtain ⟨hu1, hu2⟩ := Prod.mk.inj hu
  rw [ha₂] at hu1 hu2
  have hb₂ : b₂ = a₁ := Prod.ext (by omega) (by omega)
  exact (unit_steps_disjoint_across_routes hd hi' hj' hij hu₁ hs₁ hs₂).2 ⟨hb₂.symm, ha₂.symm⟩

private theorem placed_congr_grid {g₁ g₂ : Point} (hg : g₁ = g₂) (u p : Point) :
    placed g₁ u p = placed g₂ u p :=
  congrArg (placed · u p) hg

/-- Every point of wire chain `i` lies at squared distance at least `16` from every wire-chain
point and clause point of every distinct occurrence `j ≠ i`. -/
private theorem wire_cross_route_sep
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B)
    {i j : ℕ} (hi : i < (Cslib.Logic.PL.occurrences ψ).length)
    (hj : j < (Cslib.Logic.PL.occurrences ψ).length) (hij : i ≠ j)
    {p q : Point}
    (hp : p ∈ wireChain (Cslib.Logic.PL.occurrences ψ)[i].lit.2 (occUnitRoute B ψ d i))
    (hq : q ∈ wireChain (Cslib.Logic.PL.occurrences ψ)[j].lit.2 (occUnitRoute B ψ d j) ∨
      q = occClausePoint hd hB hj) :
    16 ≤ intDistSq p q := by
  classical
  let G := SAT.incidenceGraph ψ
  let n := ψ.distinctVars.length
  let occs := Cslib.Logic.PL.occurrences ψ
  have hv_mem : ∀ v < n, v ∈ G.vertices := fun v hv ↦ by
    simp only [G, SAT.incidenceGraph, List.mem_range]; omega
  have hc_mem : ∀ c < ψ.length, n + c ∈ G.vertices := fun c hc ↦ by
    simp only [G, SAT.incidenceGraph, List.mem_range, n]; omega
  have hocc_vc : ∀ (a : ℕ) (ha : a < occs.length),
      ψ.distinctVars.idxOf occs[a].lit.1 < n ∧ occs[a].clause < ψ.length := fun a ha ↦
    ⟨List.idxOf_lt_length_of_mem
        (CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences (List.getElem_mem ha))),
      (Cslib.Logic.PL.mem_occurrences.mp (List.getElem_mem ha)).1⟩
  have hsub0 : ∀ (a : ℕ) (ha : a < occs.length),
      (occUnitRoute B ψ d a)[0]'(by have := (occUnitRoute_props hd hB ha).1; omega) =
        Graph.drawingPosition G d (ψ.distinctVars.idxOf occs[a].lit.1) := fun a ha ↦
    route_getElem_zero_of_head? (occUnitRoute_props hd hB ha).1
      (occUnitRoute_props hd hB ha).2.2.1
  have hsubL : ∀ (a : ℕ) (ha : a < occs.length),
      (occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 1]'(by
        have := (occUnitRoute_props hd hB ha).1; omega) =
        Graph.drawingPosition G d (n + occs[a].clause) := fun a ha ↦
    route_getElem_last_of_getLast? (occUnitRoute_props hd hB ha).1
      (occUnitRoute_props hd hB ha).2.2.2.1
  have hvc_ne : ∀ (a b : ℕ) (ha : a < occs.length) (hb : b < occs.length),
      (occUnitRoute B ψ d a)[0]'(by have := (occUnitRoute_props hd hB ha).1; omega) ≠
        (occUnitRoute B ψ d b)[(occUnitRoute B ψ d b).length - 1]'(by
          have := (occUnitRoute_props hd hB hb).1; omega) := by
    intro a b ha hb heq
    rw [hsub0 a ha, hsubL b hb] at heq
    have := Graph.OrthogonalDrawing.drawingPosition_injOn hd
      (hv_mem _ (hocc_vc a ha).1) (hc_mem _ (hocc_vc b hb).2) heq
    have := (hocc_vc a ha).1
    omega
  have hint_ne : ∀ {a b : ℕ} (ha : a < occs.length) (hb : b < occs.length), a ≠ b →
      ∀ {ta tb : ℕ} (hta : 0 < ta ∧
        ta < (occUnitRoute B ψ d a).length - 1) (htb : tb < (occUnitRoute B ψ d b).length),
        ((occUnitRoute B ψ d a)[ta]'(by omega)) ≠ ((occUnitRoute B ψ d b)[tb]'(by omega)) := by
    intro a b ha hb hab ta tb hta htb heq
    exact (interior_point_isolated hd hB ha hta.1 (by omega)).2 _ hb
      hab.symm (heq ▸ List.getElem_mem htb)
  have hlast_rev : ∀ {a : ℕ} (ha : a < occs.length),
      have _hl : 2 ≤ (occUnitRoute B ψ d a).length := (occUnitRoute_props hd hB ha).1
      UnitVector (((occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 2]).1 -
        ((occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 1]).1,
        ((occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 2]).2 -
          ((occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 1]).2) ∧
        Orthogonal.segment ((occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length -
          1]) ((occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 2]) ⊆
          support (d.2.getD a []) := fun {a} ha ↦ by
    have hl : 2 ≤ (occUnitRoute B ψ d a).length := (occUnitRoute_props hd hB ha).1
    obtain ⟨hu, hs⟩ := step_segment_rev_subset_support hd hB ha (t :=
      (occUnitRoute B ψ d a).length - 1)
      (by omega) (by omega)
    have hel : (occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 1 - 1]'(by omega) =
        (occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 2]'(by omega) :=
          getElem_eq_of_idx_eq _ (by omega)
    rw [hel] at hu hs
    exact ⟨hu, hs⟩
  have hx_in369 : ∀ {x : ℤ}, x ∈ ([3, 6, 9] : List ℤ) → inHalfBox (x, 0) :=
    fun h ↦ axial_inHalfBox ((by decide : ∀ y ∈ ([3, 6, 9] : List ℤ), 1 ≤ y ∧ y ≤ 9) _ h)
  have hx_in63 : ∀ {x : ℤ}, x ∈ ([6, 3] : List ℤ) → inHalfBox (x, 0) :=
    fun h ↦ axial_inHalfBox ((by decide : ∀ y ∈ ([6, 3] : List ℤ), 1 ≤ y ∧ y ≤ 9) _ h)
  have hx_in64 : ∀ {x : ℤ}, x ∈ ([6, 4] : List ℤ) → inHalfBox (x, 0) :=
    fun h ↦ axial_inHalfBox ((by decide : ∀ y ∈ ([6, 4] : List ℤ), 1 ≤ y ∧ y ≤ 9) _ h)
  have hx_in641 : ∀ {x : ℤ}, x ∈ ([6, 4, 1] : List ℤ) → inHalfBox (x, 0) :=
    fun h ↦ axial_inHalfBox ((by decide : ∀ y ∈ ([6, 4, 1] : List ℤ), 1 ≤ y ∧ y ≤ 9) _ h)
  obtain ⟨hli, hndi, _, _, _, huniti⟩ := occUnitRoute_props hd hB hi
  obtain ⟨hlj, hndj, _, _, _, hunitj⟩ := occUnitRoute_props hd hB hj
  have hli' : 2 ≤ (occUnitRoute B ψ d i).length := hli
  have hlj' : 2 ≤ (occUnitRoute B ψ d j).length := hlj
  obtain ⟨_, _, _, _, _, howni⟩ := wireChain_geometry (pos := occs[i].lit.2) hli' hndi huniti
  obtain ⟨_, _, _, _, _, hownj⟩ := wireChain_geometry (pos := occs[j].lit.2) hlj' hndj hunitj
  obtain ⟨ri, hri, rfl⟩ := List.getElem_of_mem hp
  have hqj :
      (∃ (k : ℕ) (hk : k < (startStubOffsets occs[j].lit.2).length),
        q = placed ((occUnitRoute B ψ d j)[0]) (((occUnitRoute B ψ d j)[1]).1 -
          ((occUnitRoute B ψ d j)[0]).1,
          ((occUnitRoute B ψ d j)[1]).2 -
            ((occUnitRoute B ψ d j)[0]).2) (startStubOffsets occs[j].lit.2)[k]) ∨
      (∃ (t : ℕ) (ht : 0 < t ∧ t < (occUnitRoute B ψ d j).length - 1),
        q = (18 * ((occUnitRoute B ψ d j)[t]).1, 18 * ((occUnitRoute B ψ d j)[t]).2)) ∨
      (∃ (t : ℕ) (ht : 0 < t ∧
        t < (occUnitRoute B ψ d j).length - 1) (x : ℤ), x ∈ ([3, 6, 9] : List ℤ) ∧
        q = placed ((occUnitRoute B ψ d j)[t]) (((occUnitRoute B ψ d j)[t +
          1]).1 - ((occUnitRoute B ψ d j)[t]).1,
          ((occUnitRoute B ψ d j)[t + 1]).2 - ((occUnitRoute B ψ d j)[t]).2) (x, 0)) ∨
      (∃ (t : ℕ) (ht : 0 < t ∧
        t < (occUnitRoute B ψ d j).length - 1) (x : ℤ), x ∈ ([6, 3] : List ℤ) ∧
        q = placed ((occUnitRoute B ψ d j)[t]) (((occUnitRoute B ψ d j)[t - 1]).1 -
          ((occUnitRoute B ψ d j)[t]).1,
          ((occUnitRoute B ψ d j)[t - 1]).2 - ((occUnitRoute B ψ d j)[t]).2) (x, 0)) ∨
      (∃ x ∈ ([6, 4, 1] : List ℤ),
        q = placed ((occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 1])
          (((occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 2]).1 -
            ((occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 1]).1,
           ((occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 2]).2 -
             ((occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 1]).2) (x, 0)) := by
    rcases hq with hqw | rfl
    · obtain ⟨rj, hrj, rfl⟩ := List.getElem_of_mem hqw
      rcases hownj rj hrj with
        ⟨k, hk, _, _, hg⟩ | ⟨t, ht, _, _, hg⟩ | ⟨t, ht, x, _, _, hx, hg⟩ |
        ⟨t, ht, x, _, _, hx, hg⟩ | ⟨x, hx, _, hg⟩
      · exact Or.inl ⟨k, hk, hg⟩
      · exact Or.inr (Or.inl ⟨t, ht, hg⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t, ht, x, hx, hg⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, x, hx, hg⟩)))
      · have hel : (occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 1 - 1]'(by omega) =
            (occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 2]'(by omega) :=
              getElem_eq_of_idx_eq _ (by omega)
        rw [hel] at hg
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨x, (by decide : ∀ y ∈ ([6, 4] : List ℤ), y ∈ ([6, 4, 1] : List ℤ)) x hx, hg⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by decide, rfl⟩)))
  rcases howni ri hri with
    ⟨ki, hki, _, _, hgi⟩ | ⟨ti, hti, _, _, hgi⟩ | ⟨ti, hti, xi, _, _, hxi, hgi⟩ |
    ⟨ti, hti, xi, _, _, hxi, hgi⟩ | ⟨xi, hxi, _, hgi⟩ <;>
  rcases hqj with
    ⟨kj, hkj, hgj⟩ | ⟨tj, htj, hgj⟩ | ⟨tj, htj, xj, hxj, hgj⟩ |
    ⟨tj, htj, xj, hxj, hgj⟩ | ⟨xj, hxj, hgj⟩
  -- Start `i`:
  · rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := step_segment_subset_support hd hB hi (t := 0) (by omega)
    obtain ⟨huj, hsj⟩ := step_segment_subset_support hd hB hj (t := 0) (by omega)
    by_cases hvar : ψ.distinctVars.idxOf occs[i].lit.1 = ψ.distinctVars.idxOf occs[j].lit.1
    · have hg : (occUnitRoute B ψ d j)[0]'(by omega) = (occUnitRoute B ψ d i)[0]'(by omega) :=
        (hsub0 j hj).trans ((congrArg (Graph.drawingPosition G d) hvar.symm).trans
          (hsub0 i hi).symm)
      rw [placed_congr_grid hg _ _]
      exact startStub_cross_dir _ hui huj (var_exit_dir_ne hd hB hi hj hij hvar) _ _
        (List.getElem_mem hki) (List.getElem_mem hkj)
    · have hg : (occUnitRoute B ψ d i)[0]'(by omega) ≠ (occUnitRoute B ψ d j)[0]'(by omega) :=
        fun heq ↦ hvar (Graph.OrthogonalDrawing.drawingPosition_injOn hd
          (hv_mem _ (hocc_vc i hi).1) (hv_mem _ (hocc_vc j hj).1)
          ((hsub0 i hi).symm.trans (heq.trans (hsub0 j hj))))
      exact sixteen_le_intDistSq_halfBox hui huj
        (startStub_inHalfBox _ (List.getElem_mem hki))
        (startStub_inHalfBox _ (List.getElem_mem hkj)) hg
        (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  · rw [hgi, hgj]
    obtain ⟨hui, _⟩ := step_segment_subset_support hd hB hi (t := 0) (by omega)
    exact sixteen_le_intDistSq_halfBox_corner hui
      (startStub_inHalfBox _ (List.getElem_mem hki))
      (Ne.symm (hint_ne hj hi hij.symm htj (by omega)))
  · rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := step_segment_subset_support hd hB hi (t := 0) (by omega)
    obtain ⟨huj, hsj⟩ := step_segment_subset_support hd hB hj (t := tj) (by omega)
    exact sixteen_le_intDistSq_halfBox hui huj
      (startStub_inHalfBox _ (List.getElem_mem hki)) (hx_in369 hxj)
      (Ne.symm (hint_ne hj hi hij.symm htj (by omega)))
      (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  · rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := step_segment_subset_support hd hB hi (t := 0) (by omega)
    obtain ⟨huj, hsj⟩ := step_segment_rev_subset_support hd hB hj htj.1 (by omega)
    exact sixteen_le_intDistSq_halfBox hui huj
      (startStub_inHalfBox _ (List.getElem_mem hki)) (hx_in63 hxj)
      (Ne.symm (hint_ne hj hi hij.symm htj (by omega)))
      (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  · rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := step_segment_subset_support hd hB hi (t := 0) (by omega)
    obtain ⟨huj, hsj⟩ := hlast_rev hj
    exact sixteen_le_intDistSq_halfBox hui huj
      (startStub_inHalfBox _ (List.getElem_mem hki)) (hx_in641 hxj)
      (hvc_ne i j hi hj) (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  -- Corner `i`:
  · rw [hgi, hgj, intDistSq_symm]
    obtain ⟨huj, _⟩ := step_segment_subset_support hd hB hj (t := 0) (by omega)
    exact sixteen_le_intDistSq_halfBox_corner huj
      (startStub_inHalfBox _ (List.getElem_mem hkj))
      (Ne.symm (hint_ne hi hj hij hti (by omega)))
  · rw [hgi, hgj]
    exact sixteen_le_intDistSq_corners (hint_ne hi hj hij hti (by omega))
  · rw [hgi, hgj, intDistSq_symm]
    obtain ⟨huj, _⟩ := step_segment_subset_support hd hB hj (t := tj) (by omega)
    exact sixteen_le_intDistSq_halfBox_corner huj (hx_in369 hxj)
      (Ne.symm (hint_ne hi hj hij hti (by omega)))
  · rw [hgi, hgj, intDistSq_symm]
    obtain ⟨huj, _⟩ := step_segment_rev_subset_support hd hB hj htj.1 (by omega)
    exact sixteen_le_intDistSq_halfBox_corner huj (hx_in63 hxj)
      (Ne.symm (hint_ne hi hj hij hti (by omega)))
  · rw [hgi, hgj, intDistSq_symm]
    obtain ⟨huj, _⟩ := hlast_rev hj
    exact sixteen_le_intDistSq_halfBox_corner huj (hx_in641 hxj)
      (Ne.symm (hint_ne hi hj hij hti (by omega)))
  -- Forward `i`:
  · rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := step_segment_subset_support hd hB hi (t := ti) (by omega)
    obtain ⟨huj, hsj⟩ := step_segment_subset_support hd hB hj (t := 0) (by omega)
    exact sixteen_le_intDistSq_halfBox hui huj (hx_in369 hxi)
      (startStub_inHalfBox _ (List.getElem_mem hkj)) (hint_ne hi hj hij hti (by omega))
      (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  · rw [hgi, hgj]
    obtain ⟨hui, _⟩ := step_segment_subset_support hd hB hi (t := ti) (by omega)
    exact sixteen_le_intDistSq_halfBox_corner hui (hx_in369 hxi)
      (hint_ne hi hj hij hti (by omega))
  · rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := step_segment_subset_support hd hB hi (t := ti) (by omega)
    obtain ⟨huj, hsj⟩ := step_segment_subset_support hd hB hj (t := tj) (by omega)
    exact sixteen_le_intDistSq_halfBox hui huj (hx_in369 hxi) (hx_in369 hxj)
      (hint_ne hi hj hij hti (by omega)) (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  · rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := step_segment_subset_support hd hB hi (t := ti) (by omega)
    obtain ⟨huj, hsj⟩ := step_segment_rev_subset_support hd hB hj htj.1 (by omega)
    exact sixteen_le_intDistSq_halfBox hui huj (hx_in369 hxi) (hx_in63 hxj)
      (hint_ne hi hj hij hti (by omega)) (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  · rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := step_segment_subset_support hd hB hi (t := ti) (by omega)
    obtain ⟨huj, hsj⟩ := hlast_rev hj
    exact sixteen_le_intDistSq_halfBox hui huj (hx_in369 hxi) (hx_in641 hxj)
      (hint_ne hi hj hij hti (by omega)) (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  -- Backward `i`:
  · rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := step_segment_rev_subset_support hd hB hi hti.1 (by omega)
    obtain ⟨huj, hsj⟩ := step_segment_subset_support hd hB hj (t := 0) (by omega)
    exact sixteen_le_intDistSq_halfBox hui huj (hx_in63 hxi)
      (startStub_inHalfBox _ (List.getElem_mem hkj)) (hint_ne hi hj hij hti (by omega))
      (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  · rw [hgi, hgj]
    obtain ⟨hui, _⟩ := step_segment_rev_subset_support hd hB hi hti.1 (by omega)
    exact sixteen_le_intDistSq_halfBox_corner hui (hx_in63 hxi)
      (hint_ne hi hj hij hti (by omega))
  · rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := step_segment_rev_subset_support hd hB hi hti.1 (by omega)
    obtain ⟨huj, hsj⟩ := step_segment_subset_support hd hB hj (t := tj) (by omega)
    exact sixteen_le_intDistSq_halfBox hui huj (hx_in63 hxi) (hx_in369 hxj)
      (hint_ne hi hj hij hti (by omega)) (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  · rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := step_segment_rev_subset_support hd hB hi hti.1 (by omega)
    obtain ⟨huj, hsj⟩ := step_segment_rev_subset_support hd hB hj htj.1 (by omega)
    exact sixteen_le_intDistSq_halfBox hui huj (hx_in63 hxi) (hx_in63 hxj)
      (hint_ne hi hj hij hti (by omega)) (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  · rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := step_segment_rev_subset_support hd hB hi hti.1 (by omega)
    obtain ⟨huj, hsj⟩ := hlast_rev hj
    exact sixteen_le_intDistSq_halfBox hui huj (hx_in63 hxi) (hx_in641 hxj)
      (hint_ne hi hj hij hti (by omega)) (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  -- End `i` (`xi ∈ [6, 4]`):
  · have heli : (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1 - 1]'(by omega) =
        (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 2]'(by omega) :=
          getElem_eq_of_idx_eq _ (by omega)
    rw [heli] at hgi
    rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := hlast_rev hi
    obtain ⟨huj, hsj⟩ := step_segment_subset_support hd hB hj (t := 0) (by omega)
    exact sixteen_le_intDistSq_halfBox hui huj (hx_in64 hxi)
      (startStub_inHalfBox _ (List.getElem_mem hkj)) (Ne.symm (hvc_ne j i hj hi))
      (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  · have heli : (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1 - 1]'(by omega) =
        (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 2]'(by omega) :=
          getElem_eq_of_idx_eq _ (by omega)
    rw [heli] at hgi
    rw [hgi, hgj]
    obtain ⟨hui, _⟩ := hlast_rev hi
    exact sixteen_le_intDistSq_halfBox_corner hui (hx_in64 hxi)
      (Ne.symm (hint_ne hj hi hij.symm htj (by omega)))
  · have heli : (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1 - 1]'(by omega) =
        (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 2]'(by omega) :=
          getElem_eq_of_idx_eq _ (by omega)
    rw [heli] at hgi
    rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := hlast_rev hi
    obtain ⟨huj, hsj⟩ := step_segment_subset_support hd hB hj (t := tj) (by omega)
    exact sixteen_le_intDistSq_halfBox hui huj (hx_in64 hxi) (hx_in369 hxj)
      (Ne.symm (hint_ne hj hi hij.symm htj (by omega)))
      (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  · have heli : (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1 - 1]'(by omega) =
        (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 2]'(by omega) :=
          getElem_eq_of_idx_eq _ (by omega)
    rw [heli] at hgi
    rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := hlast_rev hi
    obtain ⟨huj, hsj⟩ := step_segment_rev_subset_support hd hB hj htj.1 (by omega)
    exact sixteen_le_intDistSq_halfBox hui huj (hx_in64 hxi) (hx_in63 hxj)
      (Ne.symm (hint_ne hj hi hij.symm htj (by omega)))
      (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
  · have heli : (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1 - 1]'(by omega) =
        (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 2]'(by omega) :=
          getElem_eq_of_idx_eq _ (by omega)
    rw [heli] at hgi
    rw [hgi, hgj]
    obtain ⟨hui, hsi⟩ := hlast_rev hi
    obtain ⟨huj, hsj⟩ := hlast_rev hj
    by_cases hcl : occs[i].clause = occs[j].clause
    · have hg : (occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 1]'(by omega) =
          (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1]'(by omega) :=
        (hsubL j hj).trans ((congrArg (fun c ↦ Graph.drawingPosition G d (n + c)) hcl.symm).trans
          (hsubL i hi).symm)
      rw [placed_congr_grid hg _ _]
      have hxi' : xi ∈ ([6, 4, 1] : List ℤ) :=
        (by decide : ∀ y ∈ ([6, 4] : List ℤ), y ∈ ([6, 4, 1] : List ℤ)) xi hxi
      have hxi_ne : xi ≠ 1 := (by decide : ∀ y ∈ ([6, 4] : List ℤ), y ≠ 1) xi hxi
      exact not_lt.mp fun hlt ↦ hxi_ne
        ((clause_cross_dir _ hui huj (clause_entry_dir_ne hd hB hi hj hij hcl) hxi' hxj).mp hlt).1
    · have hg : (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1]'(by omega) ≠
          (occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 1]'(by omega) := fun heq ↦ by
        have := Graph.OrthogonalDrawing.drawingPosition_injOn hd
          (hc_mem _ (hocc_vc i hi).2) (hc_mem _ (hocc_vc j hj).2)
          ((hsubL i hi).symm.trans (heq.trans (hsubL j hj)))
        omega
      exact sixteen_le_intDistSq_halfBox hui huj (hx_in64 hxi) (hx_in641 hxj) hg
        (no_opp_half_across_routes hd hi hj hij hui hsi hsj)

/-- Complete cross-gadget interaction table for any planar orthogonal drawing `(ψ, d)` within wire
budget `B`: distinct variable rings, distinct wire chains, variable-vs-clause pairs, and
cross-occurrence wire-vs-clause pairs all satisfy `16 ≤ intDistSq`; variable-vs-wire contacts occur
solely at `(v = var(i), r = 0, a = varPortIndex)`, and distinct clause points conflict iff they
share the same clause. -/
theorem gadget_separation
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) d)
    (hB : Graph.drawingWireLength d ≤ B) :
    let G := SAT.incidenceGraph ψ
    let n := ψ.distinctVars.length
    let occs := Cslib.Logic.PL.occurrences ψ
    let pv (v : ℕ) := Graph.drawingPosition G d v
    (∀ v₁ < n, ∀ v₂ < n, v₁ ≠ v₂ → ∀ p₁ ∈ varRingPoints (pv v₁), ∀ p₂ ∈ varRingPoints (pv v₂),
      16 ≤ intDistSq p₁ p₂) ∧
    (∀ (v : ℕ) (_hv : v < n) (a : ℕ) (ha : a < 8) (i : ℕ) (hi : i < occs.length)
       (r : ℕ) (hr : r < (wireChain occs[i].lit.2 (occUnitRoute B ψ d i)).length),
      have _hl : 2 ≤ (occUnitRoute B ψ d i).length := (occUnitRoute_props hd hB hi).1
      intDistSq ((wireChain occs[i].lit.2 (occUnitRoute B ψ d i))[r])
        ((varRingPoints (pv v))[a]'(by rwa [length_varRingPoints])) < 16 ↔
        v = ψ.distinctVars.idxOf occs[i].lit.1 ∧ r = 0 ∧
          a = varPortIndex occs[i].lit.2
            (((occUnitRoute B ψ d i)[1]).1 -
              ((occUnitRoute B ψ d i)[0]).1, ((occUnitRoute B ψ d i)[1]).2 -
                ((occUnitRoute B ψ d i)[0]).2)) ∧
    (∀ v < n, ∀ p ∈ varRingPoints (pv v), ∀ (i : ℕ) (hi : i < occs.length),
      16 ≤ intDistSq (occClausePoint hd hB hi) p) ∧
    (∀ (i : ℕ) (_hi : i < occs.length) (j : ℕ) (_hj : j < occs.length), i ≠ j →
      ∀ p ∈ wireChain occs[i].lit.2 (occUnitRoute B ψ d i),
        ∀ q ∈ wireChain occs[j].lit.2 (occUnitRoute B ψ d j),
        16 ≤ intDistSq p q) ∧
    (∀ (i : ℕ) (_hi : i < occs.length) (j : ℕ) (hj : j < occs.length), i ≠ j →
      ∀ p ∈ wireChain occs[i].lit.2 (occUnitRoute B ψ d i), 16 ≤
        intDistSq p (occClausePoint hd hB hj)) ∧
    (∀ (i : ℕ) (hi : i < occs.length) (j : ℕ) (hj : j < occs.length), i ≠ j →
      (intDistSq (occClausePoint hd hB hi) (occClausePoint hd hB hj) < 16 ↔
        occs[i].clause = occs[j].clause)) := by
  intro G n occs pv
  classical
  have hv_mem : ∀ v < n, v ∈ G.vertices := fun v hv ↦ by
    simp only [G, SAT.incidenceGraph, List.mem_range]; omega
  have hc_mem : ∀ c < ψ.length, n + c ∈ G.vertices := fun c hc ↦ by
    simp only [G, SAT.incidenceGraph, List.mem_range, n]; omega
  have hocc_vc : ∀ (i : ℕ) (hi : i < occs.length),
      ψ.distinctVars.idxOf occs[i].lit.1 < n ∧ occs[i].clause < ψ.length := fun i hi ↦
    ⟨List.idxOf_lt_length_of_mem
        (CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences (List.getElem_mem hi))),
      (Cslib.Logic.PL.mem_occurrences.mp (List.getElem_mem hi)).1⟩
  have hsub0 : ∀ (i : ℕ) (hi : i < occs.length),
      (occUnitRoute B ψ d i)[0]'(by have := (occUnitRoute_props hd hB hi).1; omega) =
        pv (ψ.distinctVars.idxOf occs[i].lit.1) := fun i hi ↦
    route_getElem_zero_of_head? (occUnitRoute_props hd hB hi).1
      (occUnitRoute_props hd hB hi).2.2.1
  have hsubL : ∀ (i : ℕ) (hi : i < occs.length),
      (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1]'(by
        have := (occUnitRoute_props hd hB hi).1; omega) =
        Graph.drawingPosition G d (n + occs[i].clause) := fun i hi ↦
    route_getElem_last_of_getLast? (occUnitRoute_props hd hB hi).1
      (occUnitRoute_props hd hB hi).2.2.2.1
  have hlast_rev : ∀ {a : ℕ} (ha : a < occs.length),
      have _hl : 2 ≤ (occUnitRoute B ψ d a).length := (occUnitRoute_props hd hB ha).1
      UnitVector (((occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 2]).1 -
        ((occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 1]).1,
        ((occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 2]).2 -
          ((occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 1]).2) ∧
        Orthogonal.segment ((occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length -
          1]) ((occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 2]) ⊆
          support (d.2.getD a []) := fun {a} ha ↦ by
    have hl : 2 ≤ (occUnitRoute B ψ d a).length := (occUnitRoute_props hd hB ha).1
    obtain ⟨hu, hs⟩ := step_segment_rev_subset_support hd hB ha (t :=
      (occUnitRoute B ψ d a).length - 1)
      (by omega) (by omega)
    have hel : (occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 1 - 1]'(by omega) =
        (occUnitRoute B ψ d a)[(occUnitRoute B ψ d a).length - 2]'(by omega) :=
          getElem_eq_of_idx_eq _ (by omega)
    rw [hel] at hu hs
    exact ⟨hu, hs⟩
  have : (-4 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 4 ∧ (-4 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 4 := by decide
  refine ⟨?_, ?_, ?_,
    fun i hi j hj hij p hp q hq ↦ wire_cross_route_sep hd hB hi hj hij hp (Or.inl hq),
    fun i hi j hj hij p hp ↦ wire_cross_route_sep hd hB hi hj hij hp (Or.inr rfl), ?_⟩
  · -- (1) Distinct variable rings.
    intro v₁ hv₁ v₂ hv₂ hne p₁ hp₁ p₂ hp₂
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp hp₂
    exact sixteen_le_intDistSq_vertexBoxes (varRingOffsets_inBox hq₁) (varRingOffsets_inBox hq₂)
      fun heq ↦ hne (Graph.OrthogonalDrawing.drawingPosition_injOn hd
        (hv_mem v₁ hv₁) (hv_mem v₂ hv₂) heq)
  · -- (2) Variable ring `(v, a)` vs wire chain `(i, r)`.
    intro v hv a ha i hi r hr
    obtain ⟨hli, hndi, _, _, _, huniti⟩ := occUnitRoute_props hd hB hi
    have hli' : 2 ≤ (occUnitRoute B ψ d i).length := hli
    obtain ⟨_, _, _, _, _, howni⟩ := wireChain_geometry (pos := occs[i].lit.2) hli' hndi huniti
    have ha_off : a < varRingOffsets.length := by rwa [length_varRingOffsets]
    have hq_box := varRingOffsets_inBox (List.getElem_mem ha_off)
    have hvr_get : ((varRingPoints (pv v))[a]'(by rwa [length_varRingPoints])) =
        (18 * (pv v).1 + (varRingOffsets[a]'ha_off).1,
         18 * (pv v).2 + (varRingOffsets[a]'ha_off).2) :=
      getElem_varRingPoints (pv v) (by rwa [length_varRingPoints])
    rcases howni r hr with
      ⟨k, hk, hr_eq, _, hgr⟩ | ⟨ti, hti, hr0, _, hgr⟩ | ⟨ti, hti, xi, hr0, _, hxi, hgr⟩ |
      ⟨ti, hti, xi, hr0, _, hxi, hgr⟩ | ⟨xi, hxi, hr0, hgr⟩
    · rw [hgr]
      obtain ⟨hui, _⟩ := step_segment_subset_support hd hB hi (t := 0) (by omega)
      by_cases hveq : v = ψ.distinctVars.idxOf occs[i].lit.1
      · rw [placed_congr_grid ((hsub0 i hi).trans (congrArg pv hveq.symm)) _ _,
          startStub_vs_varRing (pv v) hui occs[i].lit.2 hk ha, hr_eq]
        exact ⟨fun h ↦ ⟨hveq, h⟩, fun h ↦ h.2⟩
      · have hgne : (occUnitRoute B ψ d i)[0] ≠ pv v := fun heq ↦ hveq
          (Graph.OrthogonalDrawing.drawingPosition_injOn hd
            (hv_mem v hv) (hv_mem _ (hocc_vc i hi).1) (heq.symm.trans (hsub0 i hi)))
        rw [hvr_get]
        have hge := sixteen_le_intDistSq_halfBox_vertexBox hui
          (startStub_inHalfBox _ (List.getElem_mem hk)) hq_box hgne
        exact ⟨fun hlt ↦ (not_lt_of_ge hge hlt).elim, fun h ↦ (hveq h.1).elim⟩
    · rw [hgr, hvr_get]
      have hgne := (interior_point_isolated hd hB hi hti.1 (by omega)).1 v (hv_mem v hv)
      have hge := sixteen_le_intDistSq_corner_vertexBox hq_box hgne
      exact ⟨fun hlt ↦ (not_lt_of_ge hge hlt).elim, fun h ↦ (hr0 h.2.1).elim⟩
    · rw [hgr, hvr_get]
      obtain ⟨hui, _⟩ := step_segment_subset_support hd hB hi (t := ti) (by omega)
      have hge := sixteen_le_intDistSq_halfBox_vertexBox hui
        (axial_inHalfBox ((by decide : ∀ y ∈ ([3, 6, 9] : List ℤ), 1 ≤ y ∧ y ≤ 9) xi hxi)) hq_box
        ((interior_point_isolated hd hB hi hti.1 (by omega)).1 v (hv_mem v hv))
      exact ⟨fun hlt ↦ (not_lt_of_ge hge hlt).elim, fun h ↦ (hr0 h.2.1).elim⟩
    · rw [hgr, hvr_get]
      obtain ⟨hui, _⟩ := step_segment_rev_subset_support hd hB hi hti.1 (by omega)
      have hge := sixteen_le_intDistSq_halfBox_vertexBox hui
        (axial_inHalfBox ((by decide : ∀ y ∈ ([6, 3] : List ℤ), 1 ≤ y ∧ y ≤ 9) xi hxi)) hq_box
        ((interior_point_isolated hd hB hi hti.1 (by omega)).1 v (hv_mem v hv))
      exact ⟨fun hlt ↦ (not_lt_of_ge hge hlt).elim, fun h ↦ (hr0 h.2.1).elim⟩
    · have heli : (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1 - 1]'(by omega) =
          (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 2]'(by omega) :=
            getElem_eq_of_idx_eq _ (by omega)
      rw [heli] at hgr
      rw [hgr, hvr_get]
      obtain ⟨hui, _⟩ := hlast_rev hi
      have hgne : (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1] ≠ pv v := by
        rw [hsubL i hi]
        intro heq
        have := Graph.OrthogonalDrawing.drawingPosition_injOn hd
          (hc_mem _ (hocc_vc i hi).2) (hv_mem v hv) heq
        omega
      have hge := sixteen_le_intDistSq_halfBox_vertexBox hui
        (axial_inHalfBox ((by decide : ∀ y ∈ ([6, 4] : List ℤ), 1 ≤ y ∧ y ≤ 9) xi hxi)) hq_box hgne
      exact ⟨fun hlt ↦ (not_lt_of_ge hge hlt).elim, fun h ↦ (hr0 h.2.1).elim⟩
  · -- (3) Variable ring vs clause point.
    intro v hv p hp i hi
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hui, _⟩ := hlast_rev hi
    refine sixteen_le_intDistSq_halfBox_vertexBox hui cPt_inHalfBox (varRingOffsets_inBox hq) ?_
    rw [hsubL i hi]
    intro heq
    have := Graph.OrthogonalDrawing.drawingPosition_injOn hd
      (hc_mem _ (hocc_vc i hi).2) (hv_mem v hv) heq
    omega
  · -- (6) Clause points `occClausePoint hd hB hi` vs `occClausePoint hd hB hj` (`i ≠ j`).
    intro i hi j hj hij
    obtain ⟨hui, hsi⟩ := hlast_rev hi
    obtain ⟨huj, hsj⟩ := hlast_rev hj
    have hli : 2 ≤ (occUnitRoute B ψ d i).length := (occUnitRoute_props hd hB hi).1
    have hlj : 2 ≤ (occUnitRoute B ψ d j).length := (occUnitRoute_props hd hB hj).1
    by_cases hcl : occs[i].clause = occs[j].clause
    · have hg : (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1]'(by omega) =
      (occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 1]'(by omega) := by
        rw [hsubL i hi, hsubL j hj, hcl]
      have hpl : occClausePoint hd hB hj =
          placed ((occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1])
            (((occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 2]).1 -
              ((occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 1]).1,
             ((occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 2]).2 -
               ((occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 1]).2) (1, 0) :=
        placed_congr_grid hg.symm _ _
      rw [hpl]; dsimp only [occClausePoint]
      rw [clause_cross_dir _ hui huj (clause_entry_dir_ne hd hB hi hj hij hcl)
        (by decide) (by decide)]
      exact ⟨fun _ ↦ hcl, fun _ ↦ ⟨rfl, rfl⟩⟩
    · have hg : (occUnitRoute B ψ d i)[(occUnitRoute B ψ d i).length - 1]'(by omega) ≠
      (occUnitRoute B ψ d j)[(occUnitRoute B ψ d j).length - 1]'(by omega) := by
        rw [hsubL i hi, hsubL j hj]
        intro heq
        have := Graph.OrthogonalDrawing.drawingPosition_injOn hd
          (hc_mem _ (hocc_vc i hi).2) (hc_mem _ (hocc_vc j hj).2) heq
        omega
      have hge := sixteen_le_intDistSq_halfBox hui huj cPt_inHalfBox cPt_inHalfBox hg
        (no_opp_half_across_routes hd hi hj hij hui hsi hsj)
      exact ⟨fun hlt ↦ (not_lt_of_ge hge hlt).elim, fun h ↦ (hcl h).elim⟩

end Papers.arxiv_2605_04715.GISGadget
