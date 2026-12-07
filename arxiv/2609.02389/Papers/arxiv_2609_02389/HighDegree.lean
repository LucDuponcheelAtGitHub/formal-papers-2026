module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "The Class
   Edge-Reconstruction Number of a Maximal Planar Graph Is One or Two", arXiv:2609.02389 (v1),
   https://arxiv.org/abs/2609.02389. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02389.TwoParent

import Mathlib.Algebra.BigOperators.Fin

/-!
# High-Degree Maximal Planar Graphs ($\delta(G) \ge 4$)

This module formalizes the minimum-degree-at-least-four branch of Sergey Ivanov's proof that the
class edge-reconstruction number of every maximal planar graph is at most two
(`arXiv:2609.02389v1`, under standard Lean axioms):

* **Incident flips**: in any spherical triangulation of a finite
  maximal planar graph, every vertex of degree `4` is incident with at least `2` flippable darts
  (`two_le_ncard_flippable_darts_of_vdeg_eq_four`) and every vertex of degree `5` is incident with
  at least `3` flippable darts (`three_le_ncard_flippable_darts_of_vdeg_eq_five`), bundled as
  `incident_flips` (and `incident_flips_degree`).
* **Low--low flip**: if the minimum degree is $\delta \in \{4, 5\}$
  and the set $R = \{w : \deg(w) > \delta\}$ of higher-degree vertices is independent, then there
  exists a flippable dart with both endpoints of degree $\delta$
  (`exists_flippable_dart_low_low`, `exists_flippable_dart_low_low_degree`).
* **The noncubic case**: every finite
  maximal planar graph of minimum degree at least `4` satisfies $\mathrm{Cern}_{\mathcal{M}}(G)
  \le 2$ (`cernM_le_two_of_four_le_vdeg`, `cernM_le_two_of_four_le_degree`), via the three-case
  split on $G[R]$ (edge in $R$, nonempty independent $R$, or $\delta$-regular $R = \varnothing$
  handled by card multiplicity).

## Main declarations

* `Papers.arxiv_2609_02389.two_le_ncard_flippable_darts_of_vdeg_eq_four`,
  `Papers.arxiv_2609_02389.three_le_ncard_flippable_darts_of_vdeg_eq_five`
* `Papers.arxiv_2609_02389.two_le_ncard_flippable_darts_of_degree_eq_four`,
  `Papers.arxiv_2609_02389.three_le_ncard_flippable_darts_of_degree_eq_five`
* `Papers.arxiv_2609_02389.incident_flips`,
  `Papers.arxiv_2609_02389.incident_flips_degree`
* `Papers.arxiv_2609_02389.ncard_flippable_incident_edges_eq`
* `Papers.arxiv_2609_02389.exists_flippable_dart_low_low`,
  `Papers.arxiv_2609_02389.exists_flippable_dart_low_low_degree`
* `Papers.arxiv_2609_02389.cernM_le_two_of_four_le_vdeg`,
  `Papers.arxiv_2609_02389.cernM_le_two_of_four_le_degree`

## Source correspondence

Formalizes Section 4.1 and Appendix D
(, , , and the
proof of ) of
`maximal_planar_edge_reconstruction_v2.tex` (`arXiv:2609.02389v1`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2609_02389

open Equiv Equiv.Perm SimpleGraph

universe u

section Helpers

variable {V : Type u}

private lemma vdeg_eq_ncard_neighborSet (G : SimpleGraph V) (v : V) :
    vdeg G v = (G.neighborSet v).ncard :=
  Nat.card_coe_set_eq (G.neighborSet v)

private lemma vdeg_add_one_le_natCard [Finite V] (G : SimpleGraph V) (v : V) :
    vdeg G v + 1 ≤ Nat.card V := by
  rw [vdeg_eq_ncard_neighborSet]
  have hnot : v ∉ G.neighborSet v := fun h ↦ h.ne rfl
  have hsub : insert v (G.neighborSet v) ⊆ (Set.univ : Set V) := Set.subset_univ _
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), Set.ncard_univ] at hle
  exact hle

private lemma vdeg_deleteEdges_singleton_le [Finite V] {X : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ X.edgeSet) (w : V) :
    vdeg (X.deleteEdges {e}) w ≤ vdeg X w := by
  by_cases hw : w ∈ e
  · rw [vdeg_deleteEdges_singleton_of_mem he hw]
    omega
  · rw [vdeg_deleteEdges_singleton_of_notMem hw]

private lemma exists_link_fin [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {v : V} {d : ℕ} [NeZero d] (hd2 : 2 ≤ d) (hd : vdeg G v = d) :
    ∃ (δ : Fin d → G.Dart) (u : Fin d → V),
      Function.Injective δ ∧ Function.Injective u ∧
      (∀ i, (δ i).fst = v) ∧ (∀ i, (δ i).snd = u i) ∧
      (∀ i, u i ≠ v) ∧ (∀ i, G.Adj v (u i)) ∧
      (∀ i, G.Adj (u i) (u (i + 1))) ∧
      (∀ i, faceOpp M (δ i) = u (i - 1)) ∧
      (∀ i, faceOpp M (δ i).symm = u (i + 1)) := by
  have hnc_v : (G.neighborSet v).ncard = d := (vdeg_eq_ncard_neighborSet G v).symm.trans hd
  have hne_nb : (G.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨w₀, hw₀⟩ := hne_nb
  let d₀ : G.Dart := ⟨(v, w₀), hw₀⟩
  have hnc : (G.neighborSet d₀.fst).ncard = d := hnc_v
  let δ : Fin d → G.Dart := fun i ↦ linkDart M d₀ (i.val : ℤ)
  let u : Fin d → V := fun i ↦ linkVert M d₀ (i.val : ℤ)
  have hu_inj : Function.Injective u := by
    intro i j hij
    have hi : i.val < (G.neighborSet d₀.fst).ncard := hnc.symm ▸ i.isLt
    have hj : j.val < (G.neighborSet d₀.fst).ncard := hnc.symm ▸ j.isLt
    exact Fin.ext (linkVert_inj_nat M d₀ hi hj hij)
  have hδ_snd : ∀ i, (δ i).snd = u i := fun i ↦ (linkVert_def M d₀ (i.val : ℤ)).symm
  have hδ_inj : Function.Injective δ := fun i j hij ↦
    hu_inj ((hδ_snd i).symm.trans ((congrArg (·.snd) hij).trans (hδ_snd j)))
  have hδ_fst : ∀ i, (δ i).fst = v := fun i ↦ linkDart_fst M d₀ (i.val : ℤ)
  have hval_add : ∀ i : Fin d, ((i + 1 : Fin d).val : ℤ) = ((i.val : ℤ) + 1) % (d : ℤ) := by
    intro i
    have hnat : (i + 1 : Fin d).val = (i.val + 1) % d := by
      change (i.val + 1 % d) % d = (i.val + 1) % d
      rw [Nat.mod_eq_of_lt (by omega : 1 < d)]
    rw [hnat, Int.natCast_emod, Nat.cast_add, Nat.cast_one]
  have hrot_step : ∀ i : Fin d, δ (i + 1) = M.rot (δ i) := by
    intro i
    dsimp only [δ]
    have hmod := linkDart_emod_ncard M d₀ ((i.val : ℤ) + 1)
    rw [hnc] at hmod
    rw [hval_add i, hmod, linkDart_add_one]
  have hrot_inv_step : ∀ i : Fin d, M.rot⁻¹ (δ i) = δ (i - 1) := by
    intro i
    have h := hrot_step (i - 1)
    rw [sub_add_cancel] at h
    exact Equiv.Perm.inv_eq_iff_eq.mpr h
  have hface : ∀ i : Fin d, faceOpp M (δ i) = u (i - 1) := by
    intro i
    rw [faceOpp_eq_rot_inv_snd hG hM, hrot_inv_step, hδ_snd]
  have hface_symm : ∀ i : Fin d, faceOpp M (δ i).symm = u (i + 1) := by
    intro i
    rw [faceOpp_symm_eq_rot_snd, ← hrot_step, hδ_snd]
  have hspoke : ∀ i : Fin d, G.Adj v (u i) := fun i ↦ adj_linkVert M d₀ (i.val : ℤ)
  have hne : ∀ i : Fin d, u i ≠ v := fun i ↦ (hspoke i).ne.symm
  have hrim : ∀ i : Fin d, G.Adj (u i) (u (i + 1)) := by
    intro i
    rw [← hface_symm i, ← hδ_snd i]
    exact (faceOpp_adj_fst hG hM (δ i).symm).symm
  exact ⟨δ, u, hδ_inj, hu_inj, hδ_fst, hδ_snd, hne, hspoke, hrim, hface, hface_symm⟩

private lemma card_filter_le_two_of_no_adj_fin5 (p : Fin 5 → Prop) [DecidablePred p]
    (h : ∀ i : Fin 5, ¬ (p i ∧ p (i + 1))) :
    (Finset.univ.filter p).card ≤ 2 := by
  rw [Finset.card_filter, Fin.sum_univ_five]
  have h01 : (if p 0 then 1 else 0) + (if p 1 then 1 else 0) ≤ 1 := by
    have := h 0; split_ifs <;> simp_all
  have h12 : (if p 1 then 1 else 0) + (if p 2 then 1 else 0) ≤ 1 := by
    have := h 1; split_ifs <;> simp_all
  have h23 : (if p 2 then 1 else 0) + (if p 3 then 1 else 0) ≤ 1 := by
    have := h 2; split_ifs <;> simp_all
  have h34 : (if p 3 then 1 else 0) + (if p 4 then 1 else 0) ≤ 1 := by
    have := h 3; split_ifs <;> simp_all
  have h40 : (if p 4 then 1 else 0) + (if p 0 then 1 else 0) ≤ 1 := by
    have := h 4; split_ifs <;> simp_all
  omega

private lemma card_filter_add_card_filter_not_fin5 (p : Fin 5 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun i ↦ ¬ p i).card = 5 := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin 5, (if p i then 1 else 0) + (if ¬ p i then 1 else 0) = 1 := fun i ↦ by
    by_cases hp : p i <;> simp [hp]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
  simp

private lemma not_both_adjacent_blockers_fin5 {G : SimpleGraph V} (hG : G.IsKuratowskiPlanar)
    {v : V} {u : Fin 5 → V} (hinj : Function.Injective u) (hne : ∀ i, u i ≠ v)
    (hspoke : ∀ i, G.Adj v (u i)) (hrim : ∀ i, G.Adj (u i) (u (i + 1)))
    (i : Fin 5) :
    ¬ (G.Adj (u (i - 1)) (u (i + 1)) ∧ G.Adj (u ((i + 1) - 1)) (u ((i + 1) + 1))) := by
  let k : Fin 5 := i - 1
  let u' : Fin 5 → V := fun j ↦ u (j + k)
  have hinj' : Function.Injective u' := fun a b hab ↦ add_right_cancel (hinj hab)
  have hne' : ∀ j, u' j ≠ v := fun j ↦ hne (j + k)
  have hspoke' : ∀ j, G.Adj v (u' j) := fun j ↦ hspoke (j + k)
  have hrim' : ∀ j, G.Adj (u' j) (u' (j + 1)) := fun j ↦ by
    dsimp only [u']
    rw [add_right_comm j 1 k]
    exact hrim (j + k)
  have hcross := not_both_crossing_chords_link_five hG hinj' hne' hspoke' hrim'
  have h0 : (0 : Fin 5) + k = i - 1 := zero_add k
  have h2 : (2 : Fin 5) + k = i + 1 := by
    dsimp only [k]; fin_cases i <;> decide
  have h1 : (1 : Fin 5) + k = (i + 1) - 1 := by
    dsimp only [k]; fin_cases i <;> decide
  have h3 : (3 : Fin 5) + k = (i + 1) + 1 := by
    dsimp only [k]; fin_cases i <;> decide
  simpa only [u', h0, h1, h2, h3] using hcross

end Helpers

/-! ### Incident flippable edges -/

section IncidentFlips

variable {V : Type u}

/-- A degree-`4` vertex in a spherical triangulation of a finite maximal planar graph is incident
with at least `2` flippable darts. -/
theorem two_le_ncard_flippable_darts_of_vdeg_eq_four [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) {v : V}
    (hv : vdeg G v = 4) :
    2 ≤ {d : G.Dart | d.fst = v ∧ IsFlippableDart M d}.ncard := by
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hV4 : 4 ≤ Nat.card V := by
    have := vdeg_add_one_le_natCard G v
    omega
  obtain ⟨δ, u, hδ_inj, hu_inj, hδ_fst, _, hne, hspoke, hrim, hface, hface_symm⟩ :=
    exists_link_fin hG hM (by decide) hv
  have hncross := not_both_crossing_chords_link_four hG.2.1 hu_inj hne hspoke hrim
  have hflip : ∀ i : Fin 4, ¬ G.Adj (u (i - 1)) (u (i + 1)) → IsFlippableDart M (δ i) := by
    intro i hna
    rw [isFlippableDart_iff_not_adj hV4 hG hM, hface i, hface_symm i]
    exact hna
  rw [not_and_or] at hncross
  rcases hncross with h02 | h13
  · have hf1 : IsFlippableDart M (δ 1) := hflip 1 (by simpa using h02)
    have hf3 : IsFlippableDart M (δ 3) := hflip 3 (by
      have h3m : (3 - 1 : Fin 4) = 2 := by decide
      have h3p : (3 + 1 : Fin 4) = 0 := by decide
      rw [h3m, h3p]
      exact fun hadj ↦ h02 hadj.symm)
    have hsub : ({δ 1, δ 3} : Set G.Dart) ⊆ {d : G.Dart | d.fst = v ∧ IsFlippableDart M d} := by
      rintro d (rfl | rfl)
      · exact ⟨hδ_fst 1, hf1⟩
      · exact ⟨hδ_fst 3, hf3⟩
    have hne13 : δ 1 ≠ δ 3 := fun h ↦ absurd (hδ_inj h) (by decide)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair hne13] at hle
  · have hf0 : IsFlippableDart M (δ 0) := hflip 0 (by
      have h0m : (0 - 1 : Fin 4) = 3 := by decide
      have h0p : (0 + 1 : Fin 4) = 1 := by decide
      rw [h0m, h0p]
      exact fun hadj ↦ h13 hadj.symm)
    have hf2 : IsFlippableDart M (δ 2) := hflip 2 (by
      have h2m : (2 - 1 : Fin 4) = 1 := by decide
      have h2p : (2 + 1 : Fin 4) = 3 := by decide
      rw [h2m, h2p]
      exact h13)
    have hsub : ({δ 0, δ 2} : Set G.Dart) ⊆ {d : G.Dart | d.fst = v ∧ IsFlippableDart M d} := by
      rintro d (rfl | rfl)
      · exact ⟨hδ_fst 0, hf0⟩
      · exact ⟨hδ_fst 2, hf2⟩
    have hne02 : δ 0 ≠ δ 2 := fun h ↦ absurd (hδ_inj h) (by decide)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair hne02] at hle

/-- A degree-`5` vertex in a spherical triangulation of a finite maximal planar graph is incident
with at least `3` flippable darts. -/
theorem three_le_ncard_flippable_darts_of_vdeg_eq_five [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) {v : V}
    (hv : vdeg G v = 5) :
    3 ≤ {d : G.Dart | d.fst = v ∧ IsFlippableDart M d}.ncard := by
  classical
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hV4 : 4 ≤ Nat.card V := by
    have := vdeg_add_one_le_natCard G v
    omega
  obtain ⟨δ, u, hδ_inj, hu_inj, hδ_fst, _, hne, hspoke, hrim, hface, hface_symm⟩ :=
    exists_link_fin hG hM (by decide) hv
  let B : Fin 5 → Prop := fun i ↦ G.Adj (u (i - 1)) (u (i + 1))
  have hB_le : (Finset.univ.filter B).card ≤ 2 :=
    card_filter_le_two_of_no_adj_fin5 B fun i ↦
      not_both_adjacent_blockers_fin5 hG.2.1 hu_inj hne hspoke hrim i
  have hF_ge : 3 ≤ (Finset.univ.filter fun i : Fin 5 ↦ ¬ B i).card := by
    have hadd := card_filter_add_card_filter_not_fin5 B
    omega
  let F : Set (Fin 5) := ↑(Finset.univ.filter fun i : Fin 5 ↦ ¬ B i)
  have hsub : δ '' F ⊆ {d : G.Dart | d.fst = v ∧ IsFlippableDart M d} := by
    rintro _ ⟨i, hi, rfl⟩
    have hnb : ¬ B i := (Finset.mem_filter.mp hi).2
    refine ⟨hδ_fst i, ?_⟩
    rw [isFlippableDart_iff_not_adj hV4 hG hM, hface i, hface_symm i]
    exact hnb
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_image_of_injective F hδ_inj, Set.ncard_coe_finset] at hle
  exact hF_ge.trans hle

/-- Degree-based form of `two_le_ncard_flippable_darts_of_vdeg_eq_four`. -/
theorem two_le_ncard_flippable_darts_of_degree_eq_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalPlanarGraph) {M : RotationMap G}
    (hM : M.IsSpherical) {v : V} (hv : G.degree v = 4) :
    2 ≤ {d : G.Dart | d.fst = v ∧ IsFlippableDart M d}.ncard :=
  two_le_ncard_flippable_darts_of_vdeg_eq_four hG hM ((vdeg_eq_degree G v).trans hv)

/-- Degree-based form of `three_le_ncard_flippable_darts_of_vdeg_eq_five`. -/
theorem three_le_ncard_flippable_darts_of_degree_eq_five [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalPlanarGraph) {M : RotationMap G}
    (hM : M.IsSpherical) {v : V} (hv : G.degree v = 5) :
    3 ≤ {d : G.Dart | d.fst = v ∧ IsFlippableDart M d}.ncard :=
  three_le_ncard_flippable_darts_of_vdeg_eq_five hG hM ((vdeg_eq_degree G v).trans hv)

/-- **Incident flips lemma**: in a maximal planar triangulation, a
degree-`4` vertex is incident with at least `2` flippable darts and a degree-`5` vertex is
incident with at least `3` flippable darts. -/
theorem incident_flips [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) :
    (∀ v : V, vdeg G v = 4 → 2 ≤ {d : G.Dart | d.fst = v ∧ IsFlippableDart M d}.ncard) ∧
    (∀ v : V, vdeg G v = 5 → 3 ≤ {d : G.Dart | d.fst = v ∧ IsFlippableDart M d}.ncard) :=
  ⟨fun _ hv ↦ two_le_ncard_flippable_darts_of_vdeg_eq_four hG hM hv,
   fun _ hv ↦ three_le_ncard_flippable_darts_of_vdeg_eq_five hG hM hv⟩

/-- Degree-based form of `incident_flips` when `[Fintype V]` and
`[DecidableRel G.Adj]` are available. -/
theorem incident_flips_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical) :
    (∀ v : V, G.degree v = 4 → 2 ≤ {d : G.Dart | d.fst = v ∧ IsFlippableDart M d}.ncard) ∧
    (∀ v : V, G.degree v = 5 → 3 ≤ {d : G.Dart | d.fst = v ∧ IsFlippableDart M d}.ncard) :=
  ⟨fun _ hv ↦ two_le_ncard_flippable_darts_of_degree_eq_four hG hM hv,
   fun _ hv ↦ three_le_ncard_flippable_darts_of_degree_eq_five hG hM hv⟩

/-- Flippable darts based at `v` are in bijection with flippable undirected edges incident to `v`,
so both sets have equal cardinality. -/
theorem ncard_flippable_incident_edges_eq [Finite V] {G : SimpleGraph V}
    (M : RotationMap G) (v : V) :
    {e : Sym2 V | ∃ d : G.Dart, d.fst = v ∧ IsFlippableDart M d ∧ d.edge = e}.ncard =
      {d : G.Dart | d.fst = v ∧ IsFlippableDart M d}.ncard := by
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let S : Set G.Dart := {d : G.Dart | d.fst = v ∧ IsFlippableDart M d}
  have heq : {e : Sym2 V | ∃ d : G.Dart, d.fst = v ∧ IsFlippableDart M d ∧ d.edge = e} =
      Dart.edge '' S := by
    ext e
    simp [S, and_assoc]
  rw [heq]
  refine Set.ncard_image_iff (Set.toFinite S) |>.mpr ?_
  intro d₁ hd₁ d₂ hd₂ hedge
  change s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd) at hedge
  rw [hd₁.1, hd₂.1, Sym2.eq_iff] at hedge
  apply Dart.ext
  apply Prod.ext
  · exact hd₁.1.trans hd₂.1.symm
  · rcases hedge with ⟨_, hsnd⟩ | ⟨h1, _⟩
    · exact hsnd
    · exact absurd (hd₂.1.trans h1) d₂.adj.ne

end IncidentFlips

/-! ### Low--low flippable edge -/

section LowLowFlip

variable {V : Type u}

/-- **Low--low flip lemma**: let `G` be a finite maximal planar graph with spherical rotation map
`M` and minimum degree `δ ∈ {4, 5}`. If the set `{w : V | δ < vdeg G w}` of higher-degree vertices
is independent, then `G` admits a flippable dart whose endpoints both have degree `δ`. -/
theorem exists_flippable_dart_low_low [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {δ : ℕ} (hδ : δ ∈ ({4, 5} : Set ℕ))
    (hmin : (∀ w : V, δ ≤ vdeg G w) ∧ ∃ w : V, vdeg G w = δ)
    (hRind : ∀ x ∈ ({w : V | δ < vdeg G w}), ∀ y ∈ ({w : V | δ < vdeg G w}), ¬ G.Adj x y) :
    ∃ d : G.Dart, IsFlippableDart M d ∧ vdeg G d.fst = δ ∧ vdeg G d.snd = δ := by
  classical
  let R : Set V := {w : V | δ < vdeg G w}
  obtain ⟨v, hv⟩ := hmin.2
  have hδ45 : δ = 4 ∨ δ = 5 := by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hδ
  have hV4 : 4 ≤ Nat.card V := by
    have := vdeg_add_one_le_natCard G v
    omega
  by_contra hno
  push Not at hno
  rcases hδ45 with rfl | rfl
  · obtain ⟨d_link, u, _, hu_inj, hd_fst, hd_snd, hne, hspoke, hrim, hface, hface_symm⟩ :=
      exists_link_fin hG hM (by decide) hv
    have hblocked : ∀ i : Fin 4, u i ∉ R → G.Adj (u (i - 1)) (u (i + 1)) := by
      intro i hi
      have hdeg_ge : 4 ≤ vdeg G (u i) := hmin.1 (u i)
      have hdeg_not_gt : ¬ 4 < vdeg G (u i) := hi
      have hdeg_ui : vdeg G (u i) = 4 := by omega
      have hnf : ¬ IsFlippableDart M (d_link i) := fun hf ↦
        hno (d_link i) hf (hd_fst i ▸ hv) (hd_snd i ▸ hdeg_ui)
      rw [isFlippableDart_iff_not_adj hV4 hG hM, hface i, hface_symm i, not_not] at hnf
      exact hnf
    have h02_imp : u 0 ∉ R ∨ u 2 ∉ R → G.Adj (u 1) (u 3) := by
      rintro (h0 | h2)
      · have h := hblocked 0 h0
        have h0m : (0 - 1 : Fin 4) = 3 := by decide
        have h0p : (0 + 1 : Fin 4) = 1 := by decide
        rw [h0m, h0p] at h
        exact h.symm
      · have h := hblocked 2 h2
        have h2m : (2 - 1 : Fin 4) = 1 := by decide
        have h2p : (2 + 1 : Fin 4) = 3 := by decide
        rw [h2m, h2p] at h
        exact h
    have h13_imp : u 1 ∉ R ∨ u 3 ∉ R → G.Adj (u 0) (u 2) := by
      rintro (h1 | h3)
      · have h := hblocked 1 h1
        have h1m : (1 - 1 : Fin 4) = 0 := by decide
        have h1p : (1 + 1 : Fin 4) = 2 := by decide
        rw [h1m, h1p] at h
        exact h
      · have h := hblocked 3 h3
        have h3m : (3 - 1 : Fin 4) = 2 := by decide
        have h3p : (3 + 1 : Fin 4) = 0 := by decide
        rw [h3m, h3p] at h
        exact h.symm
    by_cases h02R : u 0 ∈ R ∧ u 2 ∈ R
    · have hu1L : u 1 ∉ R := fun h1R ↦ hRind (u 0) h02R.1 (u 1) h1R (hrim 0)
      exact hRind (u 0) h02R.1 (u 2) h02R.2 (h13_imp (Or.inl hu1L))
    · by_cases h13R : u 1 ∈ R ∧ u 3 ∈ R
      · have hu2L : u 2 ∉ R := fun h2R ↦ hRind (u 1) h13R.1 (u 2) h2R (hrim 1)
        exact hRind (u 1) h13R.1 (u 3) h13R.2 (h02_imp (Or.inr hu2L))
      · rw [not_and_or] at h02R h13R
        exact not_both_crossing_chords_link_four hG.2.1 hu_inj hne hspoke hrim
          ⟨h13_imp h13R, h02_imp h02R⟩
  · obtain ⟨d_link, u, _, hu_inj, hd_fst, hd_snd, hne, hspoke, hrim, hface, hface_symm⟩ :=
      exists_link_fin hG hM (by decide) hv
    let B : Fin 5 → Prop := fun i ↦ G.Adj (u (i - 1)) (u (i + 1))
    have hR_le : (Finset.univ.filter fun i : Fin 5 ↦ u i ∈ R).card ≤ 2 :=
      card_filter_le_two_of_no_adj_fin5 (fun i ↦ u i ∈ R) fun i ⟨h1, h2⟩ ↦
        hRind (u i) h1 (u (i + 1)) h2 (hrim i)
    have hL_ge : 3 ≤ (Finset.univ.filter fun i : Fin 5 ↦ u i ∉ R).card := by
      have hadd := card_filter_add_card_filter_not_fin5 (fun i : Fin 5 ↦ u i ∈ R)
      omega
    have hL_sub_B : (Finset.univ.filter fun i : Fin 5 ↦ u i ∉ R) ⊆ Finset.univ.filter B := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      have hdeg_ge : 5 ≤ vdeg G (u i) := hmin.1 (u i)
      have hdeg_not_gt : ¬ 5 < vdeg G (u i) := hi.2
      have hdeg_ui : vdeg G (u i) = 5 := by omega
      have hnf : ¬ IsFlippableDart M (d_link i) := fun hf ↦
        hno (d_link i) hf (hd_fst i ▸ hv) (hd_snd i ▸ hdeg_ui)
      rw [isFlippableDart_iff_not_adj hV4 hG hM, hface i, hface_symm i, not_not] at hnf
      exact hnf
    have hB_ge : 3 ≤ (Finset.univ.filter B).card :=
      hL_ge.trans (Finset.card_le_card hL_sub_B)
    have hB_le : (Finset.univ.filter B).card ≤ 2 :=
      card_filter_le_two_of_no_adj_fin5 B fun i ↦
        not_both_adjacent_blockers_fin5 hG.2.1 hu_inj hne hspoke hrim i
    omega

/-- Degree-based form of `exists_flippable_dart_low_low`: if `G` is a finite maximal planar graph
with spherical rotation map `M`, minimum degree `δ ∈ {4, 5}`, and independent higher-degree set
`{w : V | δ < G.degree w}`, then `G` admits a flippable dart whose endpoints both have degree
`δ`. -/
theorem exists_flippable_dart_low_low_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {δ : ℕ} (hδ : δ ∈ ({4, 5} : Set ℕ))
    (hmin : (∀ w : V, δ ≤ G.degree w) ∧ ∃ w : V, G.degree w = δ)
    (hRind : ∀ x ∈ ({w : V | δ < G.degree w}), ∀ y ∈ ({w : V | δ < G.degree w}), ¬ G.Adj x y) :
    ∃ d : G.Dart, IsFlippableDart M d ∧ G.degree d.fst = δ ∧ G.degree d.snd = δ := by
  have hmin' : (∀ w : V, δ ≤ vdeg G w) ∧ ∃ w : V, vdeg G w = δ := by
    simpa only [vdeg_eq_degree] using hmin
  have hRind' : ∀ x ∈ ({w : V | δ < vdeg G w}), ∀ y ∈ ({w : V | δ < vdeg G w}), ¬ G.Adj x y := by
    simpa only [vdeg_eq_degree] using hRind
  obtain ⟨d, hf, h1, h2⟩ := exists_flippable_dart_low_low hG hM hδ hmin' hRind'
  rw [vdeg_eq_degree] at h1 h2
  exact ⟨d, hf, h1, h2⟩

end LowLowFlip

/-! ### The noncubic case -/

section HighDegree

variable {V : Type u}

private lemma exists_subdeck_le_two_of_notMem_flip_edgeDeck [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {d : G.Dart} (hf : IsFlippableDart M d) {g : Sym2 V} (hg : g ∈ G.edgeSet)
    (hne : g ≠ d.edge)
    (hnot : unlabeledClass (G.deleteEdges {g}) ∉ edgeDeck (flipGraph M d)) :
    ∃ S : Multiset UnlabeledGraph, S.card ≤ 2 ∧ IdentifiesWithinM G S := by
  let X₁ := unlabeledClass (G.deleteEdges {d.edge})
  let X₂ := unlabeledClass (G.deleteEdges {g})
  have hne_sub : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) ≠ ⟨g, hg⟩ := fun h ↦
    hne (congrArg Subtype.val h).symm
  have hcnt0 : (edgeDeck (flipGraph M d)).count X₂ = 0 := Multiset.count_eq_zero.mpr hnot
  have hcnt_pos : 0 < ({X₁, X₂} : Multiset UnlabeledGraph).count X₂ :=
    Multiset.count_pos.mpr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self X₂))
  have hid := identifiesWithinM_pair_of_count_lt hG hM hf hne_sub (hcnt0.symm ▸ hcnt_pos)
  exact ⟨{X₁, X₂}, by simp, hid⟩

private lemma exists_adj_of_walk_pred {G : SimpleGraph V} {P : V → Prop} {x y : V}
    (p : G.Walk x y) (hx : P x) (hy : ¬ P y) :
    ∃ a b : V, G.Adj a b ∧ P a ∧ ¬ P b := by
  induction p with
  | nil => exact absurd hx hy
  | @cons u u' w huv q ih =>
    by_cases hu' : P u'
    · exact ih hu' hy
    · exact ⟨u, u', huv, hx, hu'⟩

private lemma notMem_left_or_right_of_ne_sym2 {x y : V} {f : Sym2 V}
    (hxy : x ≠ y) (hf : f ≠ s(x, y)) : x ∉ f ∨ y ∉ f := by
  induction f using Sym2.ind with | _ a b =>
  by_contra h
  push Not at h
  obtain ⟨hx, hy⟩ := h
  rw [Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with h' | h'
  · exact hxy h'.symm
  · subst h'; exact hf rfl
  · subst h'; exact hf Sym2.eq_swap
  · exact hxy h'.symm

private lemma exists_flippable_dart_at_vdeg_four_or_five [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {v : V} (hv : vdeg G v = 4 ∨ vdeg G v = 5) :
    ∃ d : G.Dart, d.fst = v ∧ IsFlippableDart M d := by
  have hpos : 0 < {d : G.Dart | d.fst = v ∧ IsFlippableDart M d}.ncard := by
    rcases hv with h4 | h5
    · have := two_le_ncard_flippable_darts_of_vdeg_eq_four hG hM h4; omega
    · have := three_le_ncard_flippable_darts_of_vdeg_eq_five hG hM h5; omega
  exact Set.nonempty_of_ncard_ne_zero hpos.ne'

private lemma exists_subdeck_case1 [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {δ : ℕ} (hδ : δ = 4 ∨ δ = 5)
    (hmin : (∀ w : V, δ ≤ vdeg G w) ∧ ∃ w : V, vdeg G w = δ)
    {a b : V} (hab : G.Adj a b) (ha : vdeg G a ≠ δ) (hb : vdeg G b ≠ δ) :
    ∃ S : Multiset UnlabeledGraph, S.card ≤ 2 ∧ IdentifiesWithinM G S := by
  obtain ⟨v, hv⟩ := hmin.2
  have hv45 : vdeg G v = 4 ∨ vdeg G v = 5 := hv ▸ hδ
  obtain ⟨d, hd_fst, hf⟩ := exists_flippable_dart_at_vdeg_four_or_five hG hM hv45
  let g : Sym2 V := s(a, b)
  have hg : g ∈ G.edgeSet := G.mem_edgeSet.mpr hab
  have hne : g ≠ d.edge := by
    intro heq
    change s(a, b) = s(d.fst, d.snd) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact ha (hd_fst ▸ hv)
    · exact hb (hd_fst ▸ hv)
  have hG_ge : ∀ w : V, δ ≤ vdeg (G.deleteEdges {g}) w := by
    intro w
    by_cases hw : w ∈ g
    · rw [vdeg_deleteEdges_singleton_of_mem hg hw]
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · have := hmin.1 w; omega
      · have := hmin.1 w; omega
    · rw [vdeg_deleteEdges_singleton_of_notMem hw]
      exact hmin.1 w
  refine exists_subdeck_le_two_of_notMem_flip_edgeDeck hG hM hf hg hne fun hmem ↦ ?_
  obtain ⟨f, hf_edge, hcard_eq⟩ := mem_edgeDeck_iff.mp hmem
  obtain ⟨φ⟩ := unlabeledClass_eq_iff.mp hcard_eq
  have hH_fst : vdeg (flipGraph M d) d.fst = δ - 1 := by
    rw [vdeg_flipGraph_fst hG hM hf, hd_fst, hv]
  have hle : vdeg (G.deleteEdges {g}) (φ d.fst) ≤ δ - 1 := by
    rw [vdeg_eq_of_iso φ d.fst, ← hH_fst]
    exact vdeg_deleteEdges_singleton_le hf_edge d.fst
  have hge := hG_ge (φ d.fst)
  omega

private lemma exists_subdeck_case2 [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {δ : ℕ} (hδ : δ = 4 ∨ δ = 5)
    (hmin : (∀ w : V, δ ≤ vdeg G w) ∧ ∃ w : V, vdeg G w = δ)
    (hRne : ({w : V | vdeg G w ≠ δ}).Nonempty)
    (hRind : ∀ x ∈ ({w : V | vdeg G w ≠ δ}), ∀ y ∈ ({w : V | vdeg G w ≠ δ}), ¬ G.Adj x y) :
    ∃ S : Multiset UnlabeledGraph, S.card ≤ 2 ∧ IdentifiesWithinM G S := by
  have hδ_mem : δ ∈ ({4, 5} : Set ℕ) := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hδ
  obtain ⟨d, hf, hd1, hd2⟩ := exists_flippable_dart_low_low hG hM hδ_mem hmin
    (fun x hx y hy ↦ hRind x (ne_of_gt hx) y (ne_of_gt hy))
  obtain ⟨r₀, hr₀⟩ := hRne
  have hconn : G.Connected := connected_of_isMaximalPlanarGraph hG
  obtain ⟨p⟩ := hconn d.fst r₀
  obtain ⟨a, b, hab, ha, hb⟩ :=
    exists_adj_of_walk_pred (P := fun w ↦ vdeg G w = δ) p hd1 hr₀
  let g : Sym2 V := s(a, b)
  have hg : g ∈ G.edgeSet := G.mem_edgeSet.mpr hab
  have hne : g ≠ d.edge := by
    intro heq
    change s(a, b) = s(d.fst, d.snd) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hb hd2
    · exact hb hd1
  have huniq : ∀ w : V, vdeg (G.deleteEdges {g}) w ≤ δ - 1 → w = a := by
    intro w hw
    by_contra hwa
    by_cases hwb : w = b
    · subst hwb
      have hdeg : vdeg (G.deleteEdges {g}) w = vdeg G w - 1 :=
        vdeg_deleteEdges_singleton_of_mem hg (by simp [g])
      have hge := hmin.1 w
      omega
    · have hdeg : vdeg (G.deleteEdges {g}) w = vdeg G w :=
        vdeg_deleteEdges_singleton_of_ne hwa hwb
      have hge := hmin.1 w
      omega
  refine exists_subdeck_le_two_of_notMem_flip_edgeDeck hG hM hf hg hne fun hmem ↦ ?_
  obtain ⟨f, hf_edge, hcard_eq⟩ := mem_edgeDeck_iff.mp hmem
  obtain ⟨φ⟩ := unlabeledClass_eq_iff.mp hcard_eq
  have h1 : vdeg (G.deleteEdges {g}) (φ d.fst) ≤ δ - 1 := by
    rw [vdeg_eq_of_iso φ d.fst]
    calc vdeg ((flipGraph M d).deleteEdges {f}) d.fst
        ≤ vdeg (flipGraph M d) d.fst := vdeg_deleteEdges_singleton_le hf_edge d.fst
      _ = δ - 1 := by rw [vdeg_flipGraph_fst hG hM hf, hd1]
  have h2 : vdeg (G.deleteEdges {g}) (φ d.snd) ≤ δ - 1 := by
    rw [vdeg_eq_of_iso φ d.snd]
    calc vdeg ((flipGraph M d).deleteEdges {f}) d.snd
        ≤ vdeg (flipGraph M d) d.snd := vdeg_deleteEdges_singleton_le hf_edge d.snd
      _ = δ - 1 := by rw [vdeg_flipGraph_snd hG hM hf, hd2]
  exact d.adj.ne (φ.injective ((huniq _ h1).trans (huniq _ h2).symm))

private lemma exists_subdeck_case3 [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {δ : ℕ} (hδ : δ = 4 ∨ δ = 5) (hreg : ∀ w : V, vdeg G w = δ) :
    ∃ S : Multiset UnlabeledGraph, S.card ≤ 2 ∧ IdentifiesWithinM G S := by
  have hVne : Nonempty V := by
    have h3 : 3 ≤ Nat.card V := hG.1
    exact (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨v₀⟩ := hVne
  obtain ⟨d, _, hf⟩ := exists_flippable_dart_at_vdeg_four_or_five hG hM (hreg v₀ ▸ hδ)
  have hex_nb : ∃ w : V, G.Adj d.fst w ∧ w ≠ d.snd := by
    by_contra hno
    push Not at hno
    have hsub : G.neighborSet d.fst ⊆ {d.snd} := fun w hw ↦ hno w hw
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [← vdeg_eq_ncard_neighborSet, hreg d.fst, Set.ncard_singleton] at hle
    omega
  obtain ⟨w, hdw, hw_ne⟩ := hex_nb
  let g : Sym2 V := s(d.fst, w)
  have hg : g ∈ G.edgeSet := G.mem_edgeSet.mpr hdw
  have hne : g ≠ d.edge := by
    intro heq
    change s(d.fst, w) = s(d.fst, d.snd) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hw_ne h
    · exact d.adj.ne h
  let H := flipGraph M d
  let x := faceOpp M d
  let y := faceOpp M d.symm
  let X₁ := unlabeledClass (G.deleteEdges {d.edge})
  let X₂ := unlabeledClass (G.deleteEdges {g})
  have hdeg_x : vdeg H x = δ + 1 := by
    rw [vdeg_flipGraph_faceOpp hG hM hf, hreg x]
  have hdeg_y : vdeg H y = δ + 1 := by
    rw [vdeg_flipGraph_faceOpp_symm hG hM hf, hreg y]
  have honly : ∀ f ∈ H.edgeSet, unlabeledClass (H.deleteEdges {f}) = X₂ → f = s(x, y) := by
    intro f hf_edge hcard_eq
    obtain ⟨φ⟩ := unlabeledClass_eq_iff.mp hcard_eq
    by_contra hf_ne
    rcases notMem_left_or_right_of_ne_sym2 hf.1 hf_ne with hx | hy
    · have h1 : vdeg (G.deleteEdges {g}) (φ x) = δ + 1 := by
        rw [vdeg_eq_of_iso φ x, vdeg_deleteEdges_singleton_of_notMem hx, hdeg_x]
      have h2 : vdeg (G.deleteEdges {g}) (φ x) ≤ δ := by
        simpa only [hreg (φ x)] using vdeg_deleteEdges_singleton_le hg (φ x)
      omega
    · have h1 : vdeg (G.deleteEdges {g}) (φ y) = δ + 1 := by
        rw [vdeg_eq_of_iso φ y, vdeg_deleteEdges_singleton_of_notMem hy, hdeg_y]
      have h2 : vdeg (G.deleteEdges {g}) (φ y) ≤ δ := by
        simpa only [hreg (φ y)] using vdeg_deleteEdges_singleton_le hg (φ y)
      omega
  have hne_sub : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) ≠ ⟨g, hg⟩ := fun h ↦
    hne (congrArg Subtype.val h).symm
  have hcount : (edgeDeck H).count X₂ < ({X₁, X₂} : Multiset UnlabeledGraph).count X₂ := by
    by_cases hX : X₁ = X₂
    · have hsub : {f ∈ H.edgeSet | unlabeledClass (H.deleteEdges {f}) = X₂} ⊆ {s(x, y)} :=
        fun f ⟨hf_edge, heq⟩ ↦ honly f hf_edge heq
      have hle1 : (edgeDeck H).count X₂ ≤ 1 := by
        rw [count_edgeDeck_eq_ncard]
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_singleton] at hle
      have hpair : ({X₁, X₂} : Multiset UnlabeledGraph).count X₂ = 2 := by
        rw [hX]
        change (X₂ ::ₘ X₂ ::ₘ 0).count X₂ = 2
        simp
      omega
    · have hnot : X₂ ∉ edgeDeck H := by
        intro hmem
        obtain ⟨f, hf_edge, hcard_eq⟩ := mem_edgeDeck_iff.mp hmem
        have hf_eq : f = s(x, y) := honly f hf_edge hcard_eq
        rw [hf_eq, flipGraph_deleteEdges_newEdge hf] at hcard_eq
        exact hX hcard_eq
      have h0 : (edgeDeck H).count X₂ = 0 := Multiset.count_eq_zero.mpr hnot
      have hpos : 0 < ({X₁, X₂} : Multiset UnlabeledGraph).count X₂ :=
        Multiset.count_pos.mpr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self X₂))
      omega
  have hid := identifiesWithinM_pair_of_count_lt hG hM hf hne_sub hcount
  exact ⟨{X₁, X₂}, by simp, hid⟩

/-- **The noncubic case (subdeck witness form)**: every finite maximal
planar graph with minimum degree at least `4` admits a selected subdeck of size at most `2` that
identifies `G` within the class of maximal planar graphs. -/
theorem exists_subdeck_card_le_two_of_four_le_vdeg [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) (hmin : ∀ v : V, 4 ≤ vdeg G v) :
    ∃ S : Multiset UnlabeledGraph, S.card ≤ 2 ∧ IdentifiesWithinM G S := by
  obtain ⟨M, hM⟩ := exists_spherical_rotationMap_of_isMaximalPlanarGraph hG
  obtain ⟨v₅, hv₅⟩ := exists_ncard_neighborSet_le_five_of_isMaximalPlanarGraph hG
  rw [← vdeg_eq_ncard_neighborSet] at hv₅
  have hδ_exists : ∃ δ : ℕ, (δ = 4 ∨ δ = 5) ∧ (∀ w : V, δ ≤ vdeg G w) ∧ ∃ w : V, vdeg G w = δ := by
    by_cases h4 : ∃ w : V, vdeg G w = 4
    · exact ⟨4, Or.inl rfl, hmin, h4⟩
    · push Not at h4
      have hge5 : ∀ w : V, 5 ≤ vdeg G w := fun w ↦ by
        have hw4 := hmin w
        have hne4 := h4 w
        omega
      have hv5_eq : vdeg G v₅ = 5 := by
        have := hge5 v₅
        omega
      exact ⟨5, Or.inr rfl, hge5, ⟨v₅, hv5_eq⟩⟩
  obtain ⟨δ, hδ, hδ_le, hδ_ex⟩ := hδ_exists
  let R : Set V := {w : V | vdeg G w ≠ δ}
  by_cases hRne : R.Nonempty
  · by_cases hRind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y
    · exact exists_subdeck_case2 hG hM hδ ⟨hδ_le, hδ_ex⟩ hRne hRind
    · push Not at hRind
      obtain ⟨a, ha, b, hb, hab⟩ := hRind
      exact exists_subdeck_case1 hG hM hδ ⟨hδ_le, hδ_ex⟩ hab ha hb
  · have hreg : ∀ w : V, vdeg G w = δ := fun w ↦ by
      by_contra hne
      exact hRne ⟨w, hne⟩
    exact exists_subdeck_case3 hG hM hδ hreg

/-- **The noncubic case**: every finite maximal planar graph with
minimum degree at least `4` has class edge-reconstruction number at most `2`. -/
theorem cernM_le_two_of_four_le_vdeg [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) (hmin : ∀ v : V, 4 ≤ vdeg G v) :
    cernM G ≤ 2 :=
  cernM_le_two_of_exists_subdeck (exists_subdeck_card_le_two_of_four_le_vdeg hG hmin)

/-- Degree-based form of `cernM_le_two_of_four_le_vdeg`. -/
theorem cernM_le_two_of_four_le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsMaximalPlanarGraph) (hmin : ∀ v : V, 4 ≤ G.degree v) :
    cernM G ≤ 2 :=
  cernM_le_two_of_four_le_vdeg hG fun v ↦ by
    rw [vdeg_eq_degree]
    exact hmin v

end HighDegree

end Papers.arxiv_2609_02389
