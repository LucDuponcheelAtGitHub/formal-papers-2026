module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Meddaugh, Elyssa Stephens,
   "Shadowing and inverse shadowing in spaces retractable onto graphs", arXiv:2608.28845 (v2),
   https://arxiv.org/abs/2608.28845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28845.PerturbationHelpers
public import PaperLib.Topology.Connected.TautCover

/-!
# Connected Graph Pieces and Free-Arc Transition Paths

Graph-level construction lemmas for `arXiv:2608.28845v2` (*Shadowing and inverse shadowing in
spaces retractable onto graphs* by Jonathan Meddaugh and Elyssa Stephens): building open connected
graph neighborhoods `G_i` separated from non-adjacent cover closures, partitioning free arcs into
subintervals `[u_j, v_j]`, and realizing transition paths across free arcs.

## Main declarations

- `Papers.arxiv_2608_28845.exists_graph_piece_open_connected`: existence of open connected
  graph neighborhoods `G_i` containing `F_G '' V i`, separated from non-adjacent cover closures,
  and intersecting `coverCore V j` for every `j ∈ φ i`.
- `Papers.arxiv_2608_28845.subintervalU`, `Papers.arxiv_2608_28845.subintervalV`,
  `Papers.arxiv_2608_28845.subintervalW`, `Papers.arxiv_2608_28845.subinterval_order`:
  explicit `2k + 1`-subdivision coordinates along a free arc.
- `Papers.arxiv_2608_28845.exists_arc_path_for_index`: continuous path in `G_set α.1` matching
  prescribed endpoints outside `[c'', d'']` and mapping each `[u_j, v_j]` onto the target free
  arc `(j, α.1.succ)`.

## Source correspondence

- Compiled source: `Genericity_of_Shadowing_2-UpdatedforArxive.tex`
  (`arXiv:2608.28845v2`, Section 3, lines 210–279).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2608_28845/Errata.lean` for the
Section 3 (line 295) closure-separation repair realized by `exists_graph_piece_open_connected`.
-/

@[expose] public section

namespace Papers.arxiv_2608_28845

section GraphPiecesAndPaths

open Set Function TopologicalSpace

/-- Construct an open connected neighborhood `G_i ⊆ G` containing `F_G '' V i`, contained in
`⋃ u ∈ φ, V u`, having closure disjoint from `closure (V l)` for every `l ∉ φ`, and meeting
`coverCore V j` for every `j ∈ φ`. -/
lemma exists_graph_piece_open_connected {G : Type*} [MetricSpace G]
    (hG : TopologicalSpace.IsTopologicalGraph G) {k : ℕ}
    (V : Fin k → Set G) (hV_open : ∀ i, IsOpen (V i)) (hV_univ : (⋃ i, V i) = Set.univ)
    (hV_conn : ∀ i, IsConnected (V i)) (hV_core : ∀ i, (TopologicalSpace.coverCore V i).Nonempty)
    (hV_taut : TopologicalSpace.IsTautCover V)
    (hV_bridge : ∀ j t : Fin k, j ≠ t → (V j ∩ V t).Nonempty →
      ∃ p ∈ TopologicalSpace.coverCore V j, ∃ J : Set G,
        IsCompact J ∧ IsConnected J ∧ p ∈ J ∧ (J ∩ V t).Nonempty ∧
          ∀ l : Fin k, l ≠ j → l ≠ t → Disjoint J (closure (V l)))
    (F_G : C(G, G)) (i : Fin k) :
    let φF : Set (Fin k) := {m : Fin k | (F_G '' V i ∩ V m).Nonempty}
    let φ : Set (Fin k) := {j : Fin k | ∃ m ∈ φF, (V j ∩ V m).Nonempty}
    ∃ G_i : Set G,
      IsOpen G_i ∧
      IsConnected G_i ∧
      F_G '' V i ⊆ G_i ∧
      G_i ⊆ ⋃ u ∈ φ, V u ∧
      (∀ l ∉ φ, Disjoint (closure G_i) (closure (V l))) ∧
      (∀ j ∈ φ, (G_i ∩ TopologicalSpace.coverCore V j).Nonempty) := by
  classical
  have : CompactSpace G := hG.compactSpace
  have : T2Space G := hG.t2Space
  have : LocallyConnectedSpace G := hG.locallyConnectedSpace
  intro φF φ
  have hφF_sub : φF ⊆ φ := fun m hm ↦ ⟨m, hm, by simpa using (hV_conn m).nonempty⟩
  let K_i : Set G := closure (F_G '' V i)
  have hK_comp : IsCompact K_i := isClosed_closure.isCompact
  have hK_conn : IsConnected K_i := ((hV_conn i).image F_G F_G.continuous.continuousOn).closure
  have hm_sub_union : ∀ m ∈ φF, closure (V m) ⊆ ⋃ u ∈ φ, V u := by
    intro m hm z hz
    obtain ⟨u, hzu⟩ := mem_iUnion.mp (hV_univ ▸ mem_univ z)
    have hinter : (closure (V u) ∩ closure (V m)).Nonempty :=
      ⟨z, subset_closure hzu, hz⟩
    have huv : (V u ∩ V m).Nonempty := (isTautCover_iff.mp hV_taut).2.1 u m hinter
    exact mem_iUnion₂.mpr ⟨u, ⟨m, hm, huv⟩, hzu⟩
  have hm_disj : ∀ m ∈ φF, ∀ l ∉ φ, Disjoint (closure (V m)) (closure (V l)) := by
    intro m hm l hl
    rw [disjoint_left]
    intro z hzm hzl
    have huv : (V l ∩ V m).Nonempty :=
      (isTautCover_iff.mp hV_taut).2.1 l m ⟨z, hzl, hzm⟩
    exact hl ⟨m, hm, huv⟩
  have hK_meet_m : ∀ m ∈ φF, (K_i ∩ closure (V m)).Nonempty := by
    intro m ⟨y, ⟨x, hx, hxy⟩, hyV⟩
    subst hxy
    exact ⟨F_G x, subset_closure ⟨x, hx, rfl⟩, subset_closure hyV⟩
  have hK_sub_union : K_i ⊆ ⋃ u ∈ φ, V u := by
    have h1 : F_G '' V i ⊆ ⋃ m ∈ φF, closure (V m) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨m, hmV⟩ := mem_iUnion.mp (hV_univ ▸ mem_univ (F_G x))
      exact mem_iUnion₂.mpr ⟨m, ⟨F_G x, ⟨x, hx, rfl⟩, hmV⟩, subset_closure hmV⟩
    have hclosed : IsClosed (⋃ m ∈ φF, closure (V m)) :=
      φF.toFinite.isClosed_biUnion fun _ _ ↦ isClosed_closure
    exact (closure_minimal h1 hclosed).trans (iUnion₂_subset hm_sub_union)
  have hK_disj : ∀ l ∉ φ, Disjoint K_i (closure (V l)) := by
    intro l hl
    have h1 : F_G '' V i ⊆ ⋃ m ∈ φF, closure (V m) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨m, hmV⟩ := mem_iUnion.mp (hV_univ ▸ mem_univ (F_G x))
      exact mem_iUnion₂.mpr ⟨m, ⟨F_G x, ⟨x, hx, rfl⟩, hmV⟩, subset_closure hmV⟩
    have hclosed : IsClosed (⋃ m ∈ φF, closure (V m)) :=
      φF.toFinite.isClosed_biUnion fun _ _ ↦ isClosed_closure
    exact disjoint_of_subset_left (closure_minimal h1 hclosed)
      (disjoint_iUnion₂_left.mpr fun m hm ↦ hm_disj m hm l hl)
  have hex_J : ∀ j : Fin k, ∃ J : Set G,
      (j ∈ φ → IsCompact J ∧ IsConnected J ∧ (J ∩ coverCore V j).Nonempty ∧
        (∃ m ∈ φF, (J ∩ closure (V m)).Nonempty) ∧
        J ⊆ (⋃ u ∈ φ, V u) ∧ ∀ l ∉ φ, Disjoint J (closure (V l))) := fun j ↦ by
    by_cases hj : j ∈ φ
    · by_cases hjF : j ∈ φF
      · refine ⟨closure (V j), fun _ ↦ ⟨isClosed_closure.isCompact, (hV_conn j).closure, ?_,
          ⟨j, hjF, ?_⟩, hm_sub_union j hjF, hm_disj j hjF⟩⟩
        · obtain ⟨p, hp⟩ := hV_core j
          exact ⟨p, subset_closure (coverCore_subset V j hp), hp⟩
        · obtain ⟨p, hp⟩ := (hV_conn j).nonempty
          exact ⟨p, subset_closure hp, subset_closure hp⟩
      · obtain ⟨m, hmF, hinter⟩ := id hj
        have hjm : j ≠ m := fun heq ↦ hjF (heq ▸ hmF)
        obtain ⟨p, hp_core, J, hJc, hJconn, hpJ, hJm, hJdisj⟩ := hV_bridge j m hjm hinter
        refine ⟨J, fun _ ↦ ⟨hJc, hJconn, ⟨p, hpJ, hp_core⟩,
          ⟨m, hmF, hJm.mono (inter_subset_inter_right J subset_closure)⟩, ?_, ?_⟩⟩
        · intro z hzJ
          obtain ⟨u, hzu⟩ := mem_iUnion.mp (hV_univ ▸ mem_univ z)
          have hnot_disj : ¬ Disjoint J (closure (V u)) :=
            not_disjoint_iff.mpr ⟨z, hzJ, subset_closure hzu⟩
          have hu_eq : u = j ∨ u = m := by
            by_contra hnot
            push Not at hnot
            exact hnot_disj (hJdisj u hnot.1 hnot.2)
          exact mem_iUnion₂.mpr ⟨u, hu_eq.elim (fun h ↦ h ▸ hj) (fun h ↦ h ▸ hφF_sub hmF), hzu⟩
        · intro l hl
          exact hJdisj l (fun h ↦ hl (h ▸ hj)) (fun h ↦ hl (h ▸ hφF_sub hmF))
    · exact ⟨∅, fun h ↦ absurd h hj⟩
  choose J hJ_spec using hex_J
  let O_i : Set G := (⋃ u ∈ φ, V u) \ ⋃ l ∉ φ, closure (V l)
  have hO_open : IsOpen O_i :=
    (isOpen_biUnion fun u _ ↦ hV_open u).sdiff
      ((toFinite {l : Fin k | l ∉ φ}).isClosed_biUnion fun _ _ ↦ isClosed_closure)
  let M₀ : Set G := K_i ∪ ⋃ m ∈ φF.toFinset, closure (V m)
  have hM₀_conn : IsConnected M₀ :=
    isConnected_union_biUnion hK_conn φF.toFinset (fun m ↦ closure (V m))
      (fun m _ ↦ (hV_conn m).closure)
      fun m hm ↦ hK_meet_m m (mem_toFinset.mp hm)
  let M_i : Set G := M₀ ∪ ⋃ j ∈ φ.toFinset, J j
  have hM_conn : IsConnected M_i := by
    refine isConnected_union_biUnion hM₀_conn φ.toFinset J
      (fun j hj ↦ (hJ_spec j (mem_toFinset.mp hj)).2.1) fun j hj ↦ ?_
    obtain ⟨m, hmF, z, hzJ, hzm⟩ := (hJ_spec j (mem_toFinset.mp hj)).2.2.2.1
    exact ⟨z, Or.inr (mem_iUnion₂.mpr ⟨m, mem_toFinset.mpr hmF, hzm⟩), hzJ⟩
  have hM_comp : IsCompact M_i :=
    (hK_comp.union (φF.toFinset.finite_toSet.isCompact_biUnion
      fun _ _ ↦ isClosed_closure.isCompact)).union
      (φ.toFinset.finite_toSet.isCompact_biUnion fun j hj ↦ (hJ_spec j (mem_toFinset.mp hj)).1)
  have hMO : M_i ⊆ O_i := by
    rintro z ((hzK | hzM) | hzJ)
    · exact ⟨hK_sub_union hzK, fun h ↦ by
        obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp h
        exact (hK_disj l hl).le_bot ⟨hzK, hzl⟩⟩
    · obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.mp hzM
      have hmF : m ∈ φF := mem_toFinset.mp hm
      exact ⟨hm_sub_union m hmF hzm, fun h ↦ by
        obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp h
        exact (hm_disj m hmF l hl).le_bot ⟨hzm, hzl⟩⟩
    · obtain ⟨j, hj, hzJj⟩ := mem_iUnion₂.mp hzJ
      have hjφ : j ∈ φ := mem_toFinset.mp hj
      have hs := (hJ_spec j hjφ).2.2.2.2
      exact ⟨hs.1 hzJj, fun h ↦ by
        obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp h
        exact (hs.2 l hl).le_bot ⟨hzJj, hzl⟩⟩
  obtain ⟨G_i, hG_open, hG_conn, hMG, hG_cl⟩ :=
    exists_open_connected_thickening M_i O_i hM_comp hM_conn hO_open hMO
  refine ⟨G_i, hG_open, hG_conn, ?_, ?_, ?_, ?_⟩
  · exact subset_closure.trans (subset_union_left.trans (subset_union_left.trans hMG))
  · exact subset_closure.trans (hG_cl.trans sdiff_subset)
  · intro l hl
    rw [disjoint_left]
    intro z hzG hzl
    exact (hG_cl hzG).2 (mem_iUnion₂.mpr ⟨l, hl, hzl⟩)
  · intro j hj
    obtain ⟨p, hpJ, hp_core⟩ := (hJ_spec j hj).2.2.1
    exact ⟨p, hMG (Or.inr (mem_iUnion₂.mpr ⟨j, mem_toFinset.mpr hj, hpJ⟩)), hp_core⟩

/-- Left endpoint of the `j`-th transition subinterval inside `[c, d]`. -/
noncomputable def subintervalU (c d : ℝ) (k : ℕ) (j : Fin k) : ℝ :=
  c + (2 * (j : ℝ) + 1) * ((d - c) / (2 * (k : ℝ) + 1))

/-- Right endpoint of the `j`-th transition subinterval inside `[c, d]`. -/
noncomputable def subintervalV (c d : ℝ) (k : ℕ) (j : Fin k) : ℝ :=
  c + (2 * (j : ℝ) + 2) * ((d - c) / (2 * (k : ℝ) + 1))

/-- Separator point `w_q` between consecutive transition subintervals in `[c, d]`. -/
noncomputable def subintervalW (c d : ℝ) (k : ℕ) (q : ℕ) : ℝ :=
  c + (2 * (q : ℝ) + 1 / 2) * ((d - c) / (2 * (k : ℝ) + 1))

/-- Ordering inequalities among `c''`, `c`, `subintervalW`, `subintervalU`, `subintervalV`, `d`,
and `d''`. -/
lemma subinterval_order {c'' c d d'' : ℝ} (hc : c'' < c) (hcd : c < d) (hd : d < d'')
    {k : ℕ} (j : Fin k) :
    c'' < subintervalW c d k 0 ∧
    subintervalW c d k 0 ≤ subintervalW c d k j.1 ∧
    subintervalW c d k j.1 < subintervalU c d k j ∧
    subintervalU c d k j < subintervalV c d k j ∧
    subintervalV c d k j < subintervalW c d k (j.1 + 1) ∧
    subintervalW c d k (j.1 + 1) ≤ subintervalW c d k k ∧
    subintervalW c d k k < d'' ∧
    c < subintervalU c d k j ∧
    subintervalV c d k j < d := by
  have hNk : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  let δ : ℝ := (d - c) / (2 * (k : ℝ) + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hcd) hNk
  have hkδ : (2 * (k : ℝ) + 1) * δ = d - c := by
    dsimp [δ]
    field_simp [hNk.ne']
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j.1
  have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
  have hj1_cast : ((j.1 + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [subintervalW, δ]; nlinarith
  · dsimp [subintervalW, δ]; nlinarith
  · dsimp [subintervalW, subintervalU, δ]; nlinarith
  · dsimp [subintervalU, subintervalV, δ]; nlinarith
  · dsimp [subintervalV, subintervalW, δ]; rw [hj1_cast]; nlinarith
  · dsimp [subintervalW, δ]; rw [hj1_cast]; nlinarith
  · dsimp [subintervalW, δ]; nlinarith
  · dsimp [subintervalU, δ]; nlinarith
  · dsimp [subintervalV, δ]; nlinarith

/-- Continuous path inside `G_set α.1` matching `p_left` below `c'' α`, `p_right` above `d'' α`,
and sweeping across the free arc `(j, α.1.succ)` on each subinterval `[u_j, v_j]` for
`j ∈ φ α.1`. -/
lemma exists_arc_path_for_index {G : Type*} [MetricSpace G]
    (hG : TopologicalSpace.IsTopologicalGraph G) {k : ℕ} (hk : 0 < k)
    (G_set : Fin k → Set G) (hG_open : ∀ i, IsOpen (G_set i))
    (hG_conn : ∀ i, IsConnected (G_set i)) (φ : Fin k → Set (Fin k))
    (γ_arc : Fin k × Fin (k + 1) → Ioo (0 : ℝ) 1 → G)
    (hγ_cont : ∀ α, Continuous (γ_arc α))
    (c'' c_ioo d_ioo d'' : Fin k × Fin (k + 1) → Ioo (0 : ℝ) 1)
    (h_ord : ∀ α, (c'' α : ℝ) < (c_ioo α : ℝ) ∧ (c_ioo α : ℝ) < (d_ioo α : ℝ) ∧
      (d_ioo α : ℝ) < (d'' α : ℝ))
    (h_succ_mem : ∀ (i j : Fin k), j ∈ φ i → ∀ t : Ioo (0 : ℝ) 1,
      t ∈ Icc (c'' (j, i.succ)) (d'' (j, i.succ)) → γ_arc (j, i.succ) t ∈ G_set i)
    (α : Fin k × Fin (k + 1)) (p_left p_right : G)
    (hp_left : p_left ∈ G_set α.1) (hp_right : p_right ∈ G_set α.1) :
    let c : ℝ := (c_ioo α : ℝ)
    let d : ℝ := (d_ioo α : ℝ)
    ∃ path : ℝ → G,
      Continuous path ∧
      (∀ t, path t ∈ G_set α.1) ∧
      (∀ t ≤ (c'' α : ℝ), path t = p_left) ∧
      (∀ t ≥ (d'' α : ℝ), path t = p_right) ∧
      (∀ (j : Fin k) (_hj : j ∈ φ α.1) (t : ℝ),
        t ∈ Icc (subintervalU c d k j) (subintervalV c d k j) →
        path t = γ_arc (j, α.1.succ) (affineToIoo (subintervalU c d k j)
          (subintervalV c d k j) (c'' (j, α.1.succ)) (d'' (j, α.1.succ))
          ((h_ord (j, α.1.succ)).1.trans ((h_ord (j, α.1.succ)).2.1.trans
            (h_ord (j, α.1.succ)).2.2)).le t)) := by
  classical
  intro c d
  let i : Fin k := α.1
  obtain ⟨p_hub, hp_hub⟩ := (hG_conn i).nonempty
  have hord_α := h_ord α
  have hcd : c < d := hord_α.2.1
  have hex_block : ∀ j : Fin k, ∃ block : ℝ → G,
      Continuous block ∧
      (∀ t, block t ∈ G_set i) ∧
      (∀ t ≤ subintervalW c d k j.1, block t = p_hub) ∧
      (∀ t ≥ subintervalW c d k (j.1 + 1), block t = p_hub) ∧
      (∀ (_hj : j ∈ φ i) (t : ℝ),
        t ∈ Icc (subintervalU c d k j) (subintervalV c d k j) →
        block t = γ_arc (j, i.succ) (affineToIoo (subintervalU c d k j)
          (subintervalV c d k j) (c'' (j, i.succ)) (d'' (j, i.succ))
          ((h_ord (j, i.succ)).1.trans ((h_ord (j, i.succ)).2.1.trans
            (h_ord (j, i.succ)).2.2)).le t)) := fun j ↦ by
    have hso := subinterval_order hord_α.1 hcd hord_α.2.2 j
    by_cases hj : j ∈ φ i
    · let β_arc : Fin k × Fin (k + 1) := (j, i.succ)
      have hord_β := h_ord β_arc
      have hc₂d₂ : (c'' β_arc : ℝ) ≤ (d'' β_arc : ℝ) :=
        (hord_β.1.trans (hord_β.2.1.trans hord_β.2.2)).le
      let u : ℝ := subintervalU c d k j
      let v : ℝ := subintervalV c d k j
      let aff : ℝ → Ioo (0 : ℝ) 1 := affineToIoo u v (c'' β_arc) (d'' β_arc) hc₂d₂
      let mid_fn : ℝ → G := fun t ↦ γ_arc β_arc (aff t)
      have hmid_cont : Continuous mid_fn :=
        (hγ_cont β_arc).comp (continuous_affineToIoo u v (c'' β_arc) (d'' β_arc) hc₂d₂)
      have hmid_mem : ∀ t, mid_fn t ∈ G_set i := fun t ↦
        h_succ_mem i j hj (aff t) (mem_Icc_affineToIoo u v (c'' β_arc) (d'' β_arc) hc₂d₂ t)
      have hmid_u : mid_fn u = γ_arc β_arc (c'' β_arc) := by
        dsimp [mid_fn, aff]
        rw [affineToIoo_of_le hso.2.2.2.1 (c'' β_arc) (d'' β_arc) hc₂d₂ le_rfl]
      have hmid_v : mid_fn v = γ_arc β_arc (d'' β_arc) := by
        dsimp [mid_fn, aff]
        rw [affineToIoo_of_ge hso.2.2.2.1 (c'' β_arc) (d'' β_arc) hc₂d₂ le_rfl]
      have hq₀ : γ_arc β_arc (c'' β_arc) ∈ G_set i :=
        h_succ_mem i j hj (c'' β_arc) (left_mem_Icc.mpr hc₂d₂)
      have hq₁ : γ_arc β_arc (d'' β_arc) ∈ G_set i :=
        h_succ_mem i j hj (d'' β_arc) (right_mem_Icc.mpr hc₂d₂)
      obtain ⟨bL, hbL_cont, hbL_mem, hbL_le, hbL_ge⟩ :=
        exists_continuous_bridge hG (hG_open i) (hG_conn i) hp_hub hq₀ hso.2.2.1
      obtain ⟨bR, hbR_cont, hbR_mem, hbR_le, hbR_ge⟩ :=
        exists_continuous_bridge hG (hG_open i) (hG_conn i) hq₁ hp_hub hso.2.2.2.2.1
      let blk : ℝ → G := glueThree u v bL mid_fn bR
      have h12 : bL u = mid_fn u := (hbL_ge u le_rfl).trans hmid_u.symm
      have h23 : mid_fn v = bR v := hmid_v.trans (hbR_le v le_rfl).symm
      refine ⟨blk, continuous_glueThree hso.2.2.2.1.le hbL_cont hmid_cont hbR_cont h12 h23,
        glueThree_mem u v bL mid_fn bR (G_set i) hbL_mem hmid_mem hbR_mem,
        fun t ht ↦ (glueThree_of_le u v bL mid_fn bR (ht.trans hso.2.2.1.le)).trans (hbL_le t ht),
        fun t ht ↦ (glueThree_of_ge hso.2.2.2.1 bL mid_fn bR h23
          (hso.2.2.2.2.1.le.trans ht)).trans (hbR_ge t ht),
        fun _ t ht ↦ glueThree_of_mem_Icc u v bL mid_fn bR h12 ht⟩
    · exact ⟨fun _ ↦ p_hub, continuous_const, fun _ ↦ hp_hub, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        fun h ↦ absurd h hj⟩
  choose block hblock_cont hblock_mem hblock_le hblock_ge hblock_mid using hex_block
  let a_w : Fin (k + 1) → ℝ := fun q ↦ subintervalW c d k q.1
  have ha_w_mono : StrictMono a_w := fun q₁ q₂ hq ↦ by
    have hNk : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hδ : 0 < (d - c) / (2 * (k : ℝ) + 1) := div_pos (sub_pos.mpr hcd) hNk
    have hq_r : (q₁.1 : ℝ) < (q₂.1 : ℝ) := Nat.cast_lt.mpr hq
    dsimp [a_w, subintervalW]
    nlinarith
  obtain ⟨mid_chain, hmc_cont, hmc_le, hmc_ge, hmc_seg, hmc_val⟩ :=
    exists_continuous_piecewise_chain a_w ha_w_mono block (fun _ ↦ p_hub)
      hblock_cont hblock_le hblock_ge
  have hmc_mem : ∀ t, mid_chain t ∈ G_set i := fun t ↦
    (hmc_val t).elim (fun h ↦ h ▸ hp_hub) fun ⟨j, s, hs⟩ ↦ hs ▸ hblock_mem j s
  let j₀ : Fin k := ⟨0, hk⟩
  have hso₀ := subinterval_order hord_α.1 hcd hord_α.2.2 j₀
  have hW0_lt_Wk : subintervalW c d k 0 < subintervalW c d k k :=
    ha_w_mono (show (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) < ⟨k, Nat.lt_succ_self k⟩ from
      Fin.mk_lt_mk.mpr hk)
  obtain ⟨b_start, hbs_cont, hbs_mem, hbs_le, hbs_ge⟩ :=
    exists_continuous_bridge hG (hG_open i) (hG_conn i) hp_left hp_hub hso₀.1
  obtain ⟨b_end, hbe_cont, hbe_mem, hbe_le, hbe_ge⟩ :=
    exists_continuous_bridge hG (hG_open i) (hG_conn i) hp_hub hp_right hso₀.2.2.2.2.2.2.1
  let path : ℝ → G := glueThree (subintervalW c d k 0) (subintervalW c d k k)
    b_start mid_chain b_end
  have h12 : b_start (subintervalW c d k 0) = mid_chain (subintervalW c d k 0) :=
    (hbs_ge _ le_rfl).trans (hmc_le _ le_rfl).symm
  have h23 : mid_chain (subintervalW c d k k) = b_end (subintervalW c d k k) :=
    (hmc_ge _ le_rfl).trans (hbe_le _ le_rfl).symm
  refine ⟨path, continuous_glueThree hW0_lt_Wk.le hbs_cont hmc_cont hbe_cont h12 h23,
    glueThree_mem _ _ b_start mid_chain b_end (G_set i) hbs_mem hmc_mem hbe_mem,
    fun t ht ↦ (glueThree_of_le _ _ b_start mid_chain b_end (ht.trans hso₀.1.le)).trans
      (hbs_le t ht),
    fun t ht ↦ (glueThree_of_ge hW0_lt_Wk b_start mid_chain b_end h23
      (hso₀.2.2.2.2.2.2.1.le.trans ht)).trans (hbe_ge t ht),
    fun j hj t ht ↦ ?_⟩
  have hso := subinterval_order hord_α.1 hcd hord_α.2.2 j
  have ht_chain : t ∈ Icc (subintervalW c d k 0) (subintervalW c d k k) :=
    ⟨hso.2.1.trans (hso.2.2.1.le.trans ht.1),
      (ht.2.trans hso.2.2.2.2.1.le).trans hso.2.2.2.2.2.1⟩
  have ht_blk : t ∈ Icc (a_w j.castSucc) (a_w j.succ) :=
    ⟨hso.2.2.1.le.trans ht.1, ht.2.trans hso.2.2.2.2.1.le⟩
  dsimp [path]
  rw [glueThree_of_mem_Icc _ _ b_start mid_chain b_end h12 ht_chain, hmc_seg j t ht_blk,
    hblock_mid j hj t ht]

end GraphPiecesAndPaths

end Papers.arxiv_2608_28845

end
