module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei-Huang Chang, Ma-Lian Chia, David Kuo,
   Guan-Ting Lai, "List-distance consistent vertices in trees are confined to a path",
   arXiv:2609.03803, https://arxiv.org/abs/2609.03803. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03803.Defs
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Find

/-!
# The Path Structure Theorem for List-Distance Consistent Vertices in Trees

Formalization of Section 3 of Chang–Chia–Kuo–Lai (`arXiv:2609.03803`): monotonicity of labels
along shortest paths between consistent vertices, the three-branch obstruction, the path
structure theorem for trees, and its ball-growth and branch-location corollaries.

## Main declarations

* `Papers.arxiv_2609_03803.lemma_monotone`: strict monotonicity of `oneBasedLabel c` along a
  shortest path between consistent vertices `u, v` with `c(u) < c(v)`.
* `Papers.arxiv_2609_03803.lemma_threebranch`: three vertices lying in distinct connected
  components of `G - w` cannot all be consistent.
* `Papers.arxiv_2609_03803.treeMedian`: the unique median vertex of three vertices in a tree.
* `Papers.arxiv_2609_03803.theorem_path`: confinement of `S_c(T)` to `P_{ab}`, consecutive
  increasing labels along `P_{ab}`, and exterior label separation.
* `Papers.arxiv_2609_03803.corollary_ballgrowth`: ball-growth inclusion and `|N^t[a]|, |N^t[b]|
  ≤ 2t + 2` bounds for `1 ≤ t ≤ m - 2`.
* `Papers.arxiv_2609_03803.corollary_branch`: exterior neighbors of interior path vertices lie
  in `L` near `a`, in `H` near `b`, and have degree `2` in the middle `3 ≤ i ≤ m - 2`.

## Source correspondence

* `lem:monotone` (`path-structure.tex:7-15`)
* `lem:threebranch` (`path-structure.tex:46-51`)
* `thm:path` (`path-structure.tex:68-83`), `eq:increase` (`path-structure.tex:109-112`)
* `cor:ballgrowth` (`path-structure.tex:190-199`)
* `cor:branch` (`path-structure.tex:222-231`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03803

open SimpleGraph

section WalkSupportLemmas

variable {V : Type*}

/-- Along a shortest walk `p : G.Walk u v`, the `r`-th vertex (`r ≤ p.length`) lies at distance `r`
from `u` and `p.length - r` from `v`. -/
theorem dist_getVert_of_length_eq_dist {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) {r : ℕ} (hr : r ≤ p.length) :
    G.dist u (p.getVert r) = r ∧ G.dist v (p.getVert r) = p.length - r := by
  have htake : (p.take r).length = r := (p.take_length r).trans (Nat.min_eq_left hr)
  have hdrop : (p.drop r).length = p.length - r := p.drop_length r
  have h1 : G.dist u (p.getVert r) ≤ r := by simpa [htake] using G.dist_le (p.take r)
  have h2 : G.dist (p.getVert r) v ≤ p.length - r := by simpa [hdrop] using G.dist_le (p.drop r)
  have htri : p.length ≤ G.dist u (p.getVert r) + G.dist (p.getVert r) v := by
    rw [hp]
    exact (Walk.reachable (p.take r)).dist_triangle_left v
  have hce : G.dist u (p.getVert r) = G.dist (p.getVert r) u := SimpleGraph.dist_comm
  have hdf : G.dist (p.getVert r) v = G.dist v (p.getVert r) := SimpleGraph.dist_comm
  refine ⟨?_, ?_⟩ <;> omega

/-- If two vertices `x, y ≠ w` are not reachable in `G - w`, every `G`-walk between them passes
through `w`. -/
theorem mem_support_of_not_reachable_induce_compl {G : SimpleGraph V} {w x y : V}
    (hx : x ≠ w) (hy : y ≠ w)
    (hnr : ¬ (G.induce ({w}ᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩) (p : G.Walk x y) :
    w ∈ p.support := by
  have hlift : ∀ {a b : V} (ha : a ≠ w) (hb : b ≠ w) (q : G.Walk a b),
      (∀ z ∈ q.support, z ≠ w) →
      (G.induce ({w}ᶜ : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb q
    induction q with
    | nil => intro _; exact Reachable.refl _
    | @cons u m d hum r ihr =>
      intro hall
      have hm : m ≠ w := hall m (List.mem_cons_of_mem _ r.start_mem_support)
      have hr : ∀ z ∈ r.support, z ≠ w :=
        fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)
      exact (Adj.reachable (show (G.induce ({w}ᶜ : Set V)).Adj ⟨u, ha⟩ ⟨m, hm⟩ from hum)).trans
        (ihr hm hb hr)
  by_contra hw
  exact hnr (hlift hx hy p fun z hz heq ↦ hw (heq ▸ hz))

/-- The unique **median** vertex `med(x, y, z)` of three vertices in a tree `T`: the unique vertex
common to the paths `P_{xy}`, `P_{yz}`, and `P_{xz}` (`Buneman 1974`). -/
noncomputable def treeMedian {T : SimpleGraph V} (hT : T.IsTree) (x y z : V) : V := by
  classical
  exact ((hT.uniquePath x y).support.filter (· ∈ (hT.uniquePath x z).support)).getLast
    (List.ne_nil_of_mem (List.mem_filter.mpr
      ⟨(hT.uniquePath x y).start_mem_support,
        decide_eq_true (hT.uniquePath x z).start_mem_support⟩))

/-- `treeMedian hT x y z` belongs to `P_{xy}`. -/
theorem treeMedian_mem_left {T : SimpleGraph V} (hT : T.IsTree) (x y z : V) :
    treeMedian hT x y z ∈ (hT.uniquePath x y).support := by
  classical
  unfold treeMedian
  exact (List.mem_filter.mp (List.getLast_mem _)).1

/-- `treeMedian hT x y z` belongs to `P_{xz}`. -/
theorem treeMedian_mem_right {T : SimpleGraph V} (hT : T.IsTree) (x y z : V) :
    treeMedian hT x y z ∈ (hT.uniquePath x z).support := by
  classical
  unfold treeMedian
  have h := (List.mem_filter.mp (List.getLast_mem
    (l := (hT.uniquePath x y).support.filter (· ∈ (hT.uniquePath x z).support))
    (List.ne_nil_of_mem (List.mem_filter.mpr
      ⟨(hT.uniquePath x y).start_mem_support,
        decide_eq_true (hT.uniquePath x z).start_mem_support⟩)))).2
  exact of_decide_eq_true h

/-- `treeMedian hT x y z` also belongs to `P_{yz}`. -/
theorem treeMedian_mem_bottom {T : SimpleGraph V} (hT : T.IsTree) (x y z : V) :
    treeMedian hT x y z ∈ (hT.uniquePath y z).support := by
  classical
  set w := treeMedian hT x y z
  have hw_xy : w ∈ (hT.uniquePath x y).support := treeMedian_mem_left hT x y z
  have hw_xz : w ∈ (hT.uniquePath x z).support := treeMedian_mem_right hT x y z
  have hdisj_tail :
      List.Disjoint (hT.uniquePath w y).support.tail (hT.uniquePath w z).support.tail := by
    intro u hu_wy_tail hu_wz_tail
    have hu_wy : u ∈ (hT.uniquePath w y).support := List.mem_of_mem_tail hu_wy_tail
    have hu_wz : u ∈ (hT.uniquePath w z).support := List.mem_of_mem_tail hu_wz_tail
    have hu_ne_w : u ≠ w := by
      intro heq
      rw [heq] at hu_wz_tail
      have hnd : (hT.uniquePath w z).support.Nodup := (hT.uniquePath_isPath w z).support_nodup
      have hcons : (hT.uniquePath w z).support = w :: (hT.uniquePath w z).support.tail := by
        have h1 := (List.cons_head_tail (hT.uniquePath w z).support_ne_nil).symm
        rwa [Walk.head_support] at h1
      rw [hcons, List.nodup_cons] at hnd
      exact hnd.1 hu_wz_tail
    have hxy_app : (hT.uniquePath x w).append (hT.uniquePath w y) = hT.uniquePath x y :=
      hT.uniquePath_append_of_mem_support hw_xy
    have hxz_app : (hT.uniquePath x w).append (hT.uniquePath w z) = hT.uniquePath x z :=
      hT.uniquePath_append_of_mem_support hw_xz
    have hu_xy : u ∈ (hT.uniquePath x y).support := by
      rw [← hxy_app, Walk.support_append]
      exact List.mem_append.mpr (Or.inr hu_wy_tail)
    have hu_xz : u ∈ (hT.uniquePath x z).support := by
      rw [← hxz_app, Walk.support_append]
      exact List.mem_append.mpr (Or.inr hu_wz_tail)
    have hu_filt : u ∈ (hT.uniquePath x y).support.filter (· ∈ (hT.uniquePath x z).support) :=
      List.mem_filter.mpr ⟨hu_xy, decide_eq_true hu_xz⟩
    have hsplit : ∃ l₁ l₂ : List V,
        ((hT.uniquePath x y).support.filter (· ∈ (hT.uniquePath x z).support)) =
          l₁ ++ u :: l₂ ∧ w ∈ l₁ := by
      have hsup_eq : (hT.uniquePath x y).support =
          (hT.uniquePath x w).support ++ (hT.uniquePath w y).support.tail := by
        rw [← hxy_app, Walk.support_append]
      obtain ⟨a₁, a₂, ha_eq⟩ := List.append_of_mem (hT.uniquePath x w).end_mem_support
      obtain ⟨b₁, b₂, hb_eq⟩ := List.append_of_mem hu_wy_tail
      have hxy_decomp : (hT.uniquePath x y).support = (a₁ ++ w :: (a₂ ++ b₁)) ++ u :: b₂ := by
        rw [hsup_eq, ha_eq, hb_eq]
        simp [List.append_assoc]
      refine ⟨(a₁ ++ w :: (a₂ ++ b₁)).filter (· ∈ (hT.uniquePath x z).support),
        b₂.filter (· ∈ (hT.uniquePath x z).support), ?_, ?_⟩
      · simp only [hxy_decomp, List.filter_append, List.filter_cons, decide_eq_true hu_xz,
          ↓reduceIte]
      · exact List.mem_filter.mpr ⟨by simp, decide_eq_true hw_xz⟩
    obtain ⟨l₁, l₂, hdecomp, hw_l₁⟩ := hsplit
    have hlast : (l₁ ++ u :: l₂).getLast (by simp) = w := by
      have h0 : ((hT.uniquePath x y).support.filter (· ∈ (hT.uniquePath x z).support)).getLast
          (List.ne_nil_of_mem hu_filt) = w := rfl
      simpa [hdecomp] using h0
    have hxy_nd : (hT.uniquePath x y).support.Nodup := (hT.uniquePath_isPath x y).support_nodup
    have hfilt_nd : (l₁ ++ u :: l₂).Nodup := by
      rw [← hdecomp]
      exact hxy_nd.filter _
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
    have hw_not_tail : w ∉ u :: l₂ := by
      rw [List.nodup_append] at hfilt_nd
      exact fun hw_mem ↦ hfilt_nd.2.2 w hw_l₁ w hw_mem rfl
    exact hw_not_tail (hlast ▸ List.getLast_mem (List.cons_ne_nil u l₂))
  have hp_yz : ((hT.uniquePath w y).reverse.append (hT.uniquePath w z)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath w y).reverse.support_nodup,
      (hT.uniquePath_isPath w z).support_nodup.tail, fun u hu1 v hv2 ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hu1
    have hcons : (hT.uniquePath w y).support = w :: (hT.uniquePath w y).support.tail := by
      have h1 := (List.cons_head_tail (hT.uniquePath w y).support_ne_nil).symm
      rwa [Walk.head_support] at h1
    rw [hcons] at hu1
    rcases List.mem_cons.mp hu1 with hu1_eq | hu1_tail
    · rintro rfl
      rw [hu1_eq] at hv2
      have hnd_z : (hT.uniquePath w z).support.Nodup := (hT.uniquePath_isPath w z).support_nodup
      have hcons_z : (hT.uniquePath w z).support = w :: (hT.uniquePath w z).support.tail := by
        have h1 := (List.cons_head_tail (hT.uniquePath w z).support_ne_nil).symm
        rwa [Walk.head_support] at h1
      rw [hcons_z, List.nodup_cons] at hnd_z
      exact hnd_z.1 hv2
    · rintro rfl
      exact hdisj_tail hu1_tail hv2
  rw [← hT.uniquePath_eq_of_isPath hp_yz, Walk.support_append]
  exact List.mem_append.mpr (Or.inl
    (by rw [Walk.support_reverse, List.mem_reverse]; exact (hT.uniquePath w y).start_mem_support))

/-- If `w = treeMedian hT x y z` is distinct from `x, y, z`, then `x, y, z` lie in three
distinct connected components of `T - w`. -/
theorem treeMedian_three_branches {T : SimpleGraph V} (hT : T.IsTree) {x y z : V}
    (hx : x ≠ treeMedian hT x y z) (hy : y ≠ treeMedian hT x y z) (hz : z ≠ treeMedian hT x y z) :
    ¬ (T.induce ({treeMedian hT x y z}ᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ∧
      ¬ (T.induce ({treeMedian hT x y z}ᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨z, hz⟩ ∧
      ¬ (T.induce ({treeMedian hT x y z}ᶜ : Set V)).Reachable ⟨y, hy⟩ ⟨z, hz⟩ := by
  set w := treeMedian hT x y z
  have hnot_reach : ∀ {a b : V} (ha : a ≠ w) (hb : b ≠ w),
      w ∈ (hT.uniquePath a b).support →
      ¬ (T.induce ({w}ᶜ : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb hw_mem hreach
    obtain ⟨q, hq_path⟩ := hreach.exists_isPath
    have hqG_path : (q.map (Embedding.induce (G := T) ({w}ᶜ : Set V)).toHom).IsPath :=
      hq_path.map (Embedding.induce (G := T) ({w}ᶜ : Set V)).injective
    have hw_not_qG : w ∉ (q.map (Embedding.induce (G := T) ({w}ᶜ : Set V)).toHom).support := by
      rw [Walk.support_map, List.mem_map]
      rintro ⟨⟨u, hu⟩, _, rfl⟩
      exact hu rfl
    have hq_eq : q.map (Embedding.induce (G := T) ({w}ᶜ : Set V)).toHom = hT.uniquePath a b :=
      hT.uniquePath_eq_of_isPath hqG_path
    rw [← hq_eq] at hw_mem
    exact hw_not_qG hw_mem
  exact ⟨hnot_reach hx hy (treeMedian_mem_left hT x y z),
    hnot_reach hx hz (treeMedian_mem_right hT x y z),
    hnot_reach hy hz (treeMedian_mem_bottom hT x y z)⟩

end WalkSupportLemmas

section ShortestPathsAndBranches

variable {V : Type*} [Fintype V]

/-- **Lemma 3.1 (`lem:monotone`)**: Let `c` be a labeling of a graph `G` and let `u, v ∈ S_c(G)`
with `c(u) < c(v)`. If `p : G.Walk u v` is a shortest `u`--`v` walk, then `c` is strictly
increasing along `p`: for `i < j ≤ p.length`, `c(p.getVert i) < c(p.getVert j)`. -/
theorem lemma_monotone {G : SimpleGraph V} (c : VertexLabeling V) {u v : V}
    (hu : u ∈ consistentSet G c) (hv : v ∈ consistentSet G c)
    (huv : oneBasedLabel c u < oneBasedLabel c v) {p : G.Walk u v}
    (hp : p.length = G.dist u v) {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
    oneBasedLabel c (p.getVert i) < oneBasedLabel c (p.getVert j) := by
  classical
  rw [mem_consistentSet] at hu hv
  have hadj_step : ∀ l : ℕ, 1 ≤ l → l ≤ p.length →
      oneBasedLabel c (p.getVert (l - 1)) < oneBasedLabel c (p.getVert l) := by
    by_contra hnot
    push Not at hnot
    have hex : ∃ l : ℕ, 1 ≤ l ∧ l ≤ p.length ∧
        oneBasedLabel c (p.getVert l) ≤ oneBasedLabel c (p.getVert (l - 1)) := by
      obtain ⟨l, hl1, hl2, hle⟩ := hnot
      exact ⟨l, hl1, hl2, hle⟩
    let m₀ := Nat.find hex
    obtain ⟨hm1, hm2, hmle⟩ := Nat.find_spec hex
    have hm1' : 1 ≤ m₀ := hm1
    have hm2' : m₀ ≤ p.length := hm2
    have hmle' : oneBasedLabel c (p.getVert m₀) ≤ oneBasedLabel c (p.getVert (m₀ - 1)) := hmle
    have hmin : ∀ r : ℕ, 1 ≤ r → r < m₀ →
        oneBasedLabel c (p.getVert (r - 1)) < oneBasedLabel c (p.getVert r) := by
      intro r hr1 hrm
      by_contra hbad
      push Not at hbad
      exact Nat.find_min hex hrm ⟨hr1, by omega, hbad⟩
    have hne_step : p.getVert (m₀ - 1) ≠ p.getVert m₀ := by
      have hadj := p.adj_getVert_succ (by omega : m₀ - 1 < p.length)
      have hsub : m₀ - 1 + 1 = m₀ := by omega
      rw [hsub] at hadj
      exact G.ne_of_adj hadj
    have hlt_step : oneBasedLabel c (p.getVert m₀) < oneBasedLabel c (p.getVert (m₀ - 1)) :=
      lt_of_le_of_ne hmle' ((oneBasedLabel_injective c).ne hne_step.symm)
    have hu_le_prev : oneBasedLabel c u ≤ oneBasedLabel c (p.getVert (m₀ - 1)) := by
      have hmono_r : ∀ r : ℕ, r ≤ m₀ - 1 →
          oneBasedLabel c (p.getVert 0) ≤ oneBasedLabel c (p.getVert r) := by
        intro r
        induction r with
        | zero => intro _; exact le_rfl
        | succ r ihr =>
          intro hr
          have h1 := ihr (by omega)
          have h2 := hmin (r + 1) (by omega) (by omega)
          simpa using le_trans h1 (le_of_lt h2)
      simpa using hmono_r (m₀ - 1) le_rfl
    have hdu := dist_getVert_of_length_eq_dist hp (by omega : m₀ - 1 ≤ p.length)
    have hdu' := dist_getVert_of_length_eq_dist hp hm2'
    have hcons_u := hu (p.getVert (m₀ - 1)) (p.getVert m₀) (by omega)
    rw [labelDist_of_le c hu_le_prev] at hcons_u
    have hm₀_lt_u : oneBasedLabel c (p.getVert m₀) < oneBasedLabel c u := by
      by_contra hge
      push Not at hge
      rw [labelDist_of_le c hge] at hcons_u
      omega
    have hm₀_ne_v : p.getVert m₀ ≠ v := by
      intro heq
      rw [heq] at hm₀_lt_u
      omega
    have hm₀_lt_len : m₀ < p.length := by
      by_contra hge
      have heq_len : m₀ = p.length := by omega
      rw [heq_len, Walk.getVert_length] at hm₀_ne_v
      exact hm₀_ne_v rfl
    have hdv_u : G.dist v u = p.length := by rw [SimpleGraph.dist_comm, hp]
    have hcons_v := hv (p.getVert m₀) u (by omega)
    rw [labelDist_of_ge c (by omega : oneBasedLabel c (p.getVert m₀) ≤ oneBasedLabel c v),
      labelDist_of_ge c (le_of_lt huv)] at hcons_v
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hstep : ∀ d : ℕ, i + 1 + d ≤ p.length →
      oneBasedLabel c (p.getVert i) < oneBasedLabel c (p.getVert (i + 1 + d)) := by
    intro d
    induction d with
    | zero =>
      intro hd
      simpa using hadj_step (i + 1) (by omega) hd
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hadj_step (i + 1 + d + 1) (by omega) hd
      have hsub : i + 1 + d + 1 - 1 = i + 1 + d := by omega
      rw [hsub] at h2
      exact h1.trans h2
  exact hstep d hj

/-- **Lemma 3.2 (`lem:threebranch`)**: Let `G` be a connected graph and let `u₁, u₂, u₃` lie in
three distinct connected components of `G - w` for some vertex `w`. Then for every labeling `c` of
`G`, at least one of `u₁, u₂, u₃` fails to be list-distance consistent under `c`. -/
theorem lemma_threebranch {G : SimpleGraph V} (hG : G.Connected) (c : VertexLabeling V) {w : V}
    {u₁ u₂ u₃ : V} (hu₁ : u₁ ≠ w) (hu₂ : u₂ ≠ w) (hu₃ : u₃ ≠ w)
    (h12 : ¬ (G.induce ({w}ᶜ : Set V)).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩)
    (h13 : ¬ (G.induce ({w}ᶜ : Set V)).Reachable ⟨u₁, hu₁⟩ ⟨u₃, hu₃⟩)
    (h23 : ¬ (G.induce ({w}ᶜ : Set V)).Reachable ⟨u₂, hu₂⟩ ⟨u₃, hu₃⟩) :
    ¬ (u₁ ∈ consistentSet G c ∧ u₂ ∈ consistentSet G c ∧ u₃ ∈ consistentSet G c) := by
  have hbetween : ∀ {x y : V} (hx : x ≠ w) (hy : y ≠ w),
      ¬ (G.induce ({w}ᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ →
      x ∈ consistentSet G c → y ∈ consistentSet G c →
      oneBasedLabel c x < oneBasedLabel c y →
      oneBasedLabel c x < oneBasedLabel c w ∧ oneBasedLabel c w < oneBasedLabel c y := by
    intro x y hx hy hnr hcx hcy hlt
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
    have hw_mem : w ∈ p.support := mem_support_of_not_reachable_induce_compl hx hy hnr p
    obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw_mem
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, Walk.getVert_zero] at hr_eq
      exact hx hr_eq
    have hr_lt : r < p.length := by
      by_contra hge
      have hreq : r = p.length := by omega
      rw [hreq, Walk.getVert_length] at hr_eq
      exact hy hr_eq
    have h1 := lemma_monotone c hcx hcy hlt hp hr_pos hr_le
    have h2 := lemma_monotone c hcx hcy hlt hp hr_lt le_rfl
    rw [Walk.getVert_zero] at h1
    rw [Walk.getVert_length] at h2
    rw [hr_eq] at h1 h2
    exact ⟨h1, h2⟩
  rintro ⟨hc₁, hc₂, hc₃⟩
  have hne12 : u₁ ≠ u₂ := fun h ↦ h12 (by subst h; exact Reachable.refl _)
  have hne13 : u₁ ≠ u₃ := fun h ↦ h13 (by subst h; exact Reachable.refl _)
  have hne23 : u₂ ≠ u₃ := fun h ↦ h23 (by subst h; exact Reachable.refl _)
  have hl12 : oneBasedLabel c u₁ ≠ oneBasedLabel c u₂ := (oneBasedLabel_injective c).ne hne12
  have hl13 : oneBasedLabel c u₁ ≠ oneBasedLabel c u₃ := (oneBasedLabel_injective c).ne hne13
  have hl23 : oneBasedLabel c u₂ ≠ oneBasedLabel c u₃ := (oneBasedLabel_injective c).ne hne23
  rcases Nat.lt_or_gt_of_ne hl12 with h_12 | h_21
  · rcases Nat.lt_or_gt_of_ne hl23 with h_23 | h_32
    · have := (hbetween hu₁ hu₂ h12 hc₁ hc₂ h_12).2
      have := (hbetween hu₂ hu₃ h23 hc₂ hc₃ h_23).1
      omega
    · rcases Nat.lt_or_gt_of_ne hl13 with h_13 | h_31
      · have := (hbetween hu₁ hu₃ h13 hc₁ hc₃ h_13).2
        have := (hbetween hu₃ hu₂ (fun h ↦ h23 h.symm) hc₃ hc₂ h_32).1
        omega
      · have := (hbetween hu₃ hu₁ (fun h ↦ h13 h.symm) hc₃ hc₁ h_31).2
        have := (hbetween hu₁ hu₂ h12 hc₁ hc₂ h_12).1
        omega
  · rcases Nat.lt_or_gt_of_ne hl13 with h_13 | h_31
    · have := (hbetween hu₂ hu₁ (fun h ↦ h12 h.symm) hc₂ hc₁ h_21).2
      have := (hbetween hu₁ hu₃ h13 hc₁ hc₃ h_13).1
      omega
    · rcases Nat.lt_or_gt_of_ne hl23 with h_23 | h_32
      · have := (hbetween hu₂ hu₃ h23 hc₂ hc₃ h_23).2
        have := (hbetween hu₃ hu₁ (fun h ↦ h13 h.symm) hc₃ hc₁ h_31).1
        omega
      · have := (hbetween hu₃ hu₂ (fun h ↦ h23 h.symm) hc₃ hc₂ h_32).2
        have := (hbetween hu₂ hu₁ (fun h ↦ h12 h.symm) hc₂ hc₁ h_21).1
        omega

end ShortestPathsAndBranches

section TreePathStructure

variable {V : Type*} [Fintype V]

/-- **Theorem 3.3 (`thm:path`)**: Let `T` be a tree, `c` a labeling of `T`, and `S = S_c(T)` with
`|S| ≥ 2`. Let `a, b ∈ S` be the vertices minimizing and maximizing `c` on `S`, and write
`P_{ab} = p_0 p_1 ... p_{m-1}` (`p = hT.uniquePath a b`, `m = p.length + 1 ≥ 2`). Then:
1. `S ⊆ V(P_{ab})`;
2. `c(p_i) = c(a) + i` for `0 ≤ i < m`, `c(b) = c(a) + m - 1`, and `c(V(P_{ab})) = [c(a), c(b)]`;
3. every `z ∉ V(P_{ab})` satisfies `c(z) < c(a)` or `c(b) < c(z)`. -/
theorem theorem_path [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (c : VertexLabeling V)
    (hS : 2 ≤ (consistentSet T c).card) {a b : V}
    (ha_mem : a ∈ consistentSet T c) (hb_mem : b ∈ consistentSet T c)
    (ha_min : ∀ x ∈ consistentSet T c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet T c, oneBasedLabel c x ≤ oneBasedLabel c b) :
    let p := hT.uniquePath a b
    let m := p.length + 1
    (∀ x ∈ consistentSet T c, x ∈ p.support) ∧
    ((∀ i : ℕ, i < m → oneBasedLabel c (p.getVert i) = oneBasedLabel c a + i) ∧
      oneBasedLabel c b = oneBasedLabel c a + m - 1 ∧
      p.support.toFinset.image (oneBasedLabel c) =
        Finset.Icc (oneBasedLabel c a) (oneBasedLabel c b)) ∧
    (∀ z : V, z ∉ p.support →
      oneBasedLabel c z < oneBasedLabel c a ∨ oneBasedLabel c b < oneBasedLabel c z) := by
  dsimp only
  set p := hT.uniquePath a b
  set m := p.length + 1
  have hab_ne : a ≠ b := by
    intro heq
    subst heq
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hS
    have h1 := ha_min x hx
    have h2 := hb_max x hx
    have h3 := ha_min y hy
    have h4 := hb_max y hy
    exact hxy (oneBasedLabel_injective c (by omega))
  have hab_lt : oneBasedLabel c a < oneBasedLabel c b :=
    lt_of_le_of_ne (ha_min b hb_mem) ((oneBasedLabel_injective c).ne hab_ne)
  have hp_len : p.length = T.dist a b := hT.uniquePath_length_eq_dist a b
  have hm_ge2 : 2 ≤ m := by
    have := hT.connected.pos_dist_of_ne hab_ne
    omega
  -- Part (i): `S ⊆ V(P_{ab})`
  have hpart1 : ∀ x ∈ consistentSet T c, x ∈ p.support := by
    intro x hx
    by_contra hx_not_p
    set w := treeMedian hT a b x
    have hw_ab : w ∈ p.support := treeMedian_mem_left hT a b x
    have hw_ax : w ∈ (hT.uniquePath a x).support := treeMedian_mem_right hT a b x
    have hw_bx : w ∈ (hT.uniquePath b x).support := treeMedian_mem_bottom hT a b x
    have hwx_ne : w ≠ x := fun h ↦ hx_not_p (h ▸ hw_ab)
    by_cases hwa : w = a
    · have hxa_ne : x ≠ a := fun h ↦ hwx_ne (hwa.trans h.symm)
      have hax_lt : oneBasedLabel c a < oneBasedLabel c x :=
        lt_of_le_of_ne (ha_min x hx) ((oneBasedLabel_injective c).ne hxa_ne.symm)
      have hxb_lt : oneBasedLabel c x < oneBasedLabel c b :=
        lt_of_le_of_ne (hb_max x hx) ((oneBasedLabel_injective c).ne
          (fun h ↦ hx_not_p (h ▸ p.end_mem_support)))
      have ha_bx : a ∈ (hT.uniquePath x b).support := by
        rw [← hT.uniquePath_reverse, Walk.support_reverse, List.mem_reverse, ← hwa]
        exact hw_bx
      obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha_bx
      have hr_pos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, Walk.getVert_zero] at hr_eq
        exact hxa_ne hr_eq
      have hmono := lemma_monotone c hx hb_mem hxb_lt
        (hT.uniquePath_length_eq_dist x b) hr_pos hr_le
      rw [Walk.getVert_zero, hr_eq] at hmono
      omega
    · by_cases hwb : w = b
      · have hxb_ne : x ≠ b := fun h ↦ hx_not_p (h ▸ p.end_mem_support)
        have hxb_lt : oneBasedLabel c x < oneBasedLabel c b :=
          lt_of_le_of_ne (hb_max x hx) ((oneBasedLabel_injective c).ne hxb_ne)
        have hb_ax : b ∈ (hT.uniquePath a x).support := hwb ▸ hw_ax
        obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb_ax
        have hr_lt : r < (hT.uniquePath a x).length := by
          by_contra hge
          have hreq : r = (hT.uniquePath a x).length := by omega
          rw [hreq, Walk.getVert_length] at hr_eq
          exact hxb_ne hr_eq
        have hax_lt : oneBasedLabel c a < oneBasedLabel c x :=
          lt_of_le_of_ne (ha_min x hx) ((oneBasedLabel_injective c).ne
            (fun h ↦ hx_not_p (h ▸ p.start_mem_support)))
        have hmono := lemma_monotone c ha_mem hx hax_lt
          (hT.uniquePath_length_eq_dist a x) hr_lt le_rfl
        rw [Walk.getVert_length, hr_eq] at hmono
        omega
      · obtain ⟨h12, h13, h23⟩ :=
          treeMedian_three_branches hT (Ne.symm hwa) (Ne.symm hwb) hwx_ne.symm
        exact lemma_threebranch hT.connected c (Ne.symm hwa) (Ne.symm hwb) hwx_ne.symm
          h12 h13 h23 ⟨ha_mem, hb_mem, hx⟩
  -- Step 2: strict monotonicity along `p`
  have hmono_p : ∀ {i j : ℕ}, i < j → j < m →
      oneBasedLabel c (p.getVert i) < oneBasedLabel c (p.getVert j) := by
    intro i j hij hj
    exact lemma_monotone c ha_mem hb_mem hab_lt hp_len hij (by omega)
  have hle_p : ∀ {i : ℕ}, i < m →
      oneBasedLabel c a ≤ oneBasedLabel c (p.getVert i) ∧
      oneBasedLabel c (p.getVert i) ≤ oneBasedLabel c b := by
    intro i hi
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp
      · exact le_of_lt (by simpa using hmono_p hpos hi)
    · by_cases him : i = p.length
      · subst him; simp
      · exact le_of_lt (by simpa using hmono_p (by omega : i < p.length) (by omega))
  -- Part (iii): exterior vertices have labels `< c(a)` or `> c(b)`
  have hpart3 : ∀ z : V, z ∉ p.support →
      oneBasedLabel c z < oneBasedLabel c a ∨ oneBasedLabel c b < oneBasedLabel c z := by
    intro z hz
    by_contra hnot
    push Not at hnot
    have hza_ne : z ≠ a := fun h ↦ hz (h ▸ p.start_mem_support)
    have hzb_ne : z ≠ b := fun h ↦ hz (h ▸ p.end_mem_support)
    have hza_lt : oneBasedLabel c a < oneBasedLabel c z :=
      lt_of_le_of_ne hnot.1 ((oneBasedLabel_injective c).ne hza_ne.symm)
    have hzb_lt : oneBasedLabel c z < oneBasedLabel c b :=
      lt_of_le_of_ne hnot.2 ((oneBasedLabel_injective c).ne hzb_ne)
    set w := treeMedian hT a b z
    have hw_ab : w ∈ p.support := treeMedian_mem_left hT a b z
    have hw_az : w ∈ (hT.uniquePath a z).support := treeMedian_mem_right hT a b z
    have hw_bz : w ∈ (hT.uniquePath b z).support := treeMedian_mem_bottom hT a b z
    have hwz_ne : w ≠ z := fun h ↦ hz (h ▸ hw_ab)
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw_ab
    have hw_bounds := hle_p (by omega : i < m)
    rw [hi_eq] at hw_bounds
    have hd_az : T.dist a w + T.dist w z = T.dist a z :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hw_az
    have hd_bz : T.dist b w + T.dist w z = T.dist b z :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hw_bz
    have hdwz_pos : 0 < T.dist w z := hT.connected.pos_dist_of_ne hwz_ne
    have hca := (mem_consistentSet.mp ha_mem) w z (by omega)
    have hcb := (mem_consistentSet.mp hb_mem) w z (by omega)
    rw [labelDist_of_le c hw_bounds.1, labelDist_of_le c (le_of_lt hza_lt)] at hca
    rw [labelDist_of_ge c hw_bounds.2, labelDist_of_ge c (le_of_lt hzb_lt)] at hcb
    have hw_eq_z : w = z := oneBasedLabel_injective c (by omega)
    exact hwz_ne hw_eq_z
  -- Part (ii): exact values `c(p_i) = c(a) + i`
  have himg_eq : p.support.toFinset.image (oneBasedLabel c) =
      Finset.Icc (oneBasedLabel c a) (oneBasedLabel c b) := by
    ext k
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_Icc]
    refine ⟨?_, fun ⟨hk1, hk2⟩ ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      rw [← hi_eq]
      exact hle_p (by omega : i < m)
    · have ha1 := (oneBasedLabel_bounds c a).1
      have hb2 := (oneBasedLabel_bounds c b).2
      obtain ⟨z, hz_eq⟩ := exists_oneBasedLabel_eq c (k := k) (by omega) (by omega)
      refine ⟨z, ?_, hz_eq⟩
      by_contra hz_not_p
      rcases hpart3 z hz_not_p with hlt1 | hlt2 <;> omega
  have hcard_p : p.support.toFinset.card = m := by
    rw [List.toFinset_card_of_nodup (hT.uniquePath_isPath a b).support_nodup, Walk.length_support]
  have hcard_icc : (Finset.Icc (oneBasedLabel c a) (oneBasedLabel c b)).card = m := by
    rw [← himg_eq, Finset.card_image_of_injective _ (oneBasedLabel_injective c), hcard_p]
  rw [Nat.card_Icc] at hcard_icc
  have hcb_eq : oneBasedLabel c b = oneBasedLabel c a + m - 1 := by omega
  have hpi_eq : ∀ i : ℕ, i < m → oneBasedLabel c (p.getVert i) = oneBasedLabel c a + i := by
    have hlower : ∀ i : ℕ, i < m → oneBasedLabel c a + i ≤ oneBasedLabel c (p.getVert i) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hmono_p (Nat.lt_succ_self i) hi
        have hsucc : i.succ = i + 1 := rfl
        rw [hsucc] at h2
        omega
    have hupper : ∀ d : ℕ, d < m →
        oneBasedLabel c (p.getVert (m - 1 - d)) + d ≤ oneBasedLabel c b := by
      intro d
      induction d with
      | zero =>
        intro _
        have hsub : m - 1 - 0 = p.length := by omega
        rw [hsub, Walk.getVert_length]
        simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hmono_p (by omega : m - 1 - (d + 1) < m - 1 - d) (by omega)
        omega
    intro i hi
    have h1 := hlower i hi
    have h2 := hupper (m - 1 - i) (by omega)
    have hsub : m - 1 - (m - 1 - i) = i := by omega
    rw [hsub] at h2
    omega
  exact ⟨hpart1, ⟨hpi_eq, hcb_eq, himg_eq⟩, hpart3⟩

/-- **Corollary 3.5 (`cor:ballgrowth`)**: With the notation of Theorem 3.3, for any integer `t`
with `1 ≤ t ≤ m - 2`:
* `N^t[a] ⊆ {p_0, ..., p_t} ∪ c⁻¹([c(a) - t - 1, c(a) - 1])` and `|N^t[a]| ≤ 2t + 2`;
* `N^t[b] ⊆ {p_{m-1}, ..., p_{m-1-t}} ∪ c⁻¹([c(b) + 1, c(b) + t + 1])` and `|N^t[b]| ≤ 2t + 2`. -/
theorem corollary_ballgrowth [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (c : VertexLabeling V) (hS : 2 ≤ (consistentSet T c).card) {a b : V}
    (ha_mem : a ∈ consistentSet T c) (hb_mem : b ∈ consistentSet T c)
    (ha_min : ∀ x ∈ consistentSet T c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet T c, oneBasedLabel c x ≤ oneBasedLabel c b)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t + 2 ≤ (hT.uniquePath a b).length + 1) :
    let p := hT.uniquePath a b
    let m := p.length + 1
    (T.closedBallFinset a t ⊆
      (Finset.range (t + 1)).image (fun i ↦ p.getVert i) ∪
        Finset.univ.filter (fun z ↦
          oneBasedLabel c a - t - 1 ≤ oneBasedLabel c z ∧
            oneBasedLabel c z ≤ oneBasedLabel c a - 1)) ∧
    (T.closedBallFinset a t).card ≤ 2 * t + 2 ∧
    (T.closedBallFinset b t ⊆
      (Finset.range (t + 1)).image (fun i ↦ p.getVert (m - 1 - i)) ∪
        Finset.univ.filter (fun z ↦
          oneBasedLabel c b + 1 ≤ oneBasedLabel c z ∧
            oneBasedLabel c z ≤ oneBasedLabel c b + t + 1)) ∧
    (T.closedBallFinset b t).card ≤ 2 * t + 2 := by
  dsimp only
  set p := hT.uniquePath a b
  set m := p.length + 1
  obtain ⟨_, ⟨hpi_eq, hcb_eq, _⟩, _⟩ := theorem_path hT c hS ha_mem hb_mem ha_min hb_max
  have hpi_p : ∀ i < m, oneBasedLabel c (p.getVert i) = oneBasedLabel c a + i := hpi_eq
  have hcb_p : oneBasedLabel c b = oneBasedLabel c a + m - 1 := hcb_eq
  have hp_len : p.length = T.dist a b := hT.uniquePath_length_eq_dist a b
  -- Bound around `a`
  have ha_sub : T.closedBallFinset a t ⊆
      (Finset.range (t + 1)).image (fun i ↦ p.getVert i) ∪
        Finset.univ.filter (fun z ↦
          oneBasedLabel c a - t - 1 ≤ oneBasedLabel c z ∧
            oneBasedLabel c z ≤ oneBasedLabel c a - 1) := by
    intro x hx
    rw [hT.connected.mem_closedBallFinset_iff] at hx
    have hda_pt1 : T.dist a (p.getVert (t + 1)) = t + 1 :=
      (dist_getVert_of_length_eq_dist hp_len (by omega)).1
    have hcons := (mem_consistentSet.mp ha_mem) x (p.getVert (t + 1)) (by omega)
    have hld_pt1 : labelDist c a (p.getVert (t + 1)) = t + 1 := by
      rw [labelDist_of_le (u := a) (v := p.getVert (t + 1)) c
        (by rw [hpi_p (t + 1) (by omega)]; omega), hpi_p (t + 1) (by omega)]
      omega
    rw [hld_pt1] at hcons
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hxa : oneBasedLabel c x < oneBasedLabel c a
    · right
      rw [labelDist_of_ge c (le_of_lt hxa)] at hcons
      omega
    · left
      rw [labelDist_of_le c (by omega)] at hcons
      set d := oneBasedLabel c x - oneBasedLabel c a
      have hd_le : d ≤ t + 1 := by omega
      have hx_eq_pd : x = p.getVert d := by
        apply oneBasedLabel_injective c
        rw [hpi_p d (by omega)]
        omega
      have hd_ne : d ≠ t + 1 := by
        intro heq
        rw [heq] at hx_eq_pd
        rw [hx_eq_pd, hda_pt1] at hx
        omega
      exact ⟨d, by omega, hx_eq_pd.symm⟩
  have ha_card : (T.closedBallFinset a t).card ≤ 2 * t + 2 := by
    have hcard_low : (Finset.univ.filter (fun z : V ↦
        oneBasedLabel c a - t - 1 ≤ oneBasedLabel c z ∧
          oneBasedLabel c z ≤ oneBasedLabel c a - 1)).card ≤ t + 1 := by
      have hinj : Set.InjOn (oneBasedLabel c) (Finset.univ.filter (fun z : V ↦
          oneBasedLabel c a - t - 1 ≤ oneBasedLabel c z ∧
            oneBasedLabel c z ≤ oneBasedLabel c a - 1)) :=
        (oneBasedLabel_injective c).injOn
      calc (Finset.univ.filter _).card
          = ((Finset.univ.filter _).image (oneBasedLabel c)).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc (oneBasedLabel c a - t - 1) (oneBasedLabel c a - 1)).card := by
              refine Finset.card_le_card fun k hk ↦ ?_
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
              simp only [Finset.mem_Icc]
              omega
        _ ≤ t + 1 := by rw [Nat.card_Icc]; omega
    calc (T.closedBallFinset a t).card
        ≤ ((Finset.range (t + 1)).image (fun i ↦ p.getVert i) ∪
            Finset.univ.filter _).card := Finset.card_le_card ha_sub
      _ ≤ ((Finset.range (t + 1)).image (fun i ↦ p.getVert i)).card +
            (Finset.univ.filter _).card := Finset.card_union_le _ _
      _ ≤ (Finset.range (t + 1)).card + (t + 1) :=
            Nat.add_le_add Finset.card_image_le hcard_low
      _ = 2 * t + 2 := by rw [Finset.card_range]; omega
  -- Bound around `b`
  have hb_sub : T.closedBallFinset b t ⊆
      (Finset.range (t + 1)).image (fun i ↦ p.getVert (m - 1 - i)) ∪
        Finset.univ.filter (fun z ↦
          oneBasedLabel c b + 1 ≤ oneBasedLabel c z ∧
            oneBasedLabel c z ≤ oneBasedLabel c b + t + 1) := by
    intro x hx
    rw [hT.connected.mem_closedBallFinset_iff] at hx
    have hdb_pt1 : T.dist b (p.getVert (m - 1 - (t + 1))) = t + 1 := by
      have h :=
        (dist_getVert_of_length_eq_dist hp_len (by omega : m - 1 - (t + 1) ≤ p.length)).2
      omega
    have hcons := (mem_consistentSet.mp hb_mem) x (p.getVert (m - 1 - (t + 1))) (by omega)
    have hlbl_pt1 :
        oneBasedLabel c (p.getVert (m - 1 - (t + 1))) + (t + 1) = oneBasedLabel c b := by
      rw [hpi_p (m - 1 - (t + 1)) (by omega)]
      omega
    rw [labelDist_of_ge c (by omega :
      oneBasedLabel c (p.getVert (m - 1 - (t + 1))) ≤ oneBasedLabel c b)] at hcons
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hxb : oneBasedLabel c b < oneBasedLabel c x
    · right
      rw [labelDist_of_le c (le_of_lt hxb)] at hcons
      omega
    · left
      rw [labelDist_of_ge c (by omega)] at hcons
      set d := oneBasedLabel c b - oneBasedLabel c x
      have hd_le : d ≤ t + 1 := by omega
      have hx_eq_pd : x = p.getVert (m - 1 - d) := by
        apply oneBasedLabel_injective c
        rw [hpi_p (m - 1 - d) (by omega)]
        omega
      have hd_ne : d ≠ t + 1 := by
        intro heq
        rw [heq] at hx_eq_pd
        rw [hx_eq_pd, hdb_pt1] at hx
        omega
      exact ⟨d, by omega, hx_eq_pd.symm⟩
  have hb_card : (T.closedBallFinset b t).card ≤ 2 * t + 2 := by
    have hcard_high : (Finset.univ.filter (fun z : V ↦
        oneBasedLabel c b + 1 ≤ oneBasedLabel c z ∧
          oneBasedLabel c z ≤ oneBasedLabel c b + t + 1)).card ≤ t + 1 := by
      have hinj : Set.InjOn (oneBasedLabel c) (Finset.univ.filter (fun z : V ↦
          oneBasedLabel c b + 1 ≤ oneBasedLabel c z ∧
            oneBasedLabel c z ≤ oneBasedLabel c b + t + 1)) :=
        (oneBasedLabel_injective c).injOn
      calc (Finset.univ.filter _).card
          = ((Finset.univ.filter _).image (oneBasedLabel c)).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc (oneBasedLabel c b + 1) (oneBasedLabel c b + t + 1)).card := by
              refine Finset.card_le_card fun k hk ↦ ?_
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
              simp only [Finset.mem_Icc]
              omega
        _ ≤ t + 1 := by rw [Nat.card_Icc]; omega
    calc (T.closedBallFinset b t).card
        ≤ ((Finset.range (t + 1)).image (fun i ↦ p.getVert (m - 1 - i)) ∪
            Finset.univ.filter _).card := Finset.card_le_card hb_sub
      _ ≤ ((Finset.range (t + 1)).image (fun i ↦ p.getVert (m - 1 - i))).card +
            (Finset.univ.filter _).card := Finset.card_union_le _ _
      _ ≤ (Finset.range (t + 1)).card + (t + 1) :=
            Nat.add_le_add Finset.card_image_le hcard_high
      _ = 2 * t + 2 := by rw [Finset.card_range]; omega
  exact ⟨ha_sub, ha_card, hb_sub, hb_card⟩

/-- **Corollary 3.6 (`cor:branch`)**: With the notation of Theorem 3.3 (`p_i = p.getVert i` for
`0 ≤ i < m`), let `0 < i < m - 1` and let `y` be a neighbor of `p_i` outside `V(P_{ab})`:
1. If `i + 2 ≤ m - 1`, then `c(y) < c(a)` (`y ∈ L`);
2. If `2 ≤ i`, then `c(b) < c(y)` (`y ∈ H`);
3. Consequently, `deg_T(p_i) = 2` whenever `2 ≤ i ≤ m - 3`. -/
theorem corollary_branch {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (c : VertexLabeling V) (hS : 2 ≤ (consistentSet T c).card) {a b : V}
    (ha_mem : a ∈ consistentSet T c) (hb_mem : b ∈ consistentSet T c)
    (ha_min : ∀ x ∈ consistentSet T c, oneBasedLabel c a ≤ oneBasedLabel c x)
    (hb_max : ∀ x ∈ consistentSet T c, oneBasedLabel c x ≤ oneBasedLabel c b) :
    let p := hT.uniquePath a b
    let m := p.length + 1
    (∀ (i : ℕ) (y : V), 0 < i → i + 2 ≤ m - 1 →
      T.Adj (p.getVert i) y → y ∉ p.support →
      oneBasedLabel c y < oneBasedLabel c a) ∧
    (∀ (i : ℕ) (y : V), 2 ≤ i → i + 1 < m →
      T.Adj (p.getVert i) y → y ∉ p.support →
      oneBasedLabel c b < oneBasedLabel c y) ∧
    (∀ i : ℕ, 2 ≤ i → i + 2 ≤ m - 1 → T.degree (p.getVert i) = 2) := by
  classical
  dsimp only
  set p := hT.uniquePath a b
  set m := p.length + 1
  obtain ⟨_, ⟨hpi_eq, hcb_eq, _⟩, hpart3⟩ := theorem_path hT c hS ha_mem hb_mem ha_min hb_max
  have hpi_p : ∀ i < m, oneBasedLabel c (p.getVert i) = oneBasedLabel c a + i := hpi_eq
  have hcb_p : oneBasedLabel c b = oneBasedLabel c a + m - 1 := hcb_eq
  have hp_len : p.length = T.dist a b := hT.uniquePath_length_eq_dist a b
  have hpart_i : ∀ (i : ℕ) (y : V), 0 < i → i + 2 ≤ m - 1 →
      T.Adj (p.getVert i) y → y ∉ p.support →
      oneBasedLabel c y < oneBasedLabel c a := by
    intro i y hi1 hi2 hadj hy_not_p
    by_cases hya : oneBasedLabel c y < oneBasedLabel c a
    · exact hya
    · have hda_pi : T.dist a (p.getVert i) = i :=
        (dist_getVert_of_length_eq_dist hp_len (by omega)).1
      have hda_y : T.dist a y ≤ i + 1 := by
        calc T.dist a y ≤ T.dist a (p.getVert i) + T.dist (p.getVert i) y :=
              hT.connected.dist_triangle
          _ = i + 1 := by rw [hda_pi, dist_eq_one_iff_adj.mpr hadj]
      have hda_pi2 : T.dist a (p.getVert (i + 2)) = i + 2 :=
        (dist_getVert_of_length_eq_dist hp_len (by omega)).1
      have hcons := (mem_consistentSet.mp ha_mem) y (p.getVert (i + 2)) (by omega)
      have hld_pi2 : labelDist c a (p.getVert (i + 2)) = i + 2 := by
        rw [labelDist_of_le c (by rw [hpi_p (i + 2) (by omega)]; omega), hpi_p (i + 2) (by omega)]
        omega
      rw [labelDist_of_le c (by omega), hld_pi2] at hcons
      rcases hpart3 y hy_not_p with hlt | hgt <;> omega
  have hpart_ii : ∀ (i : ℕ) (y : V), 2 ≤ i → i + 1 < m →
      T.Adj (p.getVert i) y → y ∉ p.support →
      oneBasedLabel c b < oneBasedLabel c y := by
    intro i y hi1 hi2 hadj hy_not_p
    by_cases hyb : oneBasedLabel c b < oneBasedLabel c y
    · exact hyb
    · have hdb_pi : T.dist b (p.getVert i) = p.length - i :=
        (dist_getVert_of_length_eq_dist hp_len (by omega)).2
      have hdb_y : T.dist b y ≤ p.length - i + 1 := by
        calc T.dist b y ≤ T.dist b (p.getVert i) + T.dist (p.getVert i) y :=
              hT.connected.dist_triangle
          _ = p.length - i + 1 := by rw [hdb_pi, dist_eq_one_iff_adj.mpr hadj]
      have hdb_pi2 : T.dist b (p.getVert (i - 2)) = p.length - (i - 2) :=
        (dist_getVert_of_length_eq_dist hp_len (by omega)).2
      have hcons := (mem_consistentSet.mp hb_mem) y (p.getVert (i - 2)) (by omega)
      have hlbl :
          oneBasedLabel c (p.getVert (i - 2)) + (p.length - i + 2) = oneBasedLabel c b := by
        rw [hpi_p (i - 2) (by omega)]
        omega
      rw [labelDist_of_ge c (by omega), labelDist_of_ge c (by omega)] at hcons
      rcases hpart3 y hy_not_p with hlt | hgt <;> omega
  have hpart_iii : ∀ i : ℕ, 2 ≤ i → i + 2 ≤ m - 1 → T.degree (p.getVert i) = 2 := by
    intro i hi1 hi2
    have hnb_eq : T.neighborFinset (p.getVert i) = {p.getVert (i - 1), p.getVert (i + 1)} := by
      ext y
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hadj ↦ ?_, ?_⟩
      · have hy_in_p : y ∈ p.support := by
          by_contra hy_not
          have h1 := hpart_i i y (by omega) hi2 hadj hy_not
          have h2 := hpart_ii i y hi1 (by omega) hadj hy_not
          omega
        obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hy_in_p
        rw [← hj_eq] at hadj ⊢
        have hdi := dist_getVert_of_length_eq_dist hp_len (by omega : i ≤ p.length)
        have hdj := dist_getVert_of_length_eq_dist hp_len hj_le
        have hdist1 : T.dist (p.getVert i) (p.getVert j) = 1 := dist_eq_one_iff_adj.mpr hadj
        have htri1 : T.dist a (p.getVert j) ≤ T.dist a (p.getVert i) + 1 := by
          rw [← hdist1]
          exact hT.connected.dist_triangle
        have htri2 : T.dist a (p.getVert i) ≤ T.dist a (p.getVert j) + 1 := by
          rw [SimpleGraph.dist_comm] at hdist1
          rw [← hdist1]
          exact hT.connected.dist_triangle
        have hne_ij : j ≠ i := by
          intro h
          subst h
          exact T.loopless.irrefl _ hadj
        rcases (by omega : j = i - 1 ∨ j = i + 1) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · have h1 := p.adj_getVert_succ (by omega : i - 1 < p.length)
          have hsub : i - 1 + 1 = i := by omega
          rw [hsub] at h1
          exact h1.symm
        · exact p.adj_getVert_succ (by omega : i < p.length)
    rw [← card_neighborFinset_eq_degree, hnb_eq, Finset.card_pair]
    intro hcontra
    have h1 := congrArg (oneBasedLabel c) hcontra
    rw [hpi_p (i - 1) (by omega), hpi_p (i + 1) (by omega)] at h1
    omega
  exact ⟨hpart_i, hpart_ii, hpart_iii⟩

end TreePathStructure

end Papers.arxiv_2609_03803
