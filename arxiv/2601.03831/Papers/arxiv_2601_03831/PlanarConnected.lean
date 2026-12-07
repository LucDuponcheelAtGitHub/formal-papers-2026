module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Zheyu Wu, Shanpu Shen, Bruno
   Clerckx, "Low-Complexity Planar Beyond-Diagonal RIS Architecture Design Using Graph Theory",
   arXiv:2601.03831 (v1), https://arxiv.org/abs/2601.03831. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
public import PaperLib.Topology.JordanCurve.PlanarGraph.Models
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2601_03831.Model

/-!
# Planar-Connected Beyond-Diagonal RIS Architectures

Formalizes Section III (Definition 1, Figure 1, and Propositions 1–3) of *Low-Complexity Planar
Beyond-Diagonal RIS Architecture Design Using Graph Theory* (`arXiv:2601.03831v2`) by M. Nerini,
Z. Wu, S. Shen, and B. Clerckx:

1. **Definition 1 (Planar-Connected RIS Architecture) and Figure 1**:
   - Reuses upstream equivalences `SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar`,
     `SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar`, and subgraph monotonicity
     `SimpleGraph.IsTopologicallyPlanar.mono` from `PaperLib`.
   - Figure 1: non-planarity of $K_5$
     (`fig1a_fullyConnectedGraph_five_not_isTopologicallyPlanar`) and planarity of $K_4$
     (`fig1b_fullyConnectedGraph_four_isTopologicallyPlanar`).
   - `IsPlanarConnectedFamily arch`: a family `arch : ∀ N : ℕ, SimpleGraph (Fin N)` of $N$-element
     BD-RIS circuit topology graphs is planar-connected if `(arch N).IsTopologicallyPlanar` holds
     for every number of RIS elements $N \in \mathbb{N}$.
2. **Proposition 1 (`\label{pro:forest}`, Forest-, Tree-, and Single-Connected RIS)**:
   - Every acyclic simple graph (forest) is Kuratowski-planar (`isKuratowskiPlanar_of_isAcyclic`)
     and, when finite, topologically planar (`isTopologicallyPlanar_of_isAcyclic`).
   - Consequently, every forest-connected (`isPlanarConnectedFamily_of_forall_isAcyclic`),
     tree-connected (`isTopologicallyPlanar_of_isTree`,
     `isPlanarConnectedFamily_of_forall_isTree` for $N \ge 1$, witnessed by
     `isTree_stemConnectedGraph_one`), and single-connected
     (`isPlanarConnectedFamily_singleConnectedGraph`) BD-RIS architecture is planar-connected.
3. **Proposition 2 (`\label{pro:group}`, Group-Connected and Fully-Connected RIS)**:
   - A group-connected RIS architecture with group size $N_G$ is planar-connected if and only if
     $N_G \le 4$ (`isPlanarConnectedFamily_groupConnectedGraph_iff`), and the same characterization
     holds when $N = G N_G$ is restricted to exact multiples of $N_G$
     (`forall_groupConnectedGraph_mul_isTopologicallyPlanar_iff`).
   - The fully-connected RIS architecture is not planar-connected
     (`not_isPlanarConnectedFamily_fullyConnectedGraph`), being planar if and only if $N \le 4$
     (`isTopologicallyPlanar_fullyConnectedGraph_iff`).
4. **Proposition 3 (`\label{pro:stem}`, $Q$-Stem-Connected RIS)**:
   - A $Q$-stem-connected RIS architecture is planar-connected if and only if $Q \le 2$
     (`isPlanarConnectedFamily_stemConnectedGraph_iff`).

Proposition 4 ($Q$-band-connected RIS, $Q \le 3$) and Table I are formalized in
`Papers.arxiv_2601_03831.BandConnected`.

## Main declarations

* `Papers.arxiv_2601_03831.IsPlanarConnectedFamily`
* `Papers.arxiv_2601_03831.fig1a_fullyConnectedGraph_five_not_isTopologicallyPlanar`
* `Papers.arxiv_2601_03831.fig1b_fullyConnectedGraph_four_isTopologicallyPlanar`
* `Papers.arxiv_2601_03831.isKuratowskiPlanar_of_isAcyclic`
* `Papers.arxiv_2601_03831.isTopologicallyPlanar_of_isAcyclic`
* `Papers.arxiv_2601_03831.isTopologicallyPlanar_of_isTree`
* `Papers.arxiv_2601_03831.isTree_stemConnectedGraph_one`
* `Papers.arxiv_2601_03831.isPlanarConnectedFamily_of_forall_isAcyclic`
* `Papers.arxiv_2601_03831.isPlanarConnectedFamily_of_forall_isTree`
* `Papers.arxiv_2601_03831.isPlanarConnectedFamily_singleConnectedGraph`
* `Papers.arxiv_2601_03831.isPlanarConnectedFamily_groupConnectedGraph_iff`
* `Papers.arxiv_2601_03831.not_isPlanarConnectedFamily_fullyConnectedGraph`
* `Papers.arxiv_2601_03831.isPlanarConnectedFamily_stemConnectedGraph_iff`

## Source correspondence

* `main.tex` (`arXiv:2601.03831v2`), Section III:
  Definition 1, Figure 1, Proposition 1,
  Proposition 2, and Proposition 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_03831

open SimpleGraph Set Function

/-! ### 1. Figure 1 and Definition 1: Planar-Connected RIS Architectures -/

section PlanarityDefinition

/-- **Figure 1(a)**: the fully-connected RIS graph on five vertices
(`fullyConnectedGraph 5 = completeGraph (Fin 5)`, i.e., $K_5$) is non-planar. -/
theorem fig1a_fullyConnectedGraph_five_not_isTopologicallyPlanar :
    ¬ (fullyConnectedGraph 5).IsTopologicallyPlanar := by
  rw [fullyConnectedGraph_def]
  exact not_isTopologicallyPlanar_completeGraph_fin5

/-- **Figure 1(b)**: the fully-connected RIS graph on four vertices
(`fullyConnectedGraph 4 = completeGraph (Fin 4)`, i.e., $K_4$) is planar. -/
theorem fig1b_fullyConnectedGraph_four_isTopologicallyPlanar :
    (fullyConnectedGraph 4).IsTopologicallyPlanar := by
  rw [fullyConnectedGraph_def]
  exact isTopologicallyPlanar_completeGraph_fin4

/-- **Definition 1 (Planar-Connected RIS)**: a BD-RIS architecture family
`arch : ∀ N : ℕ, SimpleGraph (Fin N)` is *planar-connected* if its associated graph `arch N` is a
planar graph for every number of RIS elements $N \in \mathbb{N}$. -/
@[expose]
def IsPlanarConnectedFamily (arch : ∀ N : ℕ, SimpleGraph (Fin N)) : Prop :=
  ∀ N : ℕ, (arch N).IsTopologicallyPlanar

/-- Definitional expansion of `IsPlanarConnectedFamily`. -/
theorem isPlanarConnectedFamily_def (arch : ∀ N : ℕ, SimpleGraph (Fin N)) :
    IsPlanarConnectedFamily arch = ∀ N : ℕ, (arch N).IsTopologicallyPlanar := rfl

/-- Unfolding characterization of `IsPlanarConnectedFamily`. -/
@[simp, grind =]
theorem isPlanarConnectedFamily_iff (arch : ∀ N : ℕ, SimpleGraph (Fin N)) :
    IsPlanarConnectedFamily arch ↔ ∀ N : ℕ, (arch N).IsTopologicallyPlanar := Iff.rfl

/-- Characterization of `IsPlanarConnectedFamily` via Kuratowski planarity for all $N$. -/
theorem isPlanarConnectedFamily_iff_isKuratowskiPlanar (arch : ∀ N : ℕ, SimpleGraph (Fin N)) :
    IsPlanarConnectedFamily arch ↔ ∀ N : ℕ, (arch N).IsKuratowskiPlanar :=
  forall_congr' fun N ↦ isTopologicallyPlanar_iff_isKuratowskiPlanar (arch N)

/-- Characterization of `IsPlanarConnectedFamily` via Wagner planarity for all $N$. -/
theorem isPlanarConnectedFamily_iff_isWagnerPlanar (arch : ∀ N : ℕ, SimpleGraph (Fin N)) :
    IsPlanarConnectedFamily arch ↔ ∀ N : ℕ, (arch N).IsWagnerPlanar :=
  forall_congr' fun N ↦ isTopologicallyPlanar_iff_isWagnerPlanar (arch N)

/-- Subgraph monotonicity of `IsPlanarConnectedFamily`: if `arch₁ N ≤ arch₂ N` for every $N$ and
`arch₂` is planar-connected, then `arch₁` is planar-connected. -/
theorem IsPlanarConnectedFamily.mono {arch₁ arch₂ : ∀ N : ℕ, SimpleGraph (Fin N)}
    (hle : ∀ N : ℕ, arch₁ N ≤ arch₂ N) (h₂ : IsPlanarConnectedFamily arch₂) :
    IsPlanarConnectedFamily arch₁ :=
  fun N ↦ IsTopologicallyPlanar.mono (hle N) (h₂ N)

end PlanarityDefinition

/-! ### 2. Proposition 1: Forest-, Tree-, and Single-Connected RIS Architectures -/

section ForestConnected

variable {V W : Type*}

private lemma mem_dropLast_support_of_isPath {G : SimpleGraph V} {x y z : V} {q : G.Walk x y}
    (hq : q.IsPath) (hz : z ∈ q.support.dropLast) : z ∈ q.support ∧ z ≠ y := by
  refine ⟨List.mem_of_mem_dropLast hz, fun hzy ↦ ?_⟩
  have hnodup : q.support.Nodup := hq.support_nodup
  have hconcat : q.support.dropLast ++ [y] = q.support := by
    have hlast := Walk.getLast_support q
    have happ := List.dropLast_append_getLast (Walk.support_ne_nil q)
    rwa [hlast] at happ
  rw [← hconcat, List.nodup_append'] at hnodup
  exact hnodup.2.2 hz (hzy ▸ List.mem_singleton.mpr rfl)

/-- If a pattern graph $H$ contains two distinct vertices $a \neq b$ sharing two distinct common
neighbors $c_1 \neq c_2$, then no acyclic graph $G$ contains $H$ as a topological minor, since the
two subdivided paths through $c_1$ and $c_2$ would yield two distinct simple paths between $f(a)$
and $f(b)$ in $G$. -/
private lemma not_isTopologicalMinor_of_isAcyclic_of_diamond {H : SimpleGraph W}
    {G : SimpleGraph V} (hG : G.IsAcyclic) {a b c₁ c₂ : W} (hab : a ≠ b) (hc₁₂ : c₁ ≠ c₂)
    (hac₁ : H.Adj a c₁) (hc₁b : H.Adj c₁ b) (hac₂ : H.Adj a c₂) (hc₂b : H.Adj c₂ b) :
    ¬ IsTopologicalMinor H G := by
  rintro ⟨f, hf_inj, P, -, hP_path, hP_avoid, hP_disj⟩
  have hpath_through : ∀ {c : W} (hac : H.Adj a c) (hcb : H.Adj c b),
      ((P hac).append (P hcb)).IsPath := by
    intro c hac hcb
    rw [Walk.isPath_append']
    refine ⟨(hP_path hac).dropLast, hP_path hcb, fun z hz₁ hz₂ ↦ ?_⟩
    obtain ⟨hz₁_supp, hz_ne_fc⟩ := mem_dropLast_support_of_isPath (hP_path hac) hz₁
    have hedge_ne : s(a, c) ≠ s(c, b) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨hac_eq, _⟩ | ⟨hab_eq, _⟩
      · exact hac.ne hac_eq
      · exact hab hab_eq
    obtain ⟨hend₁, hend₂⟩ := hP_disj hac hcb hedge_ne z hz₁_supp hz₂
    have hza : z = f a := hend₁.resolve_right hz_ne_fc
    have hzb : z = f b := hend₂.resolve_left hz_ne_fc
    exact hf_inj.ne hab (hza.symm.trans hzb)
  let path₁ : G.Path (f a) (f b) := ⟨(P hac₁).append (P hc₁b), hpath_through hac₁ hc₁b⟩
  let path₂ : G.Path (f a) (f b) := ⟨(P hac₂).append (P hc₂b), hpath_through hac₂ hc₂b⟩
  have hEq : path₁ = path₂ := @Subsingleton.elim _ (hG.subsingleton_path (f a) (f b)) path₁ path₂
  have hfc₁_mem₁ : f c₁ ∈ path₁.1.support := by
    change f c₁ ∈ ((P hac₁).append (P hc₁b)).support
    rw [Walk.support_append]
    exact List.mem_append_left _ (Walk.end_mem_support (P hac₁))
  have hfc₁_mem₂ : f c₁ ∈ ((P hac₂).append (P hc₂b)).support := by
    have hsupp := congrArg (fun p : G.Path (f a) (f b) ↦ p.1.support) hEq
    exact hsupp ▸ hfc₁_mem₁
  rw [Walk.support_append, List.mem_append] at hfc₁_mem₂
  rcases hfc₁_mem₂ with hleft | hright
  · rcases hP_avoid hac₂ c₁ hleft with rfl | rfl
    · exact hac₁.ne rfl
    · exact hc₁₂ rfl
  · rcases hP_avoid hc₂b c₁ (List.mem_of_mem_tail hright) with rfl | rfl
    · exact hc₁₂ rfl
    · exact hc₁b.ne rfl

/-- Every acyclic simple graph (forest) is Kuratowski-planar. -/
theorem isKuratowskiPlanar_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.IsKuratowskiPlanar := by
  refine ⟨?_, ?_⟩
  · exact not_isTopologicalMinor_of_isAcyclic_of_diamond hG
      (a := (0 : Fin 5)) (b := 1) (c₁ := 2) (c₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isTopologicalMinor_of_isAcyclic_of_diamond hG
      (a := (Sum.inl 0 : Fin 3 ⊕ Fin 3)) (b := Sum.inl 1) (c₁ := Sum.inr 0) (c₂ := Sum.inr 1)
      (by decide) (by decide)
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)

/-- **Proposition 1 (`\label{pro:forest}`, finite graph form)**: every finite acyclic simple graph
(forest) is topologically planar. -/
theorem isTopologicallyPlanar_of_isAcyclic [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_isKuratowskiPlanar G).mpr (isKuratowskiPlanar_of_isAcyclic hG)

/-- **Proposition 1 (`\label{pro:forest}`, tree specialization)**: every finite tree is
topologically planar. -/
theorem isTopologicallyPlanar_of_isTree [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.IsTopologicallyPlanar :=
  isTopologicallyPlanar_of_isAcyclic hG.isAcyclic

/-- **Proposition 1 (`\label{pro:forest}`, family form)**: any forest-connected BD-RIS architecture
family (where `arch N` is acyclic for every $N$) is planar-connected. -/
theorem isPlanarConnectedFamily_of_forall_isAcyclic {arch : ∀ N : ℕ, SimpleGraph (Fin N)}
    (h : ∀ N : ℕ, (arch N).IsAcyclic) : IsPlanarConnectedFamily arch :=
  fun N ↦ isTopologicallyPlanar_of_isAcyclic (h N)

/-- **Proposition 1 (`\label{pro:forest}`, tree-connected family form)**: any tree-connected BD-RIS
architecture family (where `arch N` is a tree for every $N \ge 1$) is planar-connected. -/
theorem isPlanarConnectedFamily_of_forall_isTree {arch : ∀ N : ℕ, SimpleGraph (Fin N)}
    (h : ∀ N : ℕ, 1 ≤ N → (arch N).IsTree) : IsPlanarConnectedFamily arch := by
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact isTopologicallyPlanar_of_card_le_four _ (by simp)
  · exact isTopologicallyPlanar_of_isTree (h N hN)

/-- For every $N \ge 1$, the $1$-stem-connected RIS graph `stemConnectedGraph 1 N` (star graph
centered at vertex `0`) is a tree (`IsTree`), providing a non-vacuous witness for
`isPlanarConnectedFamily_of_forall_isTree`. -/
theorem isTree_stemConnectedGraph_one {N : ℕ} (hN : 1 ≤ N) :
    (stemConnectedGraph 1 N).IsTree := by
  have hAcyclic : (stemConnectedGraph 1 N).IsAcyclic := by
    refine isAcyclic_of_forall_adj_le_eq (fun v : Fin N ↦ if v.val = 0 then (0 : ℕ) else 1)
      fun v u w hvu hvw hfu hfw ↦ ?_
    rw [stemConnectedGraph_adj] at hvu hvw
    by_cases hv : v.val = 0
    · simp only [hv, ↓reduceIte, Nat.le_zero, ite_eq_left_iff] at hfu hfw
      have hu : u.val = 0 := by_contra fun h ↦ absurd (hfu h) one_ne_zero
      have hw : w.val = 0 := by_contra fun h ↦ absurd (hfw h) one_ne_zero
      exact Fin.ext (hu.trans hw.symm)
    · have hu : u.val = 0 := by omega
      have hw : w.val = 0 := by omega
      exact Fin.ext (hu.trans hw.symm)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hConn : (stemConnectedGraph 1 N).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin N, (stemConnectedGraph 1 N).Reachable ⟨0, hN⟩ w := fun w ↦ by
      by_cases hw : w = ⟨0, hN⟩
      · subst hw; exact .refl _
      · refine Adj.reachable ?_
        rw [stemConnectedGraph_adj]
        exact ⟨Ne.symm hw, Or.inl (by simp)⟩
    exact (h0 u).symm.trans (h0 v)
  exact ⟨hConn, hAcyclic⟩

/-- Witness that the tree-connected architecture hypothesis in Proposition 1 is inhabited:
`stemConnectedGraph 1` is a tree for every $N \ge 1$, hence planar-connected. -/
theorem isPlanarConnectedFamily_stemConnectedGraph_one_of_isTree :
    IsPlanarConnectedFamily (stemConnectedGraph 1) :=
  isPlanarConnectedFamily_of_forall_isTree fun _ hN ↦ isTree_stemConnectedGraph_one hN

/-- The single-connected BD-RIS graph on $N$ elements is acyclic for every $N$. -/
theorem isAcyclic_singleConnectedGraph (N : ℕ) : (singleConnectedGraph N).IsAcyclic := by
  rw [singleConnectedGraph_def]
  intro v p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons hadj _ => exact False.elim hadj

/-- **Proposition 1 (`\label{pro:forest}`, single-connected special case)**: the single-connected
BD-RIS architecture is planar-connected. -/
theorem isPlanarConnectedFamily_singleConnectedGraph :
    IsPlanarConnectedFamily singleConnectedGraph :=
  isPlanarConnectedFamily_of_forall_isAcyclic isAcyclic_singleConnectedGraph

end ForestConnected

/-! ### 3. Proposition 2: Group-Connected and Fully-Connected RIS Architectures -/

section GroupConnected

private lemma label_eq_of_walk {V α : Type*} {G : SimpleGraph V} {c : V → α}
    (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u = c v) {u v : V} (p : G.Walk u v) :
    c u = c v := by
  induction p with
  | nil => rfl
  | cons hadj q ih => exact (hc hadj).trans ih

private lemma ncard_group_fiber_le {N_G N : ℕ} (hNG : 0 < N_G) (q : ℕ) :
    ({v : Fin N | v.val / N_G = q} : Set (Fin N)).ncard ≤ N_G := by
  let S : Set (Fin N) := {v : Fin N | v.val / N_G = q}
  let g : S → Fin N_G := fun v ↦ ⟨v.1.val % N_G, Nat.mod_lt _ hNG⟩
  have hg_inj : Injective g := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ hEq
    have hmod : u.val % N_G = v.val % N_G := congrArg Fin.val hEq
    have hdiv : u.val / N_G = v.val / N_G := hu.trans hv.symm
    apply Subtype.ext
    apply Fin.ext
    rw [← Nat.div_add_mod u.val N_G, ← Nat.div_add_mod v.val N_G, hdiv, hmod]
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective g hg_inj).trans (by simp)

/-- When $N_G \le 4$, the group-connected BD-RIS graph on $N$ elements is topologically planar for
every $N \in \mathbb{N}$, because every connected component has at most $N_G \le 4$ vertices and
cannot host a topological minor of the connected graphs $K_5$ ($5$ vertices) or $K_{3,3}$ ($6$
vertices). -/
theorem isTopologicallyPlanar_groupConnectedGraph_of_le_four {N_G : ℕ} (hNG : N_G ≤ 4) (N : ℕ) :
    (groupConnectedGraph N_G N).IsTopologicallyPlanar := by
  by_cases h0 : N_G = 0
  · subst h0
    have hbot : groupConnectedGraph 0 N = singleConnectedGraph N := by
      ext u v
      simp [groupConnectedGraph_adj, singleConnectedGraph_adj]
    rw [hbot]
    exact isPlanarConnectedFamily_singleConnectedGraph N
  · have hNG_pos : 0 < N_G := Nat.pos_of_ne_zero h0
    rw [isTopologicallyPlanar_iff_isKuratowskiPlanar]
    let G := groupConnectedGraph N_G N
    have hc : ∀ ⦃u v : Fin N⦄, G.Adj u v → u.val / N_G = v.val / N_G := fun u v h ↦ h.2.2
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf_inj, P, -⟩
      have hsame : ∀ i : Fin 5,
          f i ∈ ({v : Fin N | v.val / N_G = (f 0).val / N_G} : Set (Fin N)) := by
        intro i
        change (f i).val / N_G = (f 0).val / N_G
        by_cases hi : i = 0
        · subst hi; rfl
        · have hadj : (completeGraph (Fin 5)).Adj i 0 := hi
          exact label_eq_of_walk hc (P hadj)
      have hsub : range f ⊆ {v : Fin N | v.val / N_G = (f 0).val / N_G} := by
        rintro _ ⟨i, rfl⟩; exact hsame i
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin] at hle
      have hfib := (ncard_group_fiber_le (N := N) hNG_pos ((f 0).val / N_G)).trans hNG
      omega
    · rintro ⟨f, hf_inj, P, -⟩
      let w₀ : Fin 3 ⊕ Fin 3 := Sum.inl 0
      have hsame_inr : ∀ j : Fin 3, (f (Sum.inr j)).val / N_G = (f w₀).val / N_G := fun j ↦ by
        have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr j) w₀ := Or.inr ⟨rfl, rfl⟩
        exact label_eq_of_walk hc (P hadj)
      have hsame : ∀ w : Fin 3 ⊕ Fin 3,
          f w ∈ ({v : Fin N | v.val / N_G = (f w₀).val / N_G} : Set (Fin N)) := by
        rintro (i | j)
        · change (f (Sum.inl i)).val / N_G = (f w₀).val / N_G
          have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl i) (Sum.inr 0) :=
            Or.inl ⟨rfl, rfl⟩
          exact (label_eq_of_walk hc (P hadj)).trans (hsame_inr 0)
        · exact hsame_inr j
      have hsub : range f ⊆ {v : Fin N | v.val / N_G = (f w₀).val / N_G} := by
        rintro _ ⟨w, rfl⟩; exact hsame w
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_range_of_injective hf_inj] at hle
      have hcard6 : Nat.card (Fin 3 ⊕ Fin 3) = 6 := by simp
      rw [hcard6] at hle
      have hfib := (ncard_group_fiber_le (N := N) hNG_pos ((f w₀).val / N_G)).trans hNG
      omega

/-- When $5 \le N_G$ and $5 \le N$, the first five elements of `groupConnectedGraph N_G N` form a
copy of $K_5$, so `groupConnectedGraph N_G N` is not topologically planar. -/
theorem not_isTopologicallyPlanar_groupConnectedGraph_of_five_le {N_G N : ℕ}
    (hNG : 5 ≤ N_G) (hN : 5 ≤ N) :
    ¬ (groupConnectedGraph N_G N).IsTopologicallyPlanar := by
  intro hP
  let emb : Copy (completeGraph (Fin 5)) (groupConnectedGraph N_G N) :=
    { toHom :=
        { toFun := Fin.castLE hN
          map_rel' := by
            intro u v huv
            rw [groupConnectedGraph_adj]
            have hu : (Fin.castLE hN u).val < N_G := u.isLt.trans_le hNG
            have hv : (Fin.castLE hN v).val < N_G := v.isLt.trans_le hNG
            refine ⟨(Fin.castLE_injective hN).ne huv.ne, by omega, ?_⟩
            rw [Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv] }
      injective' := Fin.castLE_injective hN }
  exact not_isTopologicallyPlanar_completeGraph_fin5 (emb.isTopologicallyPlanar hP)

/-- **Proposition 2 (`\label{pro:group}`, Part 1)**: a group-connected BD-RIS architecture with
group size $N_G$ is planar-connected if and only if $N_G \le 4$. -/
theorem isPlanarConnectedFamily_groupConnectedGraph_iff (N_G : ℕ) :
    IsPlanarConnectedFamily (groupConnectedGraph N_G) ↔ N_G ≤ 4 := by
  refine ⟨fun h ↦ ?_, fun h N ↦ isTopologicallyPlanar_groupConnectedGraph_of_le_four h N⟩
  by_contra hlt
  push Not at hlt
  exact not_isTopologicallyPlanar_groupConnectedGraph_of_five_le hlt le_rfl (h 5)

/-- **Proposition 2 (`\label{pro:group}`, equal-group-size variant $N = G N_G$)**: when $N = G N_G$
ranges over all positive multiples of the group size $N_G$, `groupConnectedGraph N_G (G * N_G)` is
planar for every number of groups $G \ge 1$ if and only if $N_G \le 4$. -/
theorem forall_groupConnectedGraph_mul_isTopologicallyPlanar_iff (N_G : ℕ) :
    (∀ G : ℕ, 0 < G → (groupConnectedGraph N_G (G * N_G)).IsTopologicallyPlanar) ↔ N_G ≤ 4 := by
  refine ⟨fun h ↦ ?_, fun h G _ ↦ isTopologicallyPlanar_groupConnectedGraph_of_le_four h (G * N_G)⟩
  by_contra hlt
  push Not at hlt
  have h1 := h 1 Nat.one_pos
  rw [one_mul] at h1
  exact not_isTopologicallyPlanar_groupConnectedGraph_of_five_le hlt hlt h1

/-- The $N$-element fully-connected BD-RIS graph is topologically planar if and only if
$N \le 4$. -/
theorem isTopologicallyPlanar_fullyConnectedGraph_iff (N : ℕ) :
    (fullyConnectedGraph N).IsTopologicallyPlanar ↔ N ≤ 4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ isTopologicallyPlanar_of_card_le_four (fullyConnectedGraph N)
    (by simpa using h)⟩
  by_contra hlt
  push Not at hlt
  rw [← groupConnectedGraph_eq_fullyConnectedGraph_of_le (le_refl N)] at h
  exact not_isTopologicallyPlanar_groupConnectedGraph_of_five_le hlt hlt h

/-- **Proposition 2 (`\label{pro:group}`, Part 2)**: the fully-connected BD-RIS architecture is not
planar-connected. -/
theorem not_isPlanarConnectedFamily_fullyConnectedGraph :
    ¬ IsPlanarConnectedFamily fullyConnectedGraph := by
  intro h
  have h5 := (isTopologicallyPlanar_fullyConnectedGraph_iff 5).mp (h 5)
  omega

end GroupConnected

/-! ### 4. Proposition 3: $Q$-Stem-Connected RIS Architectures -/

section StemConnected

private lemma three_le_ncard_neighborSet_completeGraph_fin5 (w : Fin 5) :
    3 ≤ ((completeGraph (Fin 5)).neighborSet w).ncard := by
  have heq : (completeGraph (Fin 5)).neighborSet w = ({w}ᶜ : Set (Fin 5)) := by
    ext x
    simp [ne_comm]
  rw [heq]
  have hunion := Set.ncard_union_eq (s := ({w}ᶜ : Set (Fin 5))) (t := ({w} : Set (Fin 5)))
    disjoint_compl_left (Set.toFinite _) (Set.toFinite _)
  rw [Set.compl_union_self, Set.ncard_univ, Set.ncard_singleton, Nat.card_fin] at hunion
  omega

private lemma three_le_ncard_neighborSet_completeBipartiteGraph_fin3 (w : Fin 3 ⊕ Fin 3) :
    3 ≤ ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet w).ncard := by
  rcases w with i | j
  · have hsub : range (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3) ⊆
        (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (Sum.inl i) := by
      rintro _ ⟨b, rfl⟩
      exact Or.inl ⟨rfl, rfl⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin] at hle
  · have hsub : range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) ⊆
        (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (Sum.inr j) := by
      rintro _ ⟨a, rfl⟩
      exact Or.inr ⟨rfl, rfl⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin] at hle

private lemma ncard_lt_le {Q N : ℕ} :
    ({u : Fin N | u.val < Q} : Set (Fin N)).ncard ≤ Q := by
  let S : Set (Fin N) := {u : Fin N | u.val < Q}
  let g : S → Fin Q := fun u ↦ ⟨u.1.val, u.2⟩
  have hg_inj : Injective g := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ hEq
    have hval := congrArg Fin.val hEq
    exact Subtype.ext (Fin.ext hval)
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective g hg_inj).trans (by simp)

private lemma ncard_neighborSet_stemConnectedGraph_le_of_le {Q N : ℕ} {v : Fin N}
    (hv : Q ≤ v.val) :
    ((stemConnectedGraph Q N).neighborSet v).ncard ≤ Q := by
  have hsub : (stemConnectedGraph Q N).neighborSet v ⊆ {u : Fin N | u.val < Q} := by
    intro u hu
    rw [mem_neighborSet, stemConnectedGraph_adj] at hu
    exact hu.2.resolve_left (by omega)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ncard_lt_le

/-- If every vertex of $H$ has at least $3$ neighbors and $H$ is a topological minor of
`stemConnectedGraph Q N` with $Q \le 2$, then $|V(H)| \le Q \le 2$ because every branch vertex must
have degree at least $3$ in `stemConnectedGraph Q N` and hence index $< Q$. -/
private lemma card_le_of_isTopologicalMinor_stemConnectedGraph {W : Type*}
    {H : SimpleGraph W} (hdeg : ∀ w : W, 3 ≤ (H.neighborSet w).ncard)
    {Q N : ℕ} (hQ : Q ≤ 2) (hminor : IsTopologicalMinor H (stemConnectedGraph Q N)) :
    Nat.card W ≤ Q := by
  rcases hminor with ⟨f, hf⟩
  have hlt : ∀ w : W, (f w).val < Q := by
    intro w
    by_contra hge
    push Not at hge
    have h1 := hdeg w
    have h2 := hf.ncard_neighborSet_le w (Set.toFinite _)
    have h3 := ncard_neighborSet_stemConnectedGraph_le_of_le hge
    omega
  let g : W → Fin Q := fun w ↦ ⟨(f w).val, hlt w⟩
  have hg_inj : Injective g := by
    intro w₁ w₂ hEq
    have hval := congrArg Fin.val hEq
    exact hf.injective (Fin.ext hval)
  exact (Nat.card_le_card_of_injective g hg_inj).trans (by simp)

/-- For $Q \le 2$, the $Q$-stem-connected BD-RIS graph on $N$ elements is topologically planar for
every $N \in \mathbb{N}$. -/
theorem isTopologicallyPlanar_stemConnectedGraph_of_le_two {Q : ℕ} (hQ : Q ≤ 2) (N : ℕ) :
    (stemConnectedGraph Q N).IsTopologicallyPlanar := by
  rw [isTopologicallyPlanar_iff_isKuratowskiPlanar]
  refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
  · have hle := card_le_of_isTopologicalMinor_stemConnectedGraph
      three_le_ncard_neighborSet_completeGraph_fin5 hQ h5
    rw [Nat.card_fin] at hle
    omega
  · have hle := card_le_of_isTopologicalMinor_stemConnectedGraph
      three_le_ncard_neighborSet_completeBipartiteGraph_fin3 hQ h33
    have hcard6 : Nat.card (Fin 3 ⊕ Fin 3) = 6 := by simp
    rw [hcard6] at hle
    omega

/-- For $Q \ge 3$ and $N \ge 6$, the $Q$-stem-connected BD-RIS graph on $N$ elements contains a
subgraph copy of $K_{3,3}$ formed by the first three central elements `{0, 1, 2}` and the next three
elements `{3, 4, 5}`, and is therefore not topologically planar. -/
theorem not_isTopologicallyPlanar_stemConnectedGraph_of_three_le {Q N : ℕ}
    (hQ : 3 ≤ Q) (hN : 6 ≤ N) :
    ¬ (stemConnectedGraph Q N).IsTopologicallyPlanar := by
  intro hP
  let φ : Fin 3 ⊕ Fin 3 → Fin N
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨j.val + 3, by omega⟩
  have hφ_inj : Injective φ := by
    rintro (i₁ | j₁) (i₂ | j₂) hEq
    · have hval := congrArg Fin.val hEq
      exact congrArg Sum.inl (Fin.ext hval)
    · have hval := congrArg Fin.val hEq
      dsimp [φ] at hval
      omega
    · have hval := congrArg Fin.val hEq
      dsimp [φ] at hval
      omega
    · have hval := congrArg Fin.val hEq
      dsimp [φ] at hval
      exact congrArg Sum.inr (Fin.ext (by omega))
  let emb : Copy (completeBipartiteGraph (Fin 3) (Fin 3)) (stemConnectedGraph Q N) :=
    { toHom :=
        { toFun := φ
          map_rel' := by
            rintro (i₁ | j₁) (i₂ | j₂) hadj
            · simp at hadj
            · rw [stemConnectedGraph_adj]
              refine ⟨hφ_inj.ne Sum.inl_ne_inr, Or.inl ?_⟩
              dsimp [φ]; omega
            · rw [stemConnectedGraph_adj]
              refine ⟨hφ_inj.ne Sum.inr_ne_inl, Or.inr ?_⟩
              dsimp [φ]; omega
            · simp at hadj }
      injective' := hφ_inj }
  exact not_isTopologicallyPlanar_completeBipartiteGraph_fin3 (emb.isTopologicallyPlanar hP)

/-- **Proposition 3**: a $Q$-stem-connected BD-RIS architecture is
planar-connected if and only if $Q \le 2$. -/
theorem isPlanarConnectedFamily_stemConnectedGraph_iff (Q : ℕ) :
    IsPlanarConnectedFamily (stemConnectedGraph Q) ↔ Q ≤ 2 := by
  refine ⟨fun h ↦ ?_, fun h N ↦ isTopologicallyPlanar_stemConnectedGraph_of_le_two h N⟩
  by_contra hlt
  push Not at hlt
  exact not_isTopologicallyPlanar_stemConnectedGraph_of_three_le hlt le_rfl (h 6)

end StemConnected

end Papers.arxiv_2601_03831
