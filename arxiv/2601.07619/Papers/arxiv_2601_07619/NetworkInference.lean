module
/- Source paper attribution (adapted work):
   Adapted from Luisa Estrada, Sasha Glendinning, Andrew Nugent
   (https://arxiv.org/abs/2601.07619); copyright (c) 2026 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md. -/
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2601_07619.BinaryModelsAndInfluence
/-!
# Network Inference via Cascades, Active Learning, and the Windmill Algorithm
Formalization of Section 3.5 and Table 2 of Estrada, Glendinning, and Nugent (`arXiv:2601.07619`,
`Manuscript.tex`, lines 637–674):
1. Cascade network inference optimization (Eq. (34)):
   `IsPropagationTree`, `treeLogLikelihood`, `cascadeTreeScore`, `cascadeLogLikelihood`,
   `exists_max_cascadeLogLikelihood`, and `cascadeLogLikelihood_finThree_witness`.
2. Active learning of general loopless digraphs (Table 2, Row 1): `ActiveQueryTree`,
   `learnGeneralDigraph_eq`, `learnGeneralObsCount_le` (`2 * N ^ 2`), `learnGeneralIntCount_le`
   (`2 * N ^ 3`), `learnGeneralDigraph_finThree_witness`, and
   `majorityUpdate_diagDigraph_one_eq_bot`.
3. Windmill algorithm, odd/even clique identification, and erratum disproof (Table 2, Rows 2–3):
   even-clique `windmillLabel` / `windmillProtocol` (with universal budget bounds), odd-clique
   `oddClique_balanced_split` / `oddCliqueProtocol` (with full loopless-digraph and simple-graph
   characterizations `oddCliqueProtocol_eq_true_iff`, `oddCliqueProtocol_toDigraph_eq_true_iff` and
   universal budget bounds), and counterexample `complCycle6` (`K_6 \setminus C_6`).
## Main declarations
- `Papers.arxiv_2601_07619.digraphArcFinset`, `Papers.arxiv_2601_07619.IsPropagationTree`,
  `Papers.arxiv_2601_07619.treeLogLikelihood`, `Papers.arxiv_2601_07619.cascadeTreeScore`,
  `Papers.arxiv_2601_07619.cascadeLogLikelihood`,
  `Papers.arxiv_2601_07619.exists_max_cascadeLogLikelihood`,
  `Papers.arxiv_2601_07619.cascadeLogLikelihood_finThree_witness`
- `Papers.arxiv_2601_07619.ActiveQueryTree`, `Papers.arxiv_2601_07619.learnGeneralProtocol`,
  `Papers.arxiv_2601_07619.learnGeneralDigraph`, `Papers.arxiv_2601_07619.learnGeneralObsCount`,
  `Papers.arxiv_2601_07619.learnGeneralIntCount`,
  `Papers.arxiv_2601_07619.learnGeneralDigraph_eq`,
  `Papers.arxiv_2601_07619.learnGeneralObsCount_le`,
  `Papers.arxiv_2601_07619.learnGeneralIntCount_le`,
  `Papers.arxiv_2601_07619.exampleAsymmDigraph`,
  `Papers.arxiv_2601_07619.learnGeneralDigraph_finThree_witness`,
  `Papers.arxiv_2601_07619.majorityUpdate_diagDigraph_one_eq_bot`
- `Papers.arxiv_2601_07619.windmillLabel`,
  `Papers.arxiv_2601_07619.windmill_complete_graph_flips`,
  `Papers.arxiv_2601_07619.windmillProtocol`,
  `Papers.arxiv_2601_07619.windmillProtocol_obsCount_le`,
  `Papers.arxiv_2601_07619.windmillProtocol_intCount_le`,
  `Papers.arxiv_2601_07619.windmillProtocol_top_eq_true`,
  `Papers.arxiv_2601_07619.windmillProtocol_top_obsCount`,
  `Papers.arxiv_2601_07619.windmillProtocol_top_intCount_le`,
  `Papers.arxiv_2601_07619.windmill_detects_missing_edge`,
  `Papers.arxiv_2601_07619.windmillProtocol_deleteEdge_eq_false`
- `Papers.arxiv_2601_07619.oddClique_balanced_split`,
  `Papers.arxiv_2601_07619.oddWindmillLabel`,
  `Papers.arxiv_2601_07619.oddCliqueProtocol`,
  `Papers.arxiv_2601_07619.oddCliqueProtocol_obsCount_le`,
  `Papers.arxiv_2601_07619.oddCliqueProtocol_intCount_le`,
  `Papers.arxiv_2601_07619.oddCliqueProtocol_eq_true_iff`,
  `Papers.arxiv_2601_07619.oddCliqueProtocol_toDigraph_eq_true_iff`,
  `Papers.arxiv_2601_07619.oddCliqueProtocol_top_eq_true`,
  `Papers.arxiv_2601_07619.oddCliqueProtocol_top_obsCount`,
  `Papers.arxiv_2601_07619.oddCliqueProtocol_top_intCount_le`,
  `Papers.arxiv_2601_07619.oddCliqueProtocol_deleteEdge_eq_false`
- `Papers.arxiv_2601_07619.complCycle6`, `Papers.arxiv_2601_07619.complCycle6_ne_top`,
  `Papers.arxiv_2601_07619.complCycle6_passes_windmill`,
  `Papers.arxiv_2601_07619.windmillProtocol_complCycle6_eq_true`
## Source correspondence
- `Manuscript.tex` (Section 3.5,
  lines 637–674): Eq. (34) (`cascadeLogLikelihood`,
  `exists_max_cascadeLogLikelihood`), Table 2 Row 1 (`learnGeneralDigraph_eq`,
  `learnGeneralObsCount_le`, `learnGeneralIntCount_le`), Table 2 Row 2
  (`oddClique_balanced_split`, `oddCliqueProtocol`, `oddCliqueProtocol_eq_true_iff`,
  `oddCliqueProtocol_obsCount_le`, `oddCliqueProtocol_intCount_le`), and Table 2 Row 3 /
  lines 664–671 (`windmillLabel`, `windmillProtocol`, `windmillProtocol_obsCount_le`,
  `windmillProtocol_intCount_le`, `windmill_detects_missing_edge`).
## Formalization Notes
In `Manuscript.tex` line 664: "Only cliques can complete a full
rotation without running into any inconsistencies [Chistikov–Estrada–Paterson–Turrini 2024]."
On `N = 6` (`k = 3`), the
triangular prism `complCycle6` (`K_6 \setminus C_6`) is not a clique (`complCycle6_ne_top`), yet
every vertex flips under `majorityUpdate` for all 6 rotations of `windmillLabel 3`
(`complCycle6_passes_windmill`, `windmillProtocol_complCycle6_eq_true`). The positive guarantee
holds for distinguishing `K_{2k}` from any 1-missing-edge graph `K_{2k} \setminus \{s(u, v)\}`
(`windmill_detects_missing_edge`, `windmillProtocol_deleteEdge_eq_false`).
-/
public section
namespace Papers.arxiv_2601_07619
open Finset Function Relation
/-- Decidability of adjacency in `G.toDigraph` inherited from `G : SimpleGraph V`. -/
scoped instance instDecidableRelToDigraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel G.toDigraph.Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u v) (SimpleGraph.toDigraph_adj G u v).symm
/-! ### 1. Cascade Network Inference Optimization (lines 644–650) -/
section CascadeInference

/-- The finite set of directed arcs `(u, v)` of a finite digraph `D`. -/
@[expose] noncomputable def digraphArcFinset {V : Type*} [Fintype V]
    (D : Digraph V) : Finset (V × V) := by
  classical exact Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2
lemma digraphArcFinset_def {V : Type*} [Fintype V] (D : Digraph V) : digraphArcFinset D =
    @Finset.filter (V × V) (fun p ↦ D.Adj p.1 p.2) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_digraphArcFinset_iff {V : Type*} [Fintype V] {D : Digraph V}
    {p : V × V} : p ∈ digraphArcFinset D ↔ D.Adj p.1 p.2 := by
  classical simp [digraphArcFinset_def]
@[simp] theorem digraphArcFinset_bot {V : Type*} [Fintype V] :
    digraphArcFinset (⊥ : Digraph V) = ∅ := by ext p; simp
theorem card_digraphArcFinset {V : Type*} [Fintype V] (D : Digraph V) :
    (digraphArcFinset D).card = D.arcCount := by
  classical rw [Digraph.arcCount_eq_card_filter, digraphArcFinset_def]
theorem digraphArcFinset_mono {V : Type*} [Fintype V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    digraphArcFinset D₁ ⊆ digraphArcFinset D₂ :=
  fun _ hp ↦ mem_digraphArcFinset_iff.mpr (h (mem_digraphArcFinset_iff.mp hp))

/-- A spanning subdigraph `T ≤ G` is a valid **propagation tree** (rooted propagation forest) for
cascade `c : V → WithTop ℕ` if `T` is acyclic, every vertex has at most one in-neighbor, and
every arc `u → v` connects reached vertices with `c u < c v` and `c v ≠ ⊤`. -/
@[expose] def IsPropagationTree {V : Type*} (G : Digraph V) (c : V → WithTop ℕ)
    (T : Digraph V) : Prop :=
  T ≤ G ∧ T.IsAcyclic ∧ (∀ v : V, (T.inNeighborSet v).Subsingleton) ∧
    ∀ ⦃u v : V⦄, T.Adj u v → c u < c v ∧ c v ≠ ⊤
lemma isPropagationTree_def {V : Type*} (G : Digraph V) (c : V → WithTop ℕ) (T : Digraph V) :
    IsPropagationTree G c T = (T ≤ G ∧ T.IsAcyclic ∧ (∀ v : V, (T.inNeighborSet v).Subsingleton) ∧
      ∀ ⦃u v : V⦄, T.Adj u v → c u < c v ∧ c v ≠ ⊤) := rfl
@[grind =] theorem isPropagationTree_iff {V : Type*} {G : Digraph V} {c : V → WithTop ℕ}
    {T : Digraph V} : IsPropagationTree G c T ↔ T ≤ G ∧ T.IsAcyclic ∧
      (∀ v : V, (T.inNeighborSet v).Subsingleton) ∧
      ∀ ⦃u v : V⦄, T.Adj u v → c u < c v ∧ c v ≠ ⊤ := .rfl
@[simp] theorem isPropagationTree_bot {V : Type*} (G : Digraph V) (c : V → WithTop ℕ) :
    IsPropagationTree G c ⊥ :=
  ⟨bot_le, Digraph.isAcyclic_bot, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩
theorem IsPropagationTree.mono {V : Type*} {G₁ G₂ : Digraph V} {c : V → WithTop ℕ}
    {T : Digraph V} (hG : G₁ ≤ G₂) (hT : IsPropagationTree G₁ c T) :
    IsPropagationTree G₂ c T := ⟨hT.1.trans hG, hT.2⟩
theorem IsPropagationTree.inDegree_le_one {V : Type*} [Fintype V] {G : Digraph V}
    {c : V → WithTop ℕ} {T : Digraph V} (h : IsPropagationTree G c T) (v : V) :
    T.inDegree v ≤ 1 := by
  rw [Digraph.inDegree_def]
  exact (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun h₁ h₂ ↦ h.2.2.1 v h₁ h₂
/-- Every vertex achieving a globally minimal hitting time is a source of any propagation tree. -/
theorem IsPropagationTree.isSource_of_minimal {V : Type*} {G : Digraph V} {c : V → WithTop ℕ}
    {T : Digraph V} (h : IsPropagationTree G c T) {r : V} (hr : ∀ v : V, c r ≤ c v) :
    T.IsSource r := by
  rw [Digraph.isSource_iff]; exact fun u hur ↦ absurd (h.2.2.2 hur).1 (not_lt_of_ge (hr u))
/-- Hitting times are nondecreasing along directed paths in any propagation tree. -/
theorem IsPropagationTree.le_of_reflTransGen {V : Type*} {G : Digraph V} {c : V → WithTop ℕ}
    {T : Digraph V} (h : IsPropagationTree G c T) {u v : V} (huv : ReflTransGen T.Adj u v) :
    c u ≤ c v := by
  induction huv with | refl => exact le_rfl | tail _ hadj ih => exact ih.trans (h.2.2.2 hadj).1.le

private lemma propTree_reach_of_trail {V : Type*} {G : Digraph V} {c : V → WithTop ℕ}
    {T : Digraph V} (h : IsPropagationTree G c T) {prev x y : V} (hpx : T.Adj prev x)
    (p : T.toSimpleGraphInclusive.Walk x y) (htrail : p.IsTrail) (hnot : s(prev, x) ∉ p.edges) :
    ReflTransGen T.Adj x y := by
  induction p generalizing prev with
  | nil => exact .refl
  | @cons u v w huv p' ih =>
    have hnodup := htrail.edges_nodup; rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hfwd : T.Adj u v :=
      huv.2.elim id fun hrev ↦ (hnot.1 (by rw [h.2.2.1 _ hpx hrev, Sym2.eq_swap])).elim
    exact ReflTransGen.head hfwd (ih hfwd ⟨hnodup.2⟩ hnodup.1)

/-- The underlying inclusive simple graph of every propagation tree is acyclic. -/
theorem IsPropagationTree.isAcyclic_toSimpleGraphInclusive {V : Type*} {G : Digraph V}
    {c : V → WithTop ℕ} {T : Digraph V} (h : IsPropagationTree G c T) :
    T.toSimpleGraphInclusive.IsAcyclic := by
  intro v p hp; cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ w _ hvw p' =>
    have hnodup := hp.isTrail.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    rcases hvw.2 with hfwd | hrev
    · exact h.2.1 v (TransGen.head' hfwd (propTree_reach_of_trail h hfwd p' ⟨hnodup.2⟩ hnodup.1))
    · exact h.2.1 w (TransGen.head' hrev (propTree_reach_of_trail h hrev p'.reverse
        ⟨by rw [SimpleGraph.Walk.edges_reverse]; exact List.nodup_reverse.mpr hnodup.2⟩
        (by rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]; exact hnodup.1)))

/-- Total log-likelihood improvement `∑ (u, v) ∈ E_T, w u v` of a propagation tree `T`. -/
@[expose] noncomputable def treeLogLikelihood {V : Type*} [Fintype V] (w : V → V → ℝ)
    (T : Digraph V) : ℝ := ∑ p ∈ digraphArcFinset T, w p.1 p.2
lemma treeLogLikelihood_def {V : Type*} [Fintype V] (w : V → V → ℝ) (T : Digraph V) :
    treeLogLikelihood w T = ∑ p ∈ digraphArcFinset T, w p.1 p.2 := rfl
@[simp] theorem treeLogLikelihood_bot {V : Type*} [Fintype V] (w : V → V → ℝ) :
    treeLogLikelihood w ⊥ = 0 := by simp [treeLogLikelihood_def]
/-- Finite set `\mathcal{T}_c(G)` of all valid propagation trees in `G` for cascade `c`. -/
@[expose] noncomputable def propagationTreeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (c : V → WithTop ℕ) : Finset (Digraph V) := by
  classical exact Finset.univ.filter fun T : Digraph V ↦ IsPropagationTree G c T
lemma propagationTreeFinset_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (c : V → WithTop ℕ) : propagationTreeFinset G c =
      @Finset.filter (Digraph V) (fun T ↦ IsPropagationTree G c T)
        (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_propagationTreeFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {c : V → WithTop ℕ} {T : Digraph V} :
    T ∈ propagationTreeFinset G c ↔ IsPropagationTree G c T := by
  classical simp [propagationTreeFinset_def]
theorem propagationTreeFinset_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (c : V → WithTop ℕ) : (propagationTreeFinset G c).Nonempty :=
  ⟨⊥, mem_propagationTreeFinset_iff.mpr (isPropagationTree_bot G c)⟩
/-- Maximum log-likelihood `\max_{T ∈ \mathcal{T}_c(G)} ∑_{(i, j) ∈ E_T} w_{ij}` of `c` in `G`. -/
@[expose] noncomputable def cascadeTreeScore {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (G : Digraph V) (c : V → WithTop ℕ) : ℝ :=
  (propagationTreeFinset G c).sup' (propagationTreeFinset_nonempty G c) (treeLogLikelihood w)
lemma cascadeTreeScore_def {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (G : Digraph V) (c : V → WithTop ℕ) : cascadeTreeScore w G c =
      (propagationTreeFinset G c).sup' (propagationTreeFinset_nonempty G c)
        (treeLogLikelihood w) := rfl
theorem treeLogLikelihood_le_cascadeTreeScore {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) {G : Digraph V} {c : V → WithTop ℕ} {T : Digraph V}
    (hT : IsPropagationTree G c T) : treeLogLikelihood w T ≤ cascadeTreeScore w G c :=
  Finset.le_sup' (treeLogLikelihood w) (mem_propagationTreeFinset_iff.mpr hT)
theorem exists_treeLogLikelihood_eq_cascadeTreeScore {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (G : Digraph V) (c : V → WithTop ℕ) :
    ∃ T : Digraph V, IsPropagationTree G c T ∧ cascadeTreeScore w G c = treeLogLikelihood w T := by
  obtain ⟨T, hT, hmax⟩ := Finset.exists_mem_eq_sup' (propagationTreeFinset_nonempty G c)
    (treeLogLikelihood w)
  exact ⟨T, mem_propagationTreeFinset_iff.mp hT, hmax⟩
theorem cascadeTreeScore_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (G : Digraph V) (c : V → WithTop ℕ) : 0 ≤ cascadeTreeScore w G c := by
  simpa using treeLogLikelihood_le_cascadeTreeScore w (isPropagationTree_bot G c)
theorem cascadeTreeScore_mono {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) {G₁ G₂ : Digraph V} (h : G₁ ≤ G₂) (c : V → WithTop ℕ) :
    cascadeTreeScore w G₁ c ≤ cascadeTreeScore w G₂ c :=
  Finset.sup'_le _ _ fun _ hT ↦
    treeLogLikelihood_le_cascadeTreeScore w ((mem_propagationTreeFinset_iff.mp hT).mono h)
/-- Trace log-likelihood objective `F_C(G) = ∑_{c ∈ C} \max_{T ∈ \mathcal{T}_c(G)} ∑ w_{ij}`. -/
@[expose] noncomputable def cascadeLogLikelihood (N : ℕ) (w : Fin N → Fin N → ℝ)
    (C : List (Fin N → WithTop ℕ)) (G : Digraph (Fin N)) : ℝ :=
  (C.map (cascadeTreeScore w G)).sum
lemma cascadeLogLikelihood_def (N : ℕ) (w : Fin N → Fin N → ℝ)
    (C : List (Fin N → WithTop ℕ)) (G : Digraph (Fin N)) :
    cascadeLogLikelihood N w C G = (C.map (cascadeTreeScore w G)).sum := rfl
@[simp] theorem cascadeLogLikelihood_nil (N : ℕ) (w : Fin N → Fin N → ℝ) (G : Digraph (Fin N)) :
    cascadeLogLikelihood N w [] G = 0 := rfl
@[simp] theorem cascadeLogLikelihood_cons (N : ℕ) (w : Fin N → Fin N → ℝ)
    (c : Fin N → WithTop ℕ) (C : List (Fin N → WithTop ℕ)) (G : Digraph (Fin N)) :
    cascadeLogLikelihood N w (c :: C) G =
      cascadeTreeScore w G c + cascadeLogLikelihood N w C G := rfl
theorem cascadeLogLikelihood_nonneg (N : ℕ) (w : Fin N → Fin N → ℝ)
    (C : List (Fin N → WithTop ℕ)) (G : Digraph (Fin N)) :
    0 ≤ cascadeLogLikelihood N w C G := by
  induction C with
  | nil => simp
  | cons _ _ ih => exact add_nonneg (cascadeTreeScore_nonneg _ _ _) ih
theorem cascadeLogLikelihood_mono (N : ℕ) (w : Fin N → Fin N → ℝ)
    (C : List (Fin N → WithTop ℕ)) {G₁ G₂ : Digraph (Fin N)} (h : G₁ ≤ G₂) :
    cascadeLogLikelihood N w C G₁ ≤ cascadeLogLikelihood N w C G₂ := by
  induction C with | nil => simp | cons _ _ ih => exact add_le_add (cascadeTreeScore_mono _ h _) ih

/-- **Existence of an optimal cascade network**: there exists a digraph `G^* : Digraph (Fin N)` with
`G^*.arcCount ≤ k` maximizing `cascadeLogLikelihood N w C G`. -/
theorem exists_max_cascadeLogLikelihood (N k : ℕ) (w : Fin N → Fin N → ℝ)
    (C : List (Fin N → WithTop ℕ)) :
    ∃ Gstar : Digraph (Fin N), Gstar.arcCount ≤ k ∧
      ∀ G : Digraph (Fin N), G.arcCount ≤ k →
        cascadeLogLikelihood N w C G ≤ cascadeLogLikelihood N w C Gstar := by
  classical
  let feasible : Finset (Digraph (Fin N)) := Finset.univ.filter fun G : Digraph (Fin N) ↦
    G.arcCount ≤ k
  obtain ⟨Gstar, hGstar, hmax⟩ := Finset.exists_max_image feasible (cascadeLogLikelihood N w C)
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  exact ⟨Gstar, (Finset.mem_filter.mp hGstar).2,
    fun G hG ↦ hmax G (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩)⟩

/-- Intended-domain witness for `cascadeLogLikelihood` maximization on `Fin 3`. -/
theorem cascadeLogLikelihood_finThree_witness :
    let w : Fin 3 → Fin 3 → ℝ := fun u v ↦
      if u = 0 ∧ v = 1 then 2 else if u = 1 ∧ v = 2 then 3 else if u = 0 ∧ v = 2 then 1 else 0
    let c : Fin 3 → WithTop ℕ := ![0, 1, 2]
    let P : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
    P.arcCount = 2 ∧ cascadeLogLikelihood 3 w [c] P = 5 ∧ cascadeLogLikelihood 3 w [c] ⊥ = 0 ∧
      ∀ G : Digraph (Fin 3), G.arcCount ≤ 2 →
        cascadeLogLikelihood 3 w [c] G ≤ cascadeLogLikelihood 3 w [c] P := by
  intro w c P
  have hw_nn : ∀ u v, 0 ≤ w u v := fun u v ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hP_arc : P.arcCount = 2 := by
    rw [Digraph.arcCount_eq_card_filter, show Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦
      P.Adj p.1 p.2) = {(0, 1), (1, 2)} by ext ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [P]]
    decide
  have hP_tree : IsPropagationTree P c P := by
    refine ⟨le_rfl, fun v hv ↦ ?_, fun v u₁ hu₁ u₂ hu₂ ↦ by
        fin_cases v <;> fin_cases u₁ <;> fin_cases u₂ <;> simp_all [P],
      fun u v huv ↦ by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [c]⟩
    have hinc : ∀ x y : Fin 3, TransGen P.Adj x y → x.val < y.val := fun x y hxy ↦ by
      induction hxy with
      | single h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h ih => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih.trans (by decide)
    exact Nat.lt_irrefl v.val (hinc v v hv)
  have hP_ll : treeLogLikelihood w P = 5 := by
    rw [treeLogLikelihood_def, show digraphArcFinset P = {(0, 1), (1, 2)} by
      ext ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [P], Finset.sum_pair (by decide)]
    norm_num [w]
  have h_ub : ∀ G : Digraph (Fin 3), cascadeTreeScore w G c ≤ 5 := by
    intro G; obtain ⟨T, hT, hTeq⟩ := exists_treeLogLikelihood_eq_cascadeTreeScore w G c
    rw [hTeq, treeLogLikelihood_def]
    have hsub : digraphArcFinset T ⊆ {(0, 1), (0, 2), (1, 2)} := fun ⟨u, v⟩ hp ↦ by
      have hc := (hT.2.2.2 (mem_digraphArcFinset_iff.mp hp)).1
      fin_cases u <;> fin_cases v <;> simp [c] at hc ⊢
    by_cases h02 : (0, 2) ∈ digraphArcFinset T
    · have h12 : (1, 2) ∉ digraphArcFinset T := fun h12 ↦ absurd
        (hT.2.2.1 2 (mem_digraphArcFinset_iff.mp h02) (mem_digraphArcFinset_iff.mp h12)) (by decide)
      have hsub' : digraphArcFinset T ⊆ {(0, 1), (0, 2)} := fun p hp ↦ by
        rcases mem_insert.mp (hsub hp) with rfl | h
        · exact mem_insert.mpr (.inl rfl)
        · rcases mem_insert.mp h with rfl | h'
          · exact mem_insert_of_mem (mem_singleton.mpr rfl)
          · exact absurd ((mem_singleton.mp h') ▸ hp) h12
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun p _ _ ↦ hw_nn p.1 p.2).trans
        (by rw [Finset.sum_pair (by decide)]; norm_num [w])
    · have hsub' : digraphArcFinset T ⊆ {(0, 1), (1, 2)} := fun p hp ↦ by
        rcases mem_insert.mp (hsub hp) with rfl | h
        · exact mem_insert.mpr (.inl rfl)
        · rcases mem_insert.mp h with h' | h'
          · exact absurd (h' ▸ hp) h02
          · exact mem_insert_of_mem h'
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun p _ _ ↦ hw_nn p.1 p.2).trans
        (by rw [Finset.sum_pair (by decide)]; norm_num [w])
  have hP_score : cascadeLogLikelihood 3 w [c] P = 5 := by
    simp only [cascadeLogLikelihood_cons, cascadeLogLikelihood_nil, add_zero]
    exact le_antisymm (h_ub P) (hP_ll ▸ treeLogLikelihood_le_cascadeTreeScore w hP_tree)
  have hbot_score : cascadeLogLikelihood 3 w [c] ⊥ = 0 := by
    simp only [cascadeLogLikelihood_cons, cascadeLogLikelihood_nil, add_zero]
    apply le_antisymm _ (cascadeTreeScore_nonneg w ⊥ c)
    obtain ⟨T, hT, hTeq⟩ := exists_treeLogLikelihood_eq_cascadeTreeScore w ⊥ c
    rw [hTeq, le_bot_iff.mp hT.1, treeLogLikelihood_bot]
  exact ⟨hP_arc, hP_score, hbot_score, fun G _ ↦ by
    rw [hP_score]; simpa [cascadeLogLikelihood_cons, cascadeLogLikelihood_nil] using h_ub G⟩

end CascadeInference
/-! ### 2. Active Learning of General Loopless Digraphs -/
section ActiveLearning
/-- An adaptive active-learning query protocol over binary opinion oracles on `Fin N`, returning a
value of type `α`. -/
inductive ActiveQueryTree (N : ℕ) (α : Type*) where
  /-- Return `result` immediately with zero additional observations or interventions. -/
  | done (result : α)
  /-- Intervene to set network opinions to `input`, observe the updated profile, and continue via
  `cont`. -/
  | query (input : Fin N → Bool) (cont : (Fin N → Bool) → ActiveQueryTree N α)

namespace ActiveQueryTree
/-- Execute an `ActiveQueryTree` against `oracle`. -/
@[expose] def run {N : ℕ} {α : Type*} (o : (Fin N → Bool) → (Fin N → Bool)) :
    ActiveQueryTree N α → α
  | .done a => a | .query x k => (k (o x)).run o
/-- Exact number of opinion-update observations made along an execution against `oracle`. -/
@[expose] def obsCount {N : ℕ} {α : Type*} (o : (Fin N → Bool) → (Fin N → Bool)) :
    ActiveQueryTree N α → ℕ
  | .done _ => 0 | .query x k => 1 + (k (o x)).obsCount o
/-- Exact number of agent interventions made along an execution against `oracle` from `init`. -/
@[expose] def intCount {N : ℕ} {α : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (s : Fin N → Bool) : ActiveQueryTree N α → ℕ
  | .done _ => 0 | .query x k => hammingDist s x + (k (o x)).intCount o (o x)
/-- Network opinion state after executing an `ActiveQueryTree` against `oracle` from `init`. -/
@[expose] def finalState {N : ℕ} {α : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (s : Fin N → Bool) : ActiveQueryTree N α → (Fin N → Bool)
  | .done _ => s | .query x k => (k (o x)).finalState o (o x)
/-- Sequential composition of adaptive query protocols. -/
@[expose] def bind {N : ℕ} {α β : Type*} :
    ActiveQueryTree N α → (α → ActiveQueryTree N β) → ActiveQueryTree N β
  | .done a, f => f a | .query x k, f => .query x fun r ↦ (k r).bind f

@[simp] theorem run_done {N : ℕ} {α : Type*} (o : (Fin N → Bool) → (Fin N → Bool)) (a : α) :
    (ActiveQueryTree.done a : ActiveQueryTree N α).run o = a := rfl
@[simp] theorem run_query {N : ℕ} {α : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin N → Bool) (k : (Fin N → Bool) → ActiveQueryTree N α) :
    (ActiveQueryTree.query x k).run o = (k (o x)).run o := rfl
@[simp] theorem obsCount_done {N : ℕ} {α : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (a : α) : (ActiveQueryTree.done a : ActiveQueryTree N α).obsCount o = 0 := rfl
@[simp] theorem obsCount_query {N : ℕ} {α : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (x : Fin N → Bool) (k : (Fin N → Bool) → ActiveQueryTree N α) :
    (ActiveQueryTree.query x k).obsCount o = 1 + (k (o x)).obsCount o := rfl
@[simp] theorem intCount_done {N : ℕ} {α : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (s : Fin N → Bool) (a : α) :
    (ActiveQueryTree.done a : ActiveQueryTree N α).intCount o s = 0 := rfl
@[simp] theorem intCount_query {N : ℕ} {α : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (s x : Fin N → Bool) (k : (Fin N → Bool) → ActiveQueryTree N α) :
    (ActiveQueryTree.query x k).intCount o s = hammingDist s x + (k (o x)).intCount o (o x) := rfl
@[simp] theorem finalState_done {N : ℕ} {α : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (s : Fin N → Bool) (a : α) :
    (ActiveQueryTree.done a : ActiveQueryTree N α).finalState o s = s := rfl
@[simp] theorem finalState_query {N : ℕ} {α : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (s x : Fin N → Bool) (k : (Fin N → Bool) → ActiveQueryTree N α) :
    (ActiveQueryTree.query x k).finalState o s = (k (o x)).finalState o (o x) := rfl
@[simp] theorem bind_done {N : ℕ} {α β : Type*} (a : α) (f : α → ActiveQueryTree N β) :
    (ActiveQueryTree.done a).bind f = f a := rfl
@[simp] theorem bind_query {N : ℕ} {α β : Type*} (x : Fin N → Bool)
    (k : (Fin N → Bool) → ActiveQueryTree N α) (f : α → ActiveQueryTree N β) :
    (ActiveQueryTree.query x k).bind f = ActiveQueryTree.query x fun r ↦ (k r).bind f := rfl
@[simp] theorem run_bind {N : ℕ} {α β : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (t : ActiveQueryTree N α) (f : α → ActiveQueryTree N β) :
    (t.bind f).run o = (f (t.run o)).run o := by
  induction t with | done => rfl | query _ _ ih => simp [ih]
@[simp] theorem obsCount_bind {N : ℕ} {α β : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (t : ActiveQueryTree N α) (f : α → ActiveQueryTree N β) :
    (t.bind f).obsCount o = t.obsCount o + (f (t.run o)).obsCount o := by
  induction t with | done => simp | query _ _ ih => simp [ih, Nat.add_assoc]
@[simp] theorem intCount_bind {N : ℕ} {α β : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (s : Fin N → Bool) (t : ActiveQueryTree N α) (f : α → ActiveQueryTree N β) :
    (t.bind f).intCount o s = t.intCount o s + (f (t.run o)).intCount o (t.finalState o s) := by
  induction t generalizing s with | done => simp | query _ _ ih => simp [ih, Nat.add_assoc]
@[simp] theorem finalState_bind {N : ℕ} {α β : Type*} (o : (Fin N → Bool) → (Fin N → Bool))
    (s : Fin N → Bool) (t : ActiveQueryTree N α) (f : α → ActiveQueryTree N β) :
    (t.bind f).finalState o s = (f (t.run o)).finalState o (t.finalState o s) := by
  induction t generalizing s with | done => rfl | query _ _ ih => simp [ih]

/-- Universal intervention-vs-observation bound: `t.intCount oracle init ≤ N * t.obsCount oracle`.
-/
theorem intCount_le_card_mul_obsCount {N : ℕ} {α : Type*}
    (oracle : (Fin N → Bool) → (Fin N → Bool)) (init : Fin N → Bool)
    (t : ActiveQueryTree N α) : t.intCount oracle init ≤ N * t.obsCount oracle := by
  induction t generalizing init with
  | done _ => simp
  | query input _ ih =>
    have hdist : hammingDist init input ≤ N := by
      simpa using hammingDist_le_card_fintype (x := init) (y := input)
    have hsub := ih (oracle input) (oracle input)
    simp only [intCount_query, obsCount_query, Nat.mul_add, Nat.mul_one]; omega
end ActiveQueryTree

/-- Probe labeling for target vertex `i`: assigns `b` to `i` and `decide (j ∈ S)` to `j ≠ i`. -/
@[expose] def probeLabel {N : ℕ} (i : Fin N) (S : Finset (Fin N)) (b : Bool) (j : Fin N) : Bool :=
  if j = i then b else decide (j ∈ S)
lemma probeLabel_def {N : ℕ} (i : Fin N) (S : Finset (Fin N)) (b : Bool) (j : Fin N) :
    probeLabel i S b j = if j = i then b else decide (j ∈ S) := rfl
@[simp] theorem probeLabel_self {N : ℕ} (i : Fin N) (S : Finset (Fin N)) (b : Bool) :
    probeLabel i S b i = b := by simp [probeLabel_def]
@[simp] theorem probeLabel_of_ne {N : ℕ} {i j : Fin N} (h : j ≠ i) (S : Finset (Fin N))
    (b : Bool) : probeLabel i S b j = decide (j ∈ S) := by simp [probeLabel_def, h]

/-- Prefix finset `{j : Fin N | j.1 < r}` used to scan for a balanced split of influencers. -/
@[expose] def prefixFinset (N r : ℕ) : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.1 < r
lemma prefixFinset_def (N r : ℕ) :
    prefixFinset N r = Finset.univ.filter fun j : Fin N ↦ j.1 < r := rfl
@[simp, grind =] theorem mem_prefixFinset_iff {N r : ℕ} {j : Fin N} :
    j ∈ prefixFinset N r ↔ j.1 < r := by simp [prefixFinset_def]
@[simp] theorem prefixFinset_zero (N : ℕ) : prefixFinset N 0 = ∅ := by ext j; simp
@[simp] theorem prefixFinset_self (N : ℕ) : prefixFinset N N = Finset.univ := by
  ext j; simp [j.isLt]
theorem prefixFinset_mono {N : ℕ} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    prefixFinset N r₁ ⊆ prefixFinset N r₂ :=
  fun _ hj ↦ mem_prefixFinset_iff.mpr ((mem_prefixFinset_iff.mp hj).trans_le h)

private lemma card_inter_prefixFinset_succ_le {N : ℕ} (A : Finset (Fin N)) (r : ℕ) :
    (A ∩ prefixFinset N (r + 1)).card ≤ (A ∩ prefixFinset N r).card + 1 := by
  by_cases hr : r < N
  · have hsub : A ∩ prefixFinset N (r + 1) ⊆ insert ⟨r, hr⟩ (A ∩ prefixFinset N r) := by
      intro j hj; rcases mem_inter.mp hj with ⟨hjA, hjr⟩; rw [mem_prefixFinset_iff] at hjr
      by_cases heq : j.1 = r
      · exact mem_insert.mpr (.inl (Fin.ext heq))
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hjA, mem_prefixFinset_iff.mpr (by omega)⟩)
    exact (Finset.card_mono hsub).trans (Finset.card_insert_le _ _)
  · have heq : prefixFinset N (r + 1) = prefixFinset N r := by
      ext j; simp only [mem_prefixFinset_iff]; have := j.isLt; omega
    rw [heq]; omega

private lemma majorityUpdate_probeLabel_aux {N : ℕ} {G : Digraph (Fin N)} [DecidableRel G.Adj]
    (hloop : G.IsLoopless) (i : Fin N) (S : Finset (Fin N)) (b : Bool) :
    #{j : Fin N | G.Adj j i ∧ probeLabel i S b j = true} =
        ((Finset.univ.filter fun j : Fin N ↦ G.Adj j i) ∩ S).card ∧
      #{j : Fin N | G.Adj j i ∧ probeLabel i S b j = false} =
        ((Finset.univ.filter fun j : Fin N ↦ G.Adj j i) \ S).card := by
  constructor <;> (congr 1; ext j)
  · simp only [mem_filter, mem_inter, mem_univ, true_and]
    refine ⟨fun ⟨hji, hj⟩ ↦ ⟨hji, ?_⟩, fun ⟨hji, hjS⟩ ↦ ⟨hji, ?_⟩⟩
    · have hne : j ≠ i := fun h ↦ hloop i (h ▸ hji)
      rwa [probeLabel_of_ne hne, decide_eq_true_eq] at hj
    · have hne : j ≠ i := fun h ↦ hloop i (h ▸ hji)
      rw [probeLabel_of_ne hne, decide_eq_true_eq]; exact hjS
  · simp only [mem_filter, mem_sdiff, mem_univ, true_and]
    refine ⟨fun ⟨hji, hj⟩ ↦ ⟨hji, ?_⟩, fun ⟨hji, hjS⟩ ↦ ⟨hji, ?_⟩⟩
    · have hne : j ≠ i := fun h ↦ hloop i (h ▸ hji)
      rwa [probeLabel_of_ne hne, decide_eq_false_iff_not] at hj
    · have hne : j ≠ i := fun h ↦ hloop i (h ▸ hji)
      rw [probeLabel_of_ne hne, decide_eq_false_iff_not]; exact hjS

/-- Querying `probeLabel i S false` tests `|G_i| < 2 * |G_i ∩ S|`. -/
theorem majorityUpdate_probeLabel_false {N : ℕ} {G : Digraph (Fin N)} [DecidableRel G.Adj]
    (hloop : G.IsLoopless) (i : Fin N) (S : Finset (Fin N)) :
    majorityUpdate G (probeLabel i S false) i = true ↔
      (Finset.univ.filter fun j : Fin N ↦ G.Adj j i).card <
        2 * ((Finset.univ.filter fun j : Fin N ↦ G.Adj j i) ∩ S).card := by
  obtain ⟨hT, hF⟩ := majorityUpdate_probeLabel_aux hloop i S false
  have hsum := Finset.card_sdiff_add_card_inter (Finset.univ.filter fun j : Fin N ↦ G.Adj j i) S
  have hneF : #{j : Fin N | G.Adj j i ∧ probeLabel i S false j ≠ false} =
      ((Finset.univ.filter fun j : Fin N ↦ G.Adj j i) ∩ S).card := by
    simpa [Bool.ne_false_iff] using hT
  rw [majorityUpdate_def, probeLabel_self, hF, hneF]; split_ifs <;> simp <;> omega

/-- Querying `probeLabel i S true` tests `|G_i| ≤ 2 * |G_i ∩ S|`. -/
theorem majorityUpdate_probeLabel_true {N : ℕ} {G : Digraph (Fin N)} [DecidableRel G.Adj]
    (hloop : G.IsLoopless) (i : Fin N) (S : Finset (Fin N)) :
    majorityUpdate G (probeLabel i S true) i = true ↔
      (Finset.univ.filter fun j : Fin N ↦ G.Adj j i).card ≤
        2 * ((Finset.univ.filter fun j : Fin N ↦ G.Adj j i) ∩ S).card := by
  obtain ⟨hT, hF⟩ := majorityUpdate_probeLabel_aux hloop i S true
  have hsum := Finset.card_sdiff_add_card_inter (Finset.univ.filter fun j : Fin N ↦ G.Adj j i) S
  have hneT : #{j : Fin N | G.Adj j i ∧ probeLabel i S true j ≠ true} =
      ((Finset.univ.filter fun j : Fin N ↦ G.Adj j i) \ S).card := by
    simpa [Bool.not_eq_true] using hF
  rw [majorityUpdate_def, probeLabel_self, hT, hneT]; split_ifs <;> simp <;> omega

private lemma majorityUpdate_probeLabel_false_gi {N : ℕ} {G : Digraph (Fin N)}
    [DecidableRel G.Adj] (hloop : G.IsLoopless) {i : Fin N} {Gi : Finset (Fin N)}
    (hGi : Gi = Finset.univ.filter fun j : Fin N ↦ G.Adj j i) (S : Finset (Fin N)) :
    majorityUpdate G (probeLabel i S false) i = true ↔ Gi.card < 2 * (Gi ∩ S).card := by
  subst hGi; exact majorityUpdate_probeLabel_false hloop i S
private lemma majorityUpdate_probeLabel_true_gi {N : ℕ} {G : Digraph (Fin N)}
    [DecidableRel G.Adj] (hloop : G.IsLoopless) {i : Fin N} {Gi : Finset (Fin N)}
    (hGi : Gi = Finset.univ.filter fun j : Fin N ↦ G.Adj j i) (S : Finset (Fin N)) :
    majorityUpdate G (probeLabel i S true) i = true ↔ Gi.card ≤ 2 * (Gi ∩ S).card := by
  subst hGi; exact majorityUpdate_probeLabel_true hloop i S
private def findFirstSplitR (N : ℕ) (i : Fin N) : ℕ → ℕ → ActiveQueryTree N ℕ
  | r, 0 => .done r
  | r, fuel + 1 => .query (probeLabel i (prefixFinset N r) true) fun resp ↦
      if resp i then .done r else findFirstSplitR N i (r + 1) fuel
private lemma findFirstSplitR_obsCount_le (N : ℕ) (i : Fin N)
    (oracle : (Fin N → Bool) → (Fin N → Bool)) (r fuel : ℕ) :
    (findFirstSplitR N i r fuel).obsCount oracle ≤ fuel := by
  induction fuel generalizing r with
  | zero => simp [findFirstSplitR]
  | succ fuel ih =>
    simp only [findFirstSplitR, ActiveQueryTree.obsCount_query]
    split_ifs <;> [simp; exact (Nat.add_le_add_left (ih (r + 1)) 1).trans_eq (Nat.add_comm 1 fuel)]
private lemma findFirstSplitR_spec {N : ℕ} {G : Digraph (Fin N)} [DecidableRel G.Adj]
    (hloop : G.IsLoopless) (i : Fin N) {Gi : Finset (Fin N)}
    (hGi : Gi = Finset.univ.filter fun j : Fin N ↦ G.Adj j i) (r fuel : ℕ) (hpos : 0 < Gi.card)
    (hrN : r + fuel = N) (hr1 : 1 ≤ r) (hprev : 2 * (Gi ∩ prefixFinset N (r - 1)).card < Gi.card) :
    let rStar := (findFirstSplitR N i r fuel).run (majorityUpdate G)
    1 ≤ rStar ∧ rStar ≤ N ∧ 2 * (Gi ∩ prefixFinset N (rStar - 1)).card < Gi.card ∧
      Gi.card ≤ 2 * (Gi ∩ prefixFinset N rStar).card := by
  induction fuel generalizing r with
  | zero =>
    have r_eq : r = N := by omega
    subst r_eq; simp only [findFirstSplitR, ActiveQueryTree.run_done, prefixFinset_self, inter_univ]
    exact ⟨hr1, le_rfl, hprev, by omega⟩
  | succ fuel ih =>
    simp only [findFirstSplitR, ActiveQueryTree.run_query]
    by_cases hresp : majorityUpdate G (probeLabel i (prefixFinset N r) true) i = true
    · simp only [hresp, ↓reduceIte, ActiveQueryTree.run_done]
      rw [majorityUpdate_probeLabel_true_gi hloop hGi] at hresp; exact ⟨hr1, by omega, hprev, hresp⟩
    · rw [ite_eq_right hresp]; rw [majorityUpdate_probeLabel_true_gi hloop hGi] at hresp
      exact ih (r + 1) (by omega) (by omega) (by simpa using show 2 * _ < _ by omega)
private def findBalancedSplit (N : ℕ) (i : Fin N) :
    ActiveQueryTree N (Finset (Fin N) × Finset (Fin N)) :=
  (findFirstSplitR N i 1 (N - 1)).bind fun r ↦
    .query (probeLabel i (prefixFinset N r) false) fun resp ↦
      if resp i then .done (prefixFinset N r, prefixFinset N (r - 1))
      else .done (prefixFinset N r, prefixFinset N r)
private lemma findBalancedSplit_obsCount_le (N : ℕ) (i : Fin N)
    (oracle : (Fin N → Bool) → (Fin N → Bool)) :
    (findBalancedSplit N i).obsCount oracle ≤ (N - 1) + 1 := by
  simp only [findBalancedSplit, ActiveQueryTree.obsCount_bind, ActiveQueryTree.obsCount_query]
  have h1 := findFirstSplitR_obsCount_le N i oracle 1 (N - 1); split_ifs <;> simp <;> omega
private lemma findBalancedSplit_spec {N : ℕ} {G : Digraph (Fin N)} [DecidableRel G.Adj]
    (hloop : G.IsLoopless) (i : Fin N) {Gi : Finset (Fin N)}
    (hGi : Gi = Finset.univ.filter fun j : Fin N ↦ G.Adj j i) (hpos : 0 < Gi.card) :
    let p := (findBalancedSplit N i).run (majorityUpdate G)
    p.2 ⊆ p.1 ∧ Gi.card ≤ 2 * (Gi ∩ p.1).card ∧ 2 * (Gi ∩ p.1).card ≤ Gi.card + 1 ∧
      Gi.card ≤ 2 * (Gi ∩ p.2).card + 1 ∧ 2 * (Gi ∩ p.2).card ≤ Gi.card := by
  have hN1 : 1 ≤ N := i.pos
  obtain ⟨hr1, _, hprev, hge⟩ :=
    findFirstSplitR_spec hloop i hGi 1 (N - 1) hpos (by omega) le_rfl (by simpa using hpos)
  let rStar := (findFirstSplitR N i 1 (N - 1)).run (majorityUpdate G)
  have hstep : (Gi ∩ prefixFinset N rStar).card ≤ (Gi ∩ prefixFinset N (rStar - 1)).card + 1 := by
    have h0 := card_inter_prefixFinset_succ_le Gi (rStar - 1)
    rwa [show rStar - 1 + 1 = rStar by omega] at h0
  simp only [findBalancedSplit, ActiveQueryTree.run_bind, ActiveQueryTree.run_query]
  change (if majorityUpdate G (probeLabel i (prefixFinset N rStar) false) i = true then
      ActiveQueryTree.done (prefixFinset N rStar, prefixFinset N (rStar - 1))
    else ActiveQueryTree.done (prefixFinset N rStar, prefixFinset N rStar)).run
      (majorityUpdate G) |> fun p ↦ _
  by_cases hresp : majorityUpdate G (probeLabel i (prefixFinset N rStar) false) i = true
  · rw [ite_eq_left hresp]; simp only [ActiveQueryTree.run_done]
    rw [majorityUpdate_probeLabel_false_gi hloop hGi] at hresp
    dsimp only [rStar] at *; refine ⟨prefixFinset_mono (by omega), ?_, ?_, ?_, ?_⟩ <;> omega
  · rw [ite_eq_right hresp]; simp only [ActiveQueryTree.run_done]
    rw [majorityUpdate_probeLabel_false_gi hloop hGi] at hresp
    dsimp only [rStar] at *; refine ⟨Subset.rfl, ?_, ?_, ?_, ?_⟩ <;> omega
private def collectNeighborsAux (N : ℕ) (i : Fin N) (S_hi S_lo : Finset (Fin N)) :
    (m : ℕ) → m ≤ N → ActiveQueryTree N (Finset (Fin N))
  | 0, _ => .done ∅
  | m + 1, hm =>
    (collectNeighborsAux N i S_hi S_lo m (Nat.le_of_succ_le hm)).bind fun acc ↦
      let j : Fin N := ⟨m, hm⟩
      if j = i then .done acc
      else if j ∈ S_hi then
        .query (probeLabel i (S_hi.erase j) true) fun resp ↦
          .done (if !(resp i) then insert j acc else acc)
      else .query (probeLabel i (insert j S_lo) false) fun resp ↦
          .done (if resp i then insert j acc else acc)
private lemma collectNeighborsAux_obsCount_le (N : ℕ) (i : Fin N) (S_hi S_lo : Finset (Fin N))
    (oracle : (Fin N → Bool) → (Fin N → Bool)) (m : ℕ) (hm : m ≤ N) :
    (collectNeighborsAux N i S_hi S_lo m hm).obsCount oracle ≤
      m - if i.1 < m then 1 else 0 := by
  induction m with
  | zero => simp [collectNeighborsAux]
  | succ m ih =>
    simp only [collectNeighborsAux, ActiveQueryTree.obsCount_bind]
    have ih' := ih (Nat.le_of_succ_le hm)
    by_cases hji : (⟨m, hm⟩ : Fin N) = i
    · have him : i.1 = m := congrArg Fin.val hji.symm
      simp only [hji, ↓reduceIte, ActiveQueryTree.obsCount_done, add_zero]; split_ifs <;> omega
    · have him : i.1 ≠ m := fun h ↦ hji (Fin.ext h.symm)
      simp only [hji, ↓reduceIte]; split_ifs <;> simp <;> split_ifs at ih' <;> omega
private lemma probe_member_in_hi_iff {N : ℕ} {G : Digraph (Fin N)} [DecidableRel G.Adj]
    (hloop : G.IsLoopless) {i j : Fin N} {Gi S_hi : Finset (Fin N)}
    (hGi : Gi = Finset.univ.filter fun x : Fin N ↦ G.Adj x i) (hjS : j ∈ S_hi)
    (hhi1 : Gi.card ≤ 2 * (Gi ∩ S_hi).card) (hhi2 : 2 * (Gi ∩ S_hi).card ≤ Gi.card + 1) :
    (!(majorityUpdate G (probeLabel i (S_hi.erase j) true) i)) = true ↔ G.Adj j i := by
  have hinter : Gi ∩ S_hi.erase j = (Gi ∩ S_hi).erase j := by ext x; simp [and_left_comm]
  by_cases hmu : majorityUpdate G (probeLabel i (S_hi.erase j) true) i = true
  · have hle := (majorityUpdate_probeLabel_true_gi hloop hGi (S_hi.erase j)).mp hmu
    rw [hinter] at hle
    have hnot : ¬ G.Adj j i := fun hGji ↦ by
      have hjmem : j ∈ Gi ∩ S_hi := mem_inter.mpr ⟨hGi ▸ mem_filter.mpr ⟨mem_univ j, hGji⟩, hjS⟩
      have hc := Finset.card_erase_add_one hjmem; omega
    simp [hmu, hnot]
  · have hlt : (Gi ∩ S_hi.erase j).card * 2 < Gi.card := by
      have := mt (majorityUpdate_probeLabel_true_gi hloop hGi (S_hi.erase j)).mpr hmu; omega
    rw [hinter] at hlt
    have hGji : G.Adj j i := by_contra fun hn ↦ by
      rw [Finset.erase_eq_of_notMem (a := j) (s := Gi ∩ S_hi) fun h ↦
        hn (mem_filter.mp (show j ∈ Finset.univ.filter fun x ↦ G.Adj x i from
          hGi ▸ (mem_inter.mp h).1)).2] at hlt; omega
    simp [Bool.eq_false_iff.mpr hmu, hGji]

private lemma probe_member_not_hi_iff {N : ℕ} {G : Digraph (Fin N)} [DecidableRel G.Adj]
    (hloop : G.IsLoopless) {i j : Fin N} {Gi S_lo : Finset (Fin N)}
    (hGi : Gi = Finset.univ.filter fun x : Fin N ↦ G.Adj x i) (hjSlo : j ∉ S_lo)
    (hlo1 : Gi.card ≤ 2 * (Gi ∩ S_lo).card + 1) (hlo2 : 2 * (Gi ∩ S_lo).card ≤ Gi.card) :
    majorityUpdate G (probeLabel i (insert j S_lo) false) i = true ↔ G.Adj j i := by
  rw [majorityUpdate_probeLabel_false_gi hloop hGi]
  by_cases hGji : G.Adj j i
  · have hinter : Gi ∩ insert j S_lo = insert j (Gi ∩ S_lo) := by
      ext x; simp only [hGi, mem_inter, mem_insert, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hxG, hx⟩ ↦ hx.elim .inl fun h ↦ .inr ⟨hxG, h⟩,
        fun h ↦ h.elim (fun h' ↦ ⟨h' ▸ hGji, .inl h'⟩) fun ⟨hxG, h'⟩ ↦ ⟨hxG, .inr h'⟩⟩
    rw [hinter, Finset.card_insert_of_notMem fun h ↦ hjSlo (mem_inter.mp h).2]
    simp only [hGji, iff_true]; omega
  · have hinter : Gi ∩ insert j S_lo = Gi ∩ S_lo := by
      ext x; simp only [hGi, mem_inter, mem_insert, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hxG, hx⟩ ↦ ⟨hxG, hx.resolve_left fun h ↦ hGji (h ▸ hxG)⟩,
        fun ⟨hxG, hx⟩ ↦ ⟨hxG, .inr hx⟩⟩
    rw [hinter]; simp only [hGji, iff_false]; omega

private lemma collectNeighborsAux_spec {N : ℕ} {G : Digraph (Fin N)} [DecidableRel G.Adj]
    (hloop : G.IsLoopless) (i : Fin N) {Gi S_hi S_lo : Finset (Fin N)}
    (hGi : Gi = Finset.univ.filter fun j : Fin N ↦ G.Adj j i) (hsub : S_lo ⊆ S_hi)
    (hhi1 : Gi.card ≤ 2 * (Gi ∩ S_hi).card) (hhi2 : 2 * (Gi ∩ S_hi).card ≤ Gi.card + 1)
    (hlo1 : Gi.card ≤ 2 * (Gi ∩ S_lo).card + 1) (hlo2 : 2 * (Gi ∩ S_lo).card ≤ Gi.card)
    (m : ℕ) (hm : m ≤ N) :
    (collectNeighborsAux N i S_hi S_lo m hm).run (majorityUpdate G) =
      (Finset.univ.filter fun j : Fin N ↦ G.Adj j i ∧ j.1 < m) := by
  induction m with
  | zero => simp [collectNeighborsAux]
  | succ m ih =>
    simp only [collectNeighborsAux, ActiveQueryTree.run_bind]; rw [ih (Nat.le_of_succ_le hm)]
    set j : Fin N := ⟨m, hm⟩
    let acc0 := Finset.univ.filter fun x : Fin N ↦ G.Adj x i ∧ x.1 < m
    have hj_step :
        (if j = i then ActiveQueryTree.done acc0
        else if j ∈ S_hi then ActiveQueryTree.query (probeLabel i (S_hi.erase j) true) fun resp ↦
            ActiveQueryTree.done (if !(resp i) then insert j acc0 else acc0)
        else ActiveQueryTree.query (probeLabel i (insert j S_lo) false) fun resp ↦
            ActiveQueryTree.done (if resp i then insert j acc0 else acc0)).run
          (majorityUpdate G) = if G.Adj j i then insert j acc0 else acc0 := by
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte, ActiveQueryTree.run_done, hloop i]
      · simp only [hji, ↓reduceIte]; by_cases hjS : j ∈ S_hi
        · simp only [hjS, ↓reduceIte, ActiveQueryTree.run_query, ActiveQueryTree.run_done]
          by_cases hGji : G.Adj j i <;>
            simp [probe_member_in_hi_iff hloop hGi hjS hhi1 hhi2, hGji]
        · simp only [hjS, ↓reduceIte, ActiveQueryTree.run_query, ActiveQueryTree.run_done]
          by_cases hGji : G.Adj j i <;>
            simp [probe_member_not_hi_iff hloop hGi (fun h ↦ hjS (hsub h)) hlo1 hlo2, hGji]
    rw [hj_step]; ext x; split_ifs with hGji
    · simp only [acc0, mem_insert, mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ ⟨hGji, Nat.lt_succ_self _⟩)
        fun ⟨hx, hxm⟩ ↦ ⟨hx, Nat.lt_succ_of_lt hxm⟩, fun ⟨hx, hxm⟩ ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hxm).elim (fun hlt ↦ .inr ⟨hx, hlt⟩) fun h ↦ .inl (Fin.ext h)⟩
    · simp only [acc0, mem_filter, mem_univ, true_and, and_congr_right_iff]
      intro hx; refine ⟨Nat.lt_succ_of_lt, fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).resolve_right
        fun heq ↦ hGji ?_⟩
      have hxj : x = j := Fin.ext heq; exact hxj ▸ hx

private def learnVertexProtocol (N : ℕ) (i : Fin N) : ActiveQueryTree N (Finset (Fin N)) :=
  .query (probeLabel i Finset.univ false) fun resp ↦
    if !(resp i) then .done ∅
    else (findBalancedSplit N i).bind fun p ↦ collectNeighborsAux N i p.1 p.2 N le_rfl

private lemma learnVertexProtocol_obsCount_le (N : ℕ) (i : Fin N)
    (oracle : (Fin N → Bool) → (Fin N → Bool)) :
    (learnVertexProtocol N i).obsCount oracle ≤ 2 * N := by
  have hN1 : 1 ≤ N := i.pos
  simp only [learnVertexProtocol, ActiveQueryTree.obsCount_query]; split_ifs
  · simp; omega
  · simp only [ActiveQueryTree.obsCount_bind]
    have h1 := findBalancedSplit_obsCount_le N i oracle
    have h2 := collectNeighborsAux_obsCount_le N i
      ((findBalancedSplit N i).run oracle).1 ((findBalancedSplit N i).run oracle).2
      oracle N le_rfl
    simp only [i.isLt, ↓reduceIte] at h2; omega

private lemma learnVertexProtocol_spec {N : ℕ} {G : Digraph (Fin N)} [DecidableRel G.Adj]
    (hloop : G.IsLoopless) (i : Fin N) :
    (learnVertexProtocol N i).run (majorityUpdate G) =
      Finset.univ.filter fun j : Fin N ↦ G.Adj j i := by
  set Gi := Finset.univ.filter fun j : Fin N ↦ G.Adj j i
  have hGi : Gi = Finset.univ.filter fun j : Fin N ↦ G.Adj j i := rfl
  simp only [learnVertexProtocol, ActiveQueryTree.run_query]
  by_cases hpos : Gi.card = 0
  · have hfalse : majorityUpdate G (probeLabel i Finset.univ false) i = false :=
      Bool.eq_false_iff.mpr fun h ↦ by
        rw [majorityUpdate_probeLabel_false_gi hloop hGi] at h; simp [hpos] at h
    simp only [hfalse, Bool.not_false, ↓reduceIte, ActiveQueryTree.run_done]
    exact (Finset.card_eq_zero.mp hpos).symm
  · have htrue : majorityUpdate G (probeLabel i Finset.univ false) i = true := by
      rw [majorityUpdate_probeLabel_false_gi hloop hGi]; simp; omega
    simp only [htrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ActiveQueryTree.run_bind]
    obtain ⟨hsub, hhi1, hhi2, hlo1, hlo2⟩ :=
      findBalancedSplit_spec hloop i hGi (Nat.pos_of_ne_zero hpos)
    rw [collectNeighborsAux_spec hloop i hGi hsub hhi1 hhi2 hlo1 hlo2 N le_rfl]; ext j; simp [Gi]

private def learnAllVerticesAux (N : ℕ) :
    (m : ℕ) → m ≤ N → ActiveQueryTree N (Fin N → Finset (Fin N))
  | 0, _ => .done (fun _ ↦ ∅)
  | m + 1, hm =>
    (learnAllVerticesAux N m (Nat.le_of_succ_le hm)).bind fun f ↦
      let i : Fin N := ⟨m, hm⟩
      (learnVertexProtocol N i).bind fun nbrs ↦ .done (fun k ↦ if k = i then nbrs else f k)

private lemma learnAllVerticesAux_obsCount_le (N : ℕ)
    (oracle : (Fin N → Bool) → (Fin N → Bool)) (m : ℕ) (hm : m ≤ N) :
    (learnAllVerticesAux N m hm).obsCount oracle ≤ m * (2 * N) := by
  induction m with
  | zero => simp [learnAllVerticesAux]
  | succ m ih =>
    simp only [learnAllVerticesAux, ActiveQueryTree.obsCount_bind, ActiveQueryTree.obsCount_done,
      add_zero]
    rw [Nat.succ_mul]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le hm))
      (learnVertexProtocol_obsCount_le N ⟨m, hm⟩ oracle)

private lemma learnAllVerticesAux_spec {N : ℕ} {G : Digraph (Fin N)} [DecidableRel G.Adj]
    (hloop : G.IsLoopless) (m : ℕ) (hm : m ≤ N) (k : Fin N) :
    ((learnAllVerticesAux N m hm).run (majorityUpdate G)) k =
      if k.1 < m then Finset.univ.filter fun j : Fin N ↦ G.Adj j k else ∅ := by
  induction m with
  | zero => simp [learnAllVerticesAux]
  | succ m ih =>
    simp only [learnAllVerticesAux, ActiveQueryTree.run_bind, ActiveQueryTree.run_done]
    by_cases hkm : k = ⟨m, hm⟩
    · subst hkm; simp only [↓reduceIte, Nat.lt_succ_self]; exact learnVertexProtocol_spec hloop _
    · have hkval : k.1 ≠ m := fun h ↦ hkm (Fin.ext h)
      simp only [hkm, ↓reduceIte, ih (Nat.le_of_succ_le hm)]
      by_cases hlt : k.1 < m
      · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
      · rw [ite_eq_right hlt, ite_eq_right (show ¬ k.1 < m + 1 by omega)]

/-- Full adaptive active-learning protocol reconstructing any loopless digraph on `Fin N`. -/
def learnGeneralProtocol (N : ℕ) : ActiveQueryTree N (Digraph (Fin N)) :=
  (learnAllVerticesAux N N le_rfl).bind fun nbrs ↦ .done ⟨fun j i ↦ j ∈ nbrs i⟩
/-- Digraph reconstructed by running `learnGeneralProtocol N` against `oracle`. -/
@[expose] def learnGeneralDigraph (N : ℕ)
    (oracle : (Fin N → Bool) → (Fin N → Bool)) : Digraph (Fin N) :=
  (learnGeneralProtocol N).run oracle
lemma learnGeneralDigraph_def (N : ℕ) (oracle : (Fin N → Bool) → (Fin N → Bool)) :
    learnGeneralDigraph N oracle = (learnGeneralProtocol N).run oracle := rfl
/-- Exact number of observations made by `learnGeneralProtocol N` against `oracle`. -/
@[expose] def learnGeneralObsCount (N : ℕ) (oracle : (Fin N → Bool) → (Fin N → Bool)) : ℕ :=
  (learnGeneralProtocol N).obsCount oracle
lemma learnGeneralObsCount_def (N : ℕ) (oracle : (Fin N → Bool) → (Fin N → Bool)) :
    learnGeneralObsCount N oracle = (learnGeneralProtocol N).obsCount oracle := rfl
/-- Exact number of interventions made by `learnGeneralProtocol N` against `oracle` from `init`. -/
@[expose] def learnGeneralIntCount (N : ℕ) (oracle : (Fin N → Bool) → (Fin N → Bool))
    (init : Fin N → Bool) : ℕ := (learnGeneralProtocol N).intCount oracle init
lemma learnGeneralIntCount_def (N : ℕ) (oracle : (Fin N → Bool) → (Fin N → Bool))
    (init : Fin N → Bool) :
    learnGeneralIntCount N oracle init = (learnGeneralProtocol N).intCount oracle init := rfl

/-- **Exact Active Learning of General Loopless Digraphs**: for any `N` and any loopless digraph
`G : Digraph (Fin N)`, `learnGeneralDigraph N (majorityUpdate G) = G`. -/
theorem learnGeneralDigraph_eq {N : ℕ} {G : Digraph (Fin N)} [DecidableRel G.Adj]
    (hloop : G.IsLoopless) : learnGeneralDigraph N (majorityUpdate G) = G := by
  ext j i; simp only [learnGeneralDigraph_def, learnGeneralProtocol, ActiveQueryTree.run_bind,
    ActiveQueryTree.run_done]
  rw [learnAllVerticesAux_spec hloop N le_rfl i, ite_eq_left i.isLt]; simp
/-- **Quadratic observation bound**: `learnGeneralObsCount N oracle ≤ 2 * N ^ 2`. -/
theorem learnGeneralObsCount_le (N : ℕ) (oracle : (Fin N → Bool) → (Fin N → Bool)) :
    learnGeneralObsCount N oracle ≤ 2 * N ^ 2 := by
  simp only [learnGeneralObsCount_def, learnGeneralProtocol, ActiveQueryTree.obsCount_bind,
    ActiveQueryTree.obsCount_done, add_zero]
  have hle := learnAllVerticesAux_obsCount_le N oracle N le_rfl; nlinarith
/-- **Cubic intervention bound**: `learnGeneralIntCount N oracle init ≤ 2 * N ^ 3`. -/
theorem learnGeneralIntCount_le (N : ℕ) (oracle : (Fin N → Bool) → (Fin N → Bool))
    (init : Fin N → Bool) : learnGeneralIntCount N oracle init ≤ 2 * N ^ 3 := by
  have h1 := ActiveQueryTree.intCount_le_card_mul_obsCount oracle init (learnGeneralProtocol N)
  have h2 := Nat.mul_le_mul_left N (learnGeneralObsCount_le N oracle)
  rw [learnGeneralIntCount_def]; exact h1.trans (h2.trans_eq (by ring))

/-- Concrete asymmetric loopless digraph on `Fin 3` (`0 → 1`, `0 → 2`, `1 → 2`). -/
@[expose] def exampleAsymmDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)
/-- Decidability of adjacency in `exampleAsymmDigraph`. -/
instance instDecidableRelExampleAsymmDigraphAdj : DecidableRel exampleAsymmDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)))
@[simp, grind =] theorem exampleAsymmDigraph_adj (u v : Fin 3) : exampleAsymmDigraph.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := .rfl

/-- Intended-domain witness for active learning on `Fin 3`: `exampleAsymmDigraph` is loopless,
asymmetric, and exactly reconstructed by `learnGeneralDigraph 3` within `O(N^2)`/`O(N^3)`. -/
theorem learnGeneralDigraph_finThree_witness :
    exampleAsymmDigraph.IsLoopless ∧ ¬ exampleAsymmDigraph.IsSymmetric ∧
      learnGeneralDigraph 3 (majorityUpdate exampleAsymmDigraph) = exampleAsymmDigraph ∧
      learnGeneralObsCount 3 (majorityUpdate exampleAsymmDigraph) ≤ 2 * 3 ^ 2 ∧
      learnGeneralIntCount 3 (majorityUpdate exampleAsymmDigraph) (fun _ ↦ false) ≤ 2 * 3 ^ 3 := by
  have hloop : exampleAsymmDigraph.IsLoopless := fun v h ↦ by fin_cases v <;> simp at h
  have hnsym : ¬ exampleAsymmDigraph.IsSymmetric := fun h ↦ by
    have h10 := h (show exampleAsymmDigraph.Adj 0 1 by simp); simp at h10
  exact ⟨hloop, hnsym, learnGeneralDigraph_eq hloop,
    learnGeneralObsCount_le 3 _, learnGeneralIntCount_le 3 _ _⟩

/-- Sharpness of `G.IsLoopless`: on `Fin 1`, `Digraph.diagDigraph (Fin 1)` and `⊥` induce the
identical `majorityUpdate` operator. -/
theorem majorityUpdate_diagDigraph_one_eq_bot :
    let D : Digraph (Fin 1) := Digraph.diagDigraph (Fin 1)
    let _ : DecidableRel D.Adj := fun u v ↦ inferInstanceAs (Decidable (u = v))
    majorityUpdate D = majorityUpdate (⊥ : Digraph (Fin 1)) := by
  intro D hdec; ext ℓ i; rw [Fin.eq_zero i, majorityUpdate_def, majorityUpdate_def]
  rw [show #{j : Fin 1 | D.Adj j 0 ∧ ℓ j ≠ ℓ 0} = 0 from Finset.card_eq_zero.mpr
      (Finset.filter_eq_empty_iff.mpr fun j _ h ↦
        h.2 ((by simpa [D, Digraph.diagDigraph_adj] using h.1 : j = 0) ▸ rfl)),
    show #{j : Fin 1 | (⊥ : Digraph (Fin 1)).Adj j 0 ∧ ℓ j ≠ ℓ 0} = 0 from
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ h.1)]
  simp only [Nat.not_lt_zero, ↓reduceIte]

end ActiveLearning

/-! ### 3. Windmill Algorithm, Clique Identification, and Erratum Disproof -/

section WindmillAndCliques

/-- Flip-equivariance of synchronous majority dynamics. -/
theorem majorityUpdate_not {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (ℓ : V → Bool) (v : V) :
    majorityUpdate G (fun x ↦ !(ℓ x)) v = !(majorityUpdate G ℓ v) := by
  rw [majorityUpdate_def, majorityUpdate_def]
  have h1 : #{j : V | G.Adj j v ∧ (!ℓ j) = !ℓ v} = #{j : V | G.Adj j v ∧ ℓ j = ℓ v} := by
    congr 1; ext j; cases ℓ j <;> cases ℓ v <;> simp
  have h2 : #{j : V | G.Adj j v ∧ (!ℓ j) ≠ !ℓ v} = #{j : V | G.Adj j v ∧ ℓ j ≠ ℓ v} := by
    congr 1; ext j; cases ℓ j <;> cases ℓ v <;> simp
  rw [h1, h2]; split_ifs <;> simp

private lemma majorityUpdate_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : Digraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (ℓ : V → Bool) (v : V) :
    majorityUpdate G₁ ℓ v = majorityUpdate G₂ ℓ v := by subst h; congr

private lemma card_cyclicArc {n m : ℕ} (hm : m ≤ n) (r : Fin n) :
    #{v : Fin n | (v - r).val < m} = m := by
  have hn : 0 < n := r.pos; let _ : NeZero n := ⟨hn.ne'⟩
  have h1 : #{v : Fin n | (v - r).val < m} = #{x : Fin n | x.val < m} :=
    Finset.card_bij (fun v _ ↦ v - r)
      (fun _ hv ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩))
      (fun _ _ _ _ h ↦ sub_left_injective h)
      (fun x hx ↦ ⟨x + r, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hx).2⟩,
        add_sub_cancel_right x r⟩)
  rw [h1]
  refine (Finset.card_bij (fun (x : Fin n) _ ↦ x.val)
    (fun _ hx ↦ mem_coe.mpr (mem_range.mpr (mem_filter.mp hx).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp (Finset.mem_coe.mp hk)).trans_le hm⟩,
      mem_filter.mpr ⟨mem_univ _, Finset.mem_range.mp (Finset.mem_coe.mp hk)⟩, rfl⟩)).trans
    (Finset.card_range m)

private lemma card_filter_top_adj {V : Type*} [Fintype V] [DecidableEq V] (ℓ : V → Bool) (v : V) :
    #{j : V | (⊤ : SimpleGraph V).toDigraph.Adj j v ∧ ℓ j = ℓ v} = #{j : V | ℓ j = ℓ v} - 1 ∧
      #{j : V | (⊤ : SimpleGraph V).toDigraph.Adj j v ∧ ℓ j ≠ ℓ v} = #{j : V | ℓ j ≠ ℓ v} := by
  constructor
  · have hset : (Finset.univ.filter fun j : V ↦
        (⊤ : SimpleGraph V).toDigraph.Adj j v ∧ ℓ j = ℓ v) =
        (Finset.univ.filter fun j : V ↦ ℓ j = ℓ v).erase v := by
      ext j; simp only [mem_filter, mem_erase, mem_univ, true_and, SimpleGraph.toDigraph_adj,
        SimpleGraph.top_adj]
    rw [hset, Finset.card_erase_of_mem (s := Finset.univ.filter fun j : V ↦ ℓ j = ℓ v)
      (mem_filter.mpr ⟨mem_univ v, rfl⟩)]
  · congr 1; ext j; simp only [mem_filter, mem_univ, true_and, SimpleGraph.toDigraph_adj,
      SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ h (heq ▸ rfl), h⟩⟩

/-- Cyclic 50/50 windmill labeling on `2 * k` agents: marks `{r, r + 1, ..., r + k - 1}` as
`true` and the opposite `k` elements as `false`. -/
@[expose] def windmillLabel (k : ℕ) (r v : Fin (2 * k)) : Bool := decide ((v - r).val < k)
lemma windmillLabel_def (k : ℕ) (r v : Fin (2 * k)) :
    windmillLabel k r v = decide ((v - r).val < k) := rfl
@[simp, grind =] theorem windmillLabel_eq_true_iff (k : ℕ) (r v : Fin (2 * k)) :
    windmillLabel k r v = true ↔ (v - r).val < k := by simp [windmillLabel_def]
@[simp, grind =] theorem windmillLabel_eq_false_iff (k : ℕ) (r v : Fin (2 * k)) :
    windmillLabel k r v = false ↔ k ≤ (v - r).val := by simp [windmillLabel_def]

theorem windmillLabel_add_half {k : ℕ} (hk : 0 < k) (r v : Fin (2 * k)) :
    windmillLabel k (r + ⟨k, by omega⟩) v = !(windmillLabel k r v) := by
  let _ : NeZero (2 * k) := ⟨by omega⟩; set x : Fin (2 * k) := v - r
  have hsub : v - (r + ⟨k, by omega⟩) = x - ⟨k, by omega⟩ := by simp [x, sub_add_eq_sub_sub]
  have hval : (x - ⟨k, by omega⟩).val = if k ≤ x.val then x.val - k else x.val + k := by
    rw [Fin.val_sub]; have hxlt : x.val < 2 * k := x.isLt
    rw [show 2 * k - (⟨k, by omega⟩ : Fin (2 * k)).val + x.val = k + x.val from by
      change 2 * k - k + x.val = k + x.val; omega]
    split_ifs with h
    · rw [show k + x.val = (x.val - k) + 2 * k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  rw [windmillLabel_def, windmillLabel_def, hsub, hval]
  by_cases hx : x.val < k <;> simp [hx, show (k ≤ x.val ↔ ¬ x.val < k) by omega, x]
  have := x.isLt; omega

private lemma card_windmillLabel_eq_true {k : ℕ} (hk : 0 < k) (r : Fin (2 * k)) :
    #{v : Fin (2 * k) | windmillLabel k r v = true} = k := by
  simpa [windmillLabel_def] using card_cyclicArc (n := 2 * k) (m := k) (by omega) r
private lemma card_windmillLabel_eq_false {k : ℕ} (hk : 0 < k) (r : Fin (2 * k)) :
    #{v : Fin (2 * k) | windmillLabel k r v = false} = k := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * k)))) (p := fun v ↦ windmillLabel k r v = true)
  have hfalse : Finset.univ.filter (fun v : Fin (2 * k) ↦ ¬ windmillLabel k r v = true) =
      Finset.univ.filter (fun v : Fin (2 * k) ↦ windmillLabel k r v = false) := by ext v; simp
  rw [hfalse, card_windmillLabel_eq_true hk r, Finset.card_univ, Fintype.card_fin] at hsplit; omega

/-- **Even-clique Windmill update**: on `K_{2k}` (`0 < k`), every rotation `r` of `windmillLabel`
flips every agent `v`. -/
theorem windmill_complete_graph_flips {k : ℕ} (hk : 0 < k) (r v : Fin (2 * k)) :
    majorityUpdate (⊤ : SimpleGraph (Fin (2 * k))).toDigraph (windmillLabel k r) v =
      !(windmillLabel k r v) := by
  obtain ⟨ha, hd⟩ := card_filter_top_adj (windmillLabel k r) v; rw [majorityUpdate_def, ha, hd]
  cases hb : windmillLabel k r v
  · have h2 : #{j : Fin (2 * k) | windmillLabel k r j ≠ false} = k := by
      simpa [Bool.ne_false_iff] using card_windmillLabel_eq_true hk r
    rw [card_windmillLabel_eq_false hk r, h2, ite_eq_left (show k - 1 < k by omega)]
  · have h2 : #{j : Fin (2 * k) | windmillLabel k r j ≠ true} = k := by
      simpa [Bool.not_eq_true] using card_windmillLabel_eq_false hk r
    rw [card_windmillLabel_eq_true hk r, h2, ite_eq_left (show k - 1 < k by omega)]

private def windmillStep (k : ℕ) (hk : 0 < k) (t : ℕ) : Fin (2 * k) :=
  if Even t then ⟨t % (2 * k), Nat.mod_lt _ (by omega)⟩
  else ⟨(t + k) % (2 * k), Nat.mod_lt _ (by omega)⟩

private lemma windmillStep_succ {k : ℕ} (hk : 0 < k) (t : ℕ) :
    windmillStep k hk (t + 1) = windmillStep k hk t + ⟨k, by omega⟩ + ⟨1, by omega⟩ := by
  let _ : NeZero (2 * k) := ⟨by omega⟩; ext; by_cases he : Even t
  · have hodd : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using he
    simp only [windmillStep, he, ↓reduceIte, hodd, Fin.val_add, Nat.mod_add_mod]; congr 1; omega
  · have heven : Even (t + 1) := by simpa [Nat.even_add_one] using he
    simp only [windmillStep, he, ↓reduceIte, heven, Fin.val_add]
    rw [← show (t + k + k + 1) % (2 * k) = (t + 1) % (2 * k) from by
      rw [show t + k + k + 1 = (t + 1) + 2 * k by ring, Nat.add_mod_right]]
    simp only [Nat.mod_add_mod]

private lemma exists_windmillStep_eq_or_add_half {k : ℕ} (hk : 0 < k) (r : Fin (2 * k)) :
    ∃ t < k, r = windmillStep k hk t ∨ r = windmillStep k hk t + ⟨k, by omega⟩ := by
  let _ : NeZero (2 * k) := ⟨by omega⟩; by_cases hr : r.val < k
  · refine ⟨r.val, hr, ?_⟩; by_cases he : Even r.val
    · left; ext; simp [windmillStep, he, Nat.mod_eq_of_lt (by omega : r.val < 2 * k)]
    · right; ext; simp only [windmillStep, he, ↓reduceIte, Fin.val_add]
      rw [Nat.mod_eq_of_lt (by omega : r.val + k < 2 * k),
        show r.val + k + k = r.val + 2 * k by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨r.val - k, by have := r.isLt; omega, ?_⟩; by_cases he : Even (r.val - k)
    · right; ext; simp only [windmillStep, he, ↓reduceIte, Fin.val_add]
      rw [Nat.mod_eq_of_lt (by omega : r.val - k < 2 * k),
        show r.val - k + k = r.val by omega, Nat.mod_eq_of_lt r.isLt]
    · left; ext; simp only [windmillStep, he, ↓reduceIte]
      rw [show r.val - k + k = r.val by omega, Nat.mod_eq_of_lt r.isLt]

private lemma hammingDist_windmillLabel_succ {k : ℕ} (hk : 0 < k) (s : Fin (2 * k)) :
    hammingDist (windmillLabel k s) (windmillLabel k (s + ⟨1, by omega⟩)) = 2 := by
  let _ : NeZero (2 * k) := ⟨by omega⟩; set s1 : Fin (2 * k) := s + ⟨1, by omega⟩
  have hbij : #{v : Fin (2 * k) | windmillLabel k s v ≠ windmillLabel k s1 v} =
      #{x : Fin (2 * k) | decide ((x.1 + 1) % (2 * k) < k) ≠ decide (x.1 < k)} :=
    Finset.card_bij (fun v _ ↦ v - s1)
      (fun v hv ↦ by
        have hvs : (v - s).val = ((v - s1).val + 1) % (2 * k) := by
          rw [show v - s = (v - s1) + ⟨1, by omega⟩ by simp only [s1]; abel, Fin.val_add]
        simpa [windmillLabel_def, hvs] using (mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ sub_left_injective h)
      (fun x hx ↦ ⟨x + s1, mem_filter.mpr ⟨mem_univ _, by
        have hxs : ((x + s1) - s).val = (x.1 + 1) % (2 * k) := by
          rw [show (x + s1) - s = x + ⟨1, by omega⟩ by simp only [s1]; abel, Fin.val_add]
        simpa [windmillLabel_def, hxs] using (mem_filter.mp (mem_coe.mp hx)).2⟩,
        add_sub_cancel_right x s1⟩)
  have hset : (Finset.univ.filter fun x : Fin (2 * k) ↦
      decide ((x.1 + 1) % (2 * k) < k) ≠ decide (x.1 < k)) =
      {⟨k - 1, by omega⟩, ⟨2 * k - 1, by omega⟩} := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    have hlt : x.1 < 2 * k := x.isLt; by_cases hlast : x.1 + 1 = 2 * k
    · rw [show (x.1 + 1) % (2 * k) = 0 by rw [hlast, Nat.mod_self]]
      simp [show x.1 = 2 * k - 1 by omega, hk, show ¬ (2 * k - 1 < k) by omega]
    · rw [Nat.mod_eq_of_lt (by omega : x.1 + 1 < 2 * k)]
      by_cases a : x.1 + 1 < k <;> by_cases b : x.1 < k <;> simp [a, b] <;> omega
  have hne : (⟨k - 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * k - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  change #{v : Fin (2 * k) | windmillLabel k s v ≠ windmillLabel k s1 v} = 2
  rw [hbij, hset, Finset.card_pair hne]

private lemma hammingDist_not_windmillLabel_step {k : ℕ} (hk : 0 < k) (m : ℕ) :
    hammingDist (fun v ↦ !(windmillLabel k (windmillStep k hk m) v))
      (windmillLabel k (windmillStep k hk (m + 1))) = 2 := by
  let _ : NeZero (2 * k) := ⟨by omega⟩
  rw [show (fun v ↦ !(windmillLabel k (windmillStep k hk m) v)) =
      windmillLabel k (windmillStep k hk m + ⟨k, by omega⟩) from
      funext fun v ↦ (windmillLabel_add_half hk _ v).symm, windmillStep_succ hk m]
  exact hammingDist_windmillLabel_succ hk _

private def windmillProtocolAux (k : ℕ) (hk : 0 < k) : ℕ → ActiveQueryTree (2 * k) Bool
  | 0 => .done true
  | m + 1 =>
    (windmillProtocolAux k hk m).bind fun ok ↦
      if !ok then .done false
      else let ℓ := windmillLabel k (windmillStep k hk m)
        .query ℓ fun resp ↦ .done (decide (resp = fun v ↦ !(ℓ v)))

/-- Adaptive `k`-step Windmill algorithm for even cliques on `2 * k` agents. -/
def windmillProtocol (k : ℕ) (hk : 0 < k) : ActiveQueryTree (2 * k) Bool :=
  windmillProtocolAux k hk k

private lemma windmillProtocolAux_spec {k : ℕ} (hk : 0 < k)
    (oracle : (Fin (2 * k) → Bool) → (Fin (2 * k) → Bool)) (init : Fin (2 * k) → Bool) (m : ℕ) :
    ((windmillProtocolAux k hk m).run oracle = true ↔
        ∀ t < m, oracle (windmillLabel k (windmillStep k hk t)) =
          fun v ↦ !(windmillLabel k (windmillStep k hk t) v)) ∧
      (windmillProtocolAux k hk m).obsCount oracle ≤ m ∧
      ((windmillProtocolAux k hk m).run oracle = true →
        (windmillProtocolAux k hk m).obsCount oracle = m ∧
        (m = 0 ∨ (windmillProtocolAux k hk m).finalState oracle init =
          fun v ↦ !(windmillLabel k (windmillStep k hk (m - 1)) v))) ∧
      (windmillProtocolAux k hk m).intCount oracle init ≤
        if m = 0 then 0 else 2 * k + 2 * (m - 1) := by
  induction m with
  | zero => simp [windmillProtocolAux]
  | succ m ih =>
    rcases ih with ⟨hrun, hobs, hok_inv, hint⟩
    set ℓ := windmillLabel k (windmillStep k hk m)
    simp only [windmillProtocolAux, ActiveQueryTree.run_bind, ActiveQueryTree.obsCount_bind,
      ActiveQueryTree.finalState_bind, ActiveQueryTree.intCount_bind]
    by_cases hok : (windmillProtocolAux k hk m).run oracle = true
    · obtain ⟨hobs_eq, hstate⟩ := hok_inv hok
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ActiveQueryTree.run_query,
        ActiveQueryTree.run_done, ActiveQueryTree.obsCount_query, ActiveQueryTree.obsCount_done,
        ActiveQueryTree.finalState_query, ActiveQueryTree.finalState_done,
        ActiveQueryTree.intCount_query, ActiveQueryTree.intCount_done, add_zero, decide_eq_true_eq]
      refine ⟨⟨fun hlast t ht ↦ (Nat.lt_succ_iff_lt_or_eq.mp ht).elim (hrun.mp hok t)
          fun heq ↦ heq ▸ hlast, fun hall ↦ hall m (Nat.lt_succ_self m)⟩, by omega,
        fun hlast ↦ ⟨by omega, .inr hlast⟩, ?_⟩
      cases m with
      | zero =>
        simp only [windmillProtocolAux, ActiveQueryTree.finalState_done,
          ActiveQueryTree.intCount_done, zero_add, Nat.sub_self, mul_zero,
          ite_eq_right (Nat.succ_ne_zero _)]
        simpa using hammingDist_le_card_fintype (x := init) (y := ℓ)
      | succ m' =>
        have hdist : hammingDist ((windmillProtocolAux k hk (m' + 1)).finalState oracle init) ℓ =
            2 := by
          rw [hstate.resolve_left (Nat.succ_ne_zero _), Nat.add_sub_cancel]
          exact hammingDist_not_windmillLabel_step hk m'
        change (windmillProtocolAux k hk (m' + 1)).intCount oracle init +
            hammingDist ((windmillProtocolAux k hk (m' + 1)).finalState oracle init) ℓ ≤ _
        rw [hdist]; rw [ite_eq_right (Nat.succ_ne_zero _)] at hint ⊢
        simp only [Nat.add_sub_cancel] at hint ⊢; omega
    · have hfalse : (windmillProtocolAux k hk m).run oracle = false := Bool.eq_false_iff.mpr hok
      simp only [hfalse, Bool.not_false, ↓reduceIte, ActiveQueryTree.run_done,
        ActiveQueryTree.obsCount_done, ActiveQueryTree.intCount_done, add_zero, Bool.false_eq_true,
        false_iff, false_implies]
      refine ⟨fun hall ↦ hok (hrun.mpr fun t ht ↦ hall t (Nat.lt_succ_of_lt ht)), by omega,
        True.intro, ?_⟩
      cases m with
      | zero => simp [windmillProtocolAux] at hok
      | succ m' =>
        rw [ite_eq_right (Nat.succ_ne_zero _)] at hint ⊢
        simp only [Nat.add_sub_cancel] at hint ⊢; omega

/-- `windmillProtocol k hk` returns `true` against `oracle` iff every rotation `r` of
`windmillLabel k r` flips every vertex under a `majorityUpdate`-equivariant `oracle` (and for an
arbitrary `oracle`, iff all `k` antipodal steps flip every vertex). -/
theorem windmillProtocol_run_eq_true_iff_of_not {k : ℕ} (hk : 0 < k)
    {oracle : (Fin (2 * k) → Bool) → (Fin (2 * k) → Bool)}
    (hnot : ∀ ℓ v, oracle (fun x ↦ !(ℓ x)) v = !(oracle ℓ v)) :
    (windmillProtocol k hk).run oracle = true ↔
      ∀ r : Fin (2 * k), oracle (windmillLabel k r) = fun v ↦ !(windmillLabel k r v) := by
  rw [windmillProtocol, (windmillProtocolAux_spec hk oracle (fun _ ↦ false) k).1]
  refine ⟨fun hall r ↦ ?_, fun hall t _ ↦ hall (windmillStep k hk t)⟩
  obtain ⟨t, ht, rfl | rfl⟩ := exists_windmillStep_eq_or_add_half hk r
  · exact hall t ht
  · ext v; rw [show windmillLabel k (windmillStep k hk t + ⟨k, by omega⟩) =
        fun x ↦ !(windmillLabel k (windmillStep k hk t) x) from
        funext fun x ↦ windmillLabel_add_half hk _ x, hnot, congrFun (hall t ht) v]
/-- Universal observation budget of `windmillProtocol k hk`: at most `k` observations. -/
theorem windmillProtocol_obsCount_le {k : ℕ} (hk : 0 < k)
    (oracle : (Fin (2 * k) → Bool) → (Fin (2 * k) → Bool)) :
    (windmillProtocol k hk).obsCount oracle ≤ k :=
  (windmillProtocolAux_spec hk oracle (fun _ ↦ false) k).2.1
/-- Universal linear intervention budget of `windmillProtocol k hk`: at most
`2 * k + 2 * (k - 1) < 4 * k` interventions against any `oracle` from any `init`. -/
theorem windmillProtocol_intCount_le {k : ℕ} (hk : 0 < k)
    (oracle : (Fin (2 * k) → Bool) → (Fin (2 * k) → Bool)) (init : Fin (2 * k) → Bool) :
    (windmillProtocol k hk).intCount oracle init ≤ 2 * k + 2 * (k - 1) := by
  simpa [windmillProtocol, hk.ne'] using (windmillProtocolAux_spec hk oracle init k).2.2.2

/-- On `K_{2k}`, `windmillProtocol k hk` returns `true`. -/
theorem windmillProtocol_top_eq_true {k : ℕ} (hk : 0 < k) :
    (windmillProtocol k hk).run (majorityUpdate (⊤ : SimpleGraph (Fin (2 * k))).toDigraph) =
      true := by
  refine (windmillProtocolAux_spec hk _ (fun _ ↦ false) k).1.mpr fun t _ ↦ ?_
  ext v; exact windmill_complete_graph_flips hk (windmillStep k hk t) v
/-- Exact observation budget of `windmillProtocol k hk` on `K_{2k}`: `k = N / 2` observations. -/
theorem windmillProtocol_top_obsCount {k : ℕ} (hk : 0 < k) :
    (windmillProtocol k hk).obsCount
      (majorityUpdate (⊤ : SimpleGraph (Fin (2 * k))).toDigraph) = k :=
  ((windmillProtocolAux_spec hk _ (fun _ ↦ false) k).2.2.1 (windmillProtocol_top_eq_true hk)).1
/-- Linear intervention budget of `windmillProtocol k hk` on `K_{2k}`: at most
`2 * k + 2 * (k - 1) < 4 * k` interventions from any initial labeling `init`. -/
theorem windmillProtocol_top_intCount_le {k : ℕ} (hk : 0 < k) (init : Fin (2 * k) → Bool) :
    (windmillProtocol k hk).intCount
      (majorityUpdate (⊤ : SimpleGraph (Fin (2 * k))).toDigraph) init ≤ 2 * k + 2 * (k - 1) :=
  windmillProtocol_intCount_le hk _ init

private lemma card_filter_deleteEdge_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (ℓ : V → Bool) (hne : ℓ u ≠ ℓ v) :
    let G := (⊤ : SimpleGraph V).deleteEdges {s(u, v)}
    #{j : V | G.toDigraph.Adj j u ∧ ℓ j = ℓ u} = #{j : V | ℓ j = ℓ u} - 1 ∧
      #{j : V | G.toDigraph.Adj j u ∧ ℓ j ≠ ℓ u} = #{j : V | ℓ j ≠ ℓ u} - 1 := by
  intro G; constructor
  · have hset : (Finset.univ.filter fun j : V ↦ G.toDigraph.Adj j u ∧ ℓ j = ℓ u) =
        (Finset.univ.filter fun j : V ↦ ℓ j = ℓ u).erase u := by
      ext j; simp only [mem_filter, mem_erase, mem_univ, true_and, G, SimpleGraph.toDigraph_adj,
        SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨hju, _⟩, hℓ⟩ ↦ ⟨hju, hℓ⟩, fun ⟨hju, hℓ⟩ ↦ ⟨⟨hju, fun hs ↦ ?_⟩, hℓ⟩⟩
      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hju h1; exact hne (h1 ▸ hℓ.symm)]
    rw [hset, Finset.card_erase_of_mem (s := Finset.univ.filter fun j : V ↦ ℓ j = ℓ u)
      (mem_filter.mpr ⟨mem_univ u, rfl⟩)]
  · have hset : (Finset.univ.filter fun j : V ↦ G.toDigraph.Adj j u ∧ ℓ j ≠ ℓ u) =
        (Finset.univ.filter fun j : V ↦ ℓ j ≠ ℓ u).erase v := by
      ext j; simp only [mem_filter, mem_erase, mem_univ, true_and, G, SimpleGraph.toDigraph_adj,
        SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨_, hs⟩, hℓ⟩ ↦ ⟨fun hjv ↦ hs (hjv ▸ Sym2.eq_swap), hℓ⟩,
        fun ⟨hjv, hℓ⟩ ↦ ⟨⟨fun hju ↦ hℓ (hju ▸ rfl), fun hs ↦ ?_⟩, hℓ⟩⟩
      rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact huv h2; exact hjv h1]
    rw [hset, Finset.card_erase_of_mem (s := Finset.univ.filter fun j : V ↦ ℓ j ≠ ℓ u)
      (mem_filter.mpr ⟨mem_univ v, hne.symm⟩)]

private lemma windmill_missing_edge_fails_at {k : ℕ} (hk : 0 < k) {u v : Fin (2 * k)}
    (huv : u ≠ v) {r : Fin (2 * k)} (hne : windmillLabel k r u ≠ windmillLabel k r v) :
    majorityUpdate ((⊤ : SimpleGraph (Fin (2 * k))).deleteEdges {s(u, v)}).toDigraph
      (windmillLabel k r) u = windmillLabel k r u := by
  obtain ⟨ha, hd⟩ := card_filter_deleteEdge_of_ne huv (windmillLabel k r) hne
  rw [majorityUpdate_def, ha, hd]; cases hb : windmillLabel k r u
  · have h2 : #{j : Fin (2 * k) | windmillLabel k r j ≠ false} = k := by
      simpa [Bool.ne_false_iff] using card_windmillLabel_eq_true hk r
    rw [card_windmillLabel_eq_false hk r, h2, ite_eq_right (lt_irrefl _)]
  · have h2 : #{j : Fin (2 * k) | windmillLabel k r j ≠ true} = k := by
      simpa [Bool.not_eq_true] using card_windmillLabel_eq_false hk r
    rw [card_windmillLabel_eq_true hk r, h2, ite_eq_right (lt_irrefl _)]

/-- **Windmill single-missing-edge detection**: for any `0 < k` and `u ≠ v`, deleting `s(u, v)` from
`K_{2k}` is detected at some rotation `r` of `windmillLabel k r`. -/
theorem windmill_detects_missing_edge {k : ℕ} (hk : 0 < k) {u v : Fin (2 * k)} (huv : u ≠ v) :
    let G := (⊤ : SimpleGraph (Fin (2 * k))).deleteEdges {s(u, v)}
    ∃ r : Fin (2 * k), majorityUpdate G.toDigraph (windmillLabel k r) ≠
      fun x ↦ !(windmillLabel k r x) := by
  let _ : NeZero (2 * k) := ⟨by omega⟩; let step1 : Fin (2 * k) := ⟨1, by omega⟩
  have hrot_diff : ∀ {a b : Fin (2 * k)}, a ≠ b → (b - a).val ≤ k →
      windmillLabel k (a + step1) a ≠ windmillLabel k (a + step1) b := fun {a b} hab hle ↦ by
    have hba_pos : 0 < (b - a).val :=
      Nat.pos_of_ne_zero fun h0 ↦ hab (sub_eq_zero.mp (Fin.ext h0)).symm
    have ha' : (a - (a + step1)).val = 2 * k - 1 := by
      rw [show a - (a + step1) = -step1 by simp, Fin.val_neg,
        ite_eq_right (fun h ↦ by have := congrArg Fin.val h; simp [step1] at this)]
    have hb' : (b - (a + step1)).val = (b - a).val - 1 := by
      rw [show b - (a + step1) = (b - a) - step1 by simp [sub_add_eq_sub_sub], Fin.val_sub]
      have hlt : (b - a).val < 2 * k := (b - a).isLt
      rw [show step1.val = 1 from rfl, show 2 * k - 1 + (b - a).val = (b - a).val - 1 + 2 * k by
        omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [windmillLabel_def, ha', hb']
    simp [show ¬ (2 * k - 1 < k) by omega, show (b - a).val - 1 < k by omega]
  by_cases hd : (v - u).val ≤ k
  · refine ⟨u + step1, fun hfun ↦ ?_⟩
    have hfail := windmill_missing_edge_fails_at hk huv (hrot_diff huv hd)
    have hEq := congrFun hfun u; rw [hfail] at hEq
    cases windmillLabel k (u + step1) u <;> simp at hEq
  · have hsum : (v - u).val + (u - v).val = 2 * k := by
      have hnz : v - u ≠ 0 := fun h0 ↦ huv (sub_eq_zero.mp h0).symm
      rw [show u - v = -(v - u) by simp, Fin.val_neg, ite_eq_right hnz]; omega
    refine ⟨v + step1, fun hfun ↦ ?_⟩
    have hfail := windmill_missing_edge_fails_at hk huv.symm (hrot_diff huv.symm (by omega))
    have hEq := congrFun hfun v
    rw [majorityUpdate_eq_of_eq (congrArg SimpleGraph.toDigraph
      (by rw [Sym2.eq_swap] : (⊤ : SimpleGraph (Fin (2 * k))).deleteEdges {s(v, u)} =
        (⊤ : SimpleGraph (Fin (2 * k))).deleteEdges {s(u, v)}))] at hfail
    rw [hfail] at hEq; cases windmillLabel k (v + step1) v <;> simp at hEq

/-- `windmillProtocol k hk` returns `false` on any 1-missing-edge graph
`(⊤ : SimpleGraph (Fin (2 * k))).deleteEdges {s(u, v)}`. -/
theorem windmillProtocol_deleteEdge_eq_false {k : ℕ} (hk : 0 < k) {u v : Fin (2 * k)}
    (huv : u ≠ v) :
    (windmillProtocol k hk).run
      (majorityUpdate ((⊤ : SimpleGraph (Fin (2 * k))).deleteEdges {s(u, v)}).toDigraph) =
      false := by
  refine Bool.eq_false_iff.mpr fun htrue ↦ ?_
  obtain ⟨r, hr⟩ := windmill_detects_missing_edge hk huv
  exact hr (((windmillProtocol_run_eq_true_iff_of_not hk
    (majorityUpdate_not _)).mp htrue) r)

/-- **Odd-clique balanced split**: on `K_{2k+1}`, for any partition `(A, B)` with `|A| = k` and
`|B| = k + 1` (labeling `B` `true` and `A` `false`), `majorityUpdate` outputs `true` everywhere. -/
theorem oddClique_balanced_split (k : ℕ) {A B : Finset (Fin (2 * k + 1))}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) (hA : A.card = k) (hB : B.card = k + 1)
    (v : Fin (2 * k + 1)) : majorityUpdate (⊤ : SimpleGraph (Fin (2 * k + 1))).toDigraph
      (fun x ↦ decide (x ∈ B)) v = true := by
  set ℓ : Fin (2 * k + 1) → Bool := fun x ↦ decide (x ∈ B)
  have hT : #{j : Fin (2 * k + 1) | ℓ j = true} = k + 1 := by simpa [ℓ, decide_eq_true_eq] using hB
  have hF : #{j : Fin (2 * k + 1) | ℓ j = false} = k := by
    rw [show (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ ℓ j = false) = A from by
      ext j; simp only [mem_filter, mem_univ, true_and, ℓ, decide_eq_false_iff_not]
      exact ⟨fun hjB ↦ (mem_union.mp (huniv ▸ mem_univ j)).resolve_right hjB,
        fun hjA hjB ↦ Finset.disjoint_left.mp hdisj hjA hjB⟩, hA]
  obtain ⟨ha, hd⟩ := card_filter_top_adj ℓ v; rw [majorityUpdate_def, ha, hd]
  by_cases hvB : v ∈ B
  · have hvℓ : ℓ v = true := decide_eq_true hvB
    rw [hvℓ, hT, show #{j : Fin (2 * k + 1) | ℓ j ≠ true} = k from by
      simpa [Bool.not_eq_true] using hF, ite_eq_right (by omega : ¬ k + 1 - 1 < k)]
  · have hvℓ : ℓ v = false := decide_eq_false hvB
    rw [hvℓ, hF, show #{j : Fin (2 * k + 1) | ℓ j ≠ false} = k + 1 from by
      simpa [Bool.ne_false_iff] using hT, ite_eq_left (by omega : k - 1 < k + 1)]; rfl

/-- Cyclic `(k + 1)`-arc labeling on `Fin (2 * k + 1)` used to identify odd cliques. -/
@[expose] def oddWindmillLabel (k : ℕ) (r v : Fin (2 * k + 1)) : Bool :=
  decide ((v - r).val < k + 1)
lemma oddWindmillLabel_def (k : ℕ) (r v : Fin (2 * k + 1)) :
    oddWindmillLabel k r v = decide ((v - r).val < k + 1) := rfl
private lemma card_oddWindmillLabel_eq_true (k : ℕ) (r : Fin (2 * k + 1)) :
    #{v : Fin (2 * k + 1) | oddWindmillLabel k r v = true} = k + 1 := by
  simpa [oddWindmillLabel_def] using card_cyclicArc (n := 2 * k + 1) (m := k + 1) (by omega) r
private def oddCliqueProtocolAux (k : ℕ) : ℕ → ActiveQueryTree (2 * k + 1) Bool
  | 0 => .done true
  | m + 1 => (oddCliqueProtocolAux k m).bind fun ok ↦ if !ok then .done false
      else let r : Fin (2 * k + 1) := ⟨m % (2 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
        .query (oddWindmillLabel k r) fun resp ↦ .done (decide (resp = fun _ ↦ true))
/-- Adaptive `(2 * k + 1)`-step protocol identifying `K_{2k+1}` in `O(N)` observations and `O(N^2)`
interventions. -/
def oddCliqueProtocol (k : ℕ) : ActiveQueryTree (2 * k + 1) Bool :=
  oddCliqueProtocolAux k (2 * k + 1)

private lemma oddCliqueProtocolAux_spec (k : ℕ)
    (oracle : (Fin (2 * k + 1) → Bool) → (Fin (2 * k + 1) → Bool))
    (init : Fin (2 * k + 1) → Bool) (m : ℕ) :
    ((oddCliqueProtocolAux k m).run oracle = true ↔
        ∀ t < m, oracle (oddWindmillLabel k ⟨t % (2 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) =
          fun _ ↦ true) ∧
      (oddCliqueProtocolAux k m).obsCount oracle ≤ m ∧
      ((oddCliqueProtocolAux k m).run oracle = true →
        (oddCliqueProtocolAux k m).obsCount oracle = m ∧
        (m = 0 ∨ (oddCliqueProtocolAux k m).finalState oracle init = fun _ ↦ true)) ∧
      (oddCliqueProtocolAux k m).intCount oracle init ≤
        if m = 0 then 0 else (2 * k + 1) + (m - 1) * k := by
  induction m with
  | zero => simp [oddCliqueProtocolAux]
  | succ m ih =>
    rcases ih with ⟨hrun, hobs, hok_inv, hint⟩
    set r : Fin (2 * k + 1) := ⟨m % (2 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let B := Finset.univ.filter fun v : Fin (2 * k + 1) ↦ oddWindmillLabel k r v = true
    have hAcard : (Finset.univ \ B).card = k := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
      rw [Finset.card_univ, Fintype.card_fin, card_oddWindmillLabel_eq_true k r] at h; omega
    simp only [oddCliqueProtocolAux, ActiveQueryTree.run_bind, ActiveQueryTree.obsCount_bind,
      ActiveQueryTree.finalState_bind, ActiveQueryTree.intCount_bind]
    by_cases hok : (oddCliqueProtocolAux k m).run oracle = true
    · obtain ⟨hobs_eq, hstate⟩ := hok_inv hok
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ActiveQueryTree.run_query,
        ActiveQueryTree.run_done, ActiveQueryTree.obsCount_query, ActiveQueryTree.obsCount_done,
        ActiveQueryTree.finalState_query, ActiveQueryTree.finalState_done,
        ActiveQueryTree.intCount_query, ActiveQueryTree.intCount_done, add_zero, decide_eq_true_eq]
      refine ⟨⟨fun hlast t ht ↦ (Nat.lt_succ_iff_lt_or_eq.mp ht).elim (hrun.mp hok t)
          fun heq ↦ heq ▸ hlast, fun hall ↦ hall m (Nat.lt_succ_self m)⟩, by omega,
        fun hlast ↦ ⟨by omega, .inr hlast⟩, ?_⟩
      cases m with
      | zero =>
        simp only [oddCliqueProtocolAux, ActiveQueryTree.finalState_done,
          ActiveQueryTree.intCount_done, zero_add, Nat.sub_self, zero_mul, add_zero,
          ite_eq_right (Nat.succ_ne_zero _)]
        simpa using hammingDist_le_card_fintype (x := init)
          (y := oddWindmillLabel k ⟨0 % (2 * k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
      | succ m' =>
        have hdist : hammingDist ((oddCliqueProtocolAux k (m' + 1)).finalState oracle init)
            (oddWindmillLabel k r) = k := by
          rw [hstate.resolve_left (Nat.succ_ne_zero _)]
          have hfilt : (Finset.univ.filter fun v : Fin (2 * k + 1) ↦
              (true : Bool) ≠ oddWindmillLabel k r v) = Finset.univ \ B := by ext v; simp [B]
          rw [hammingDist, hfilt, hAcard]
        change (oddCliqueProtocolAux k (m' + 1)).intCount oracle init +
            hammingDist ((oddCliqueProtocolAux k (m' + 1)).finalState oracle init)
              (oddWindmillLabel k r) ≤ _
        rw [hdist]; rw [ite_eq_right (Nat.succ_ne_zero _)] at hint ⊢
        simp only [Nat.add_sub_cancel] at hint ⊢
        exact (Nat.add_le_add_right hint k).trans_eq (by ring)
    · have hfalse : (oddCliqueProtocolAux k m).run oracle = false := Bool.eq_false_iff.mpr hok
      simp only [hfalse, Bool.not_false, ↓reduceIte, ActiveQueryTree.run_done,
        ActiveQueryTree.obsCount_done, ActiveQueryTree.intCount_done, add_zero, Bool.false_eq_true,
        false_iff, false_implies]
      refine ⟨fun hall ↦ hok (hrun.mpr fun t ht ↦ hall t (Nat.lt_succ_of_lt ht)), by omega,
        True.intro, ?_⟩
      cases m with
      | zero => simp [oddCliqueProtocolAux] at hok
      | succ m' =>
        rw [ite_eq_right (Nat.succ_ne_zero _)] at hint ⊢
        simp only [Nat.add_sub_cancel] at hint ⊢; nlinarith

/-- `oddCliqueProtocol k` returns `true` against `oracle` iff every rotation `r : Fin (2 * k + 1)`
of `oddWindmillLabel k r` evaluates to `fun _ ↦ true`. -/
theorem oddCliqueProtocol_run_eq_true_iff (k : ℕ)
    (oracle : (Fin (2 * k + 1) → Bool) → (Fin (2 * k + 1) → Bool)) :
    (oddCliqueProtocol k).run oracle = true ↔
      ∀ r : Fin (2 * k + 1), oracle (oddWindmillLabel k r) = fun _ ↦ true := by
  rw [oddCliqueProtocol, (oddCliqueProtocolAux_spec k oracle (fun _ ↦ false) (2 * k + 1)).1]
  exact ⟨fun hall r ↦ by simpa [Nat.mod_eq_of_lt r.isLt] using hall r.val r.isLt,
    fun hall t _ ↦ hall _⟩
/-- Universal observation budget of `oddCliqueProtocol k`: at most `2 * k + 1` observations. -/
theorem oddCliqueProtocol_obsCount_le (k : ℕ)
    (oracle : (Fin (2 * k + 1) → Bool) → (Fin (2 * k + 1) → Bool)) :
    (oddCliqueProtocol k).obsCount oracle ≤ 2 * k + 1 :=
  (oddCliqueProtocolAux_spec k oracle (fun _ ↦ false) (2 * k + 1)).2.1
/-- Universal quadratic intervention budget of `oddCliqueProtocol k`: at most `(2 * k + 1) ^ 2`
interventions against any `oracle` from any `init`. -/
theorem oddCliqueProtocol_intCount_le (k : ℕ)
    (oracle : (Fin (2 * k + 1) → Bool) → (Fin (2 * k + 1) → Bool))
    (init : Fin (2 * k + 1) → Bool) :
    (oddCliqueProtocol k).intCount oracle init ≤ (2 * k + 1) ^ 2 := by
  change (oddCliqueProtocolAux k (2 * k + 1)).intCount oracle init ≤ (2 * k + 1) ^ 2
  have h := (oddCliqueProtocolAux_spec k oracle init (2 * k + 1)).2.2.2
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel] at h; exact h.trans (by nlinarith)

private lemma oddWindmillLabel_eq_probeLabel (k : ℕ) (r v : Fin (2 * k + 1)) :
    oddWindmillLabel k r =
      probeLabel v (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ oddWindmillLabel k r j = true)
        (oddWindmillLabel k r v) := by
  ext j; by_cases hjv : j = v <;> [subst hjv; skip] <;> simp [probeLabel_of_ne, *]

private lemma oddClique_all_rotations_imp_adj (k : ℕ) {G : Digraph (Fin (2 * k + 1))}
    [DecidableRel G.Adj] (hloop : G.IsLoopless)
    (hall : ∀ r : Fin (2 * k + 1), majorityUpdate G (oddWindmillLabel k r) = fun _ ↦ true)
    {u v : Fin (2 * k + 1)} (huv : u ≠ v) : G.Adj u v := by
  let Gi : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun j ↦ G.Adj j v
  let B : Fin (2 * k + 1) → Finset (Fin (2 * k + 1)) :=
    fun r ↦ Finset.univ.filter fun j ↦ oddWindmillLabel k r j = true
  have hB_mem : ∀ r j, j ∈ B r ↔ (j - r).val < k + 1 := fun r j ↦ by simp [B, oddWindmillLabel_def]
  have hfalse : ∀ r, v ∉ B r → Gi.card < 2 * (Gi ∩ B r).card := fun r hv ↦ by
    have h1 := congrFun (hall r) v
    have hlbl : oddWindmillLabel k r v = false :=
      Bool.eq_false_iff.mpr fun hb ↦ hv (mem_filter.mpr ⟨mem_univ v, hb⟩)
    rwa [oddWindmillLabel_eq_probeLabel k r v, hlbl, majorityUpdate_probeLabel_false hloop v] at h1
  have htrue : ∀ r, v ∈ B r → Gi.card ≤ 2 * (Gi ∩ B r).card := fun r hv ↦ by
    have h1 := congrFun (hall r) v
    rwa [oddWindmillLabel_eq_probeLabel k r v, (mem_filter.mp hv).2,
      majorityUpdate_probeLabel_true hloop v] at h1
  suffices hex : ∃ r₁ r₂ : Fin (2 * k + 1), v ∉ B r₁ ∧ v ∈ B r₂ ∧ B r₁ ∩ B r₂ ⊆ {u} by
    obtain ⟨r₁, r₂, hv1, hv2, hsub⟩ := hex; by_contra hnot
    have huGi : u ∉ Gi := fun h ↦ hnot (mem_filter.mp h).2
    have hdisj : Disjoint (Gi ∩ B r₁) (Gi ∩ B r₂) := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      huGi ((mem_singleton.mp (hsub (mem_inter.mpr
        ⟨(mem_inter.mp hj1).2, (mem_inter.mp hj2).2⟩))) ▸ (mem_inter.mp hj1).1)
    have hcard : (Gi ∩ B r₁).card + (Gi ∩ B r₂).card ≤ Gi.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset inter_subset_left inter_subset_left)
    have c1 := hfalse r₁ hv1; have c2 := htrue r₂ hv2; omega
  have hd_pos : 0 < (v - u).val :=
    Nat.pos_of_ne_zero fun h0 ↦ huv (sub_eq_zero.mp (Fin.ext h0)).symm
  have hd_lt : (v - u).val < 2 * k + 1 := (v - u).isLt
  by_cases hd : (v - u).val ≤ k
  · let hk_fin : Fin (2 * k + 1) := ⟨k, by omega⟩
    refine ⟨u - hk_fin, u, ?_, by rw [hB_mem]; omega, fun j hj ↦ ?_⟩
    · rw [hB_mem, show v - (u - hk_fin) = (v - u) + hk_fin by abel, Fin.val_add,
        show hk_fin.val = k from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [mem_inter, hB_mem, hB_mem] at hj; rw [mem_singleton]; by_contra hju
      have hj_pos : 0 < (j - u).val := Nat.pos_of_ne_zero fun h0 ↦ hju (sub_eq_zero.mp (Fin.ext h0))
      have hsum : (j - (u - hk_fin)).val = (j - u).val + k := by
        rw [show j - (u - hk_fin) = (j - u) + hk_fin by abel, Fin.val_add,
          show hk_fin.val = k from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
  · let hk1_fin : Fin (2 * k + 1) := ⟨k + 1, by omega⟩
    refine ⟨u, u + hk1_fin, by rw [hB_mem]; omega, ?_, fun j hj ↦ ?_⟩
    · rw [hB_mem, show v - (u + hk1_fin) = (v - u) - hk1_fin by abel, Fin.val_sub,
        show hk1_fin.val = k + 1 from rfl,
        show 2 * k + 1 - (k + 1) + (v - u).val = ((v - u).val - (k + 1)) + (2 * k + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [mem_inter, hB_mem, hB_mem] at hj; rw [mem_singleton]; by_contra hju
      have hj_pos : 0 < (j - u).val := Nat.pos_of_ne_zero fun h0 ↦ hju (sub_eq_zero.mp (Fin.ext h0))
      have hdiff : (j - (u + hk1_fin)).val = k + (j - u).val := by
        rw [show j - (u + hk1_fin) = (j - u) - hk1_fin by abel, Fin.val_sub,
          show hk1_fin.val = k + 1 from rfl,
          show 2 * k + 1 - (k + 1) + (j - u).val = k + (j - u).val by omega,
          Nat.mod_eq_of_lt (by omega)]
      omega

/-- **Exact odd-clique characterization among all loopless digraphs**: for every `k : ℕ` and every
loopless digraph `G : Digraph (Fin (2 * k + 1))`, `oddCliqueProtocol k` returns `true` against
`majorityUpdate G` if and only if `G = (⊤ : SimpleGraph (Fin (2 * k + 1))).toDigraph`. -/
theorem oddCliqueProtocol_eq_true_iff (k : ℕ) {G : Digraph (Fin (2 * k + 1))}
    [DecidableRel G.Adj] (hloop : G.IsLoopless) :
    (oddCliqueProtocol k).run (majorityUpdate G) = true ↔
      G = (⊤ : SimpleGraph (Fin (2 * k + 1))).toDigraph := by
  rw [oddCliqueProtocol_run_eq_true_iff]; refine ⟨fun hall ↦ ?_, ?_⟩
  · ext u v; simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
    exact ⟨fun h huv ↦ hloop u (huv ▸ h), oddClique_all_rotations_imp_adj k hloop hall⟩
  · rintro rfl r; let B := Finset.univ.filter fun v ↦ oddWindmillLabel k r v = true
    have hBcard : B.card = k + 1 := card_oddWindmillLabel_eq_true k r
    have hAcard : (Finset.univ \ B).card = k := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
      rw [Finset.card_univ, Fintype.card_fin, hBcard] at h; omega
    ext v; rw [show oddWindmillLabel k r = fun x ↦ decide (x ∈ B) by ext x; simp [B]]
    convert oddClique_balanced_split k disjoint_sdiff_self_left
      (Finset.sdiff_union_of_subset (Finset.subset_univ B)) hAcard hBcard v

/-- **Exact odd-clique characterization among all simple graphs**: for every `k : ℕ` and every
`G : SimpleGraph (Fin (2 * k + 1))`, `oddCliqueProtocol k` returns `true` against
`majorityUpdate G.toDigraph` if and only if `G = ⊤`. -/
theorem oddCliqueProtocol_toDigraph_eq_true_iff (k : ℕ)
    (G : SimpleGraph (Fin (2 * k + 1))) [DecidableRel G.Adj] :
    (oddCliqueProtocol k).run (majorityUpdate G.toDigraph) = true ↔ G = ⊤ := by
  rw [oddCliqueProtocol_eq_true_iff k fun v hv ↦ G.loopless.irrefl v hv]
  exact ⟨fun h ↦ SimpleGraph.ext <| funext₂ fun u v ↦ by
    simpa [SimpleGraph.toDigraph_adj] using congrFun (congrFun (congrArg Digraph.Adj h) u) v,
    fun h ↦ h ▸ rfl⟩
/-- On `K_{2k+1}`, `oddCliqueProtocol k` returns `true`. -/
theorem oddCliqueProtocol_top_eq_true (k : ℕ) :
    (oddCliqueProtocol k).run (majorityUpdate (⊤ : SimpleGraph (Fin (2 * k + 1))).toDigraph) =
      true := (oddCliqueProtocol_toDigraph_eq_true_iff k ⊤).mpr rfl
/-- Exact observation budget of `oddCliqueProtocol k` on `K_{2k+1}`: `2 * k + 1` observations. -/
theorem oddCliqueProtocol_top_obsCount (k : ℕ) :
    (oddCliqueProtocol k).obsCount
      (majorityUpdate (⊤ : SimpleGraph (Fin (2 * k + 1))).toDigraph) = 2 * k + 1 :=
  ((oddCliqueProtocolAux_spec k _ (fun _ ↦ false) (2 * k + 1)).2.2.1
    (oddCliqueProtocol_top_eq_true k)).1
/-- Quadratic intervention budget of `oddCliqueProtocol k` on `K_{2k+1}`: at most `(2 * k + 1)^2`
interventions from any initial labeling `init`. -/
theorem oddCliqueProtocol_top_intCount_le (k : ℕ) (init : Fin (2 * k + 1) → Bool) :
    (oddCliqueProtocol k).intCount
      (majorityUpdate (⊤ : SimpleGraph (Fin (2 * k + 1))).toDigraph) init ≤ (2 * k + 1) ^ 2 :=
  oddCliqueProtocol_intCount_le k _ init
/-- `oddCliqueProtocol k` rejects any 1-missing-edge graph
`(⊤ : SimpleGraph (Fin (2 * k + 1))).deleteEdges {s(u, v)}`. -/
theorem oddCliqueProtocol_deleteEdge_eq_false (k : ℕ) {u v : Fin (2 * k + 1)} (huv : u ≠ v) :
    (oddCliqueProtocol k).run
      (majorityUpdate ((⊤ : SimpleGraph (Fin (2 * k + 1))).deleteEdges {s(u, v)}).toDigraph) =
      false :=
  Bool.eq_false_iff.mpr fun htrue ↦ by
    have heq := (oddCliqueProtocol_toDigraph_eq_true_iff k _).mp htrue
    have hadj : ((⊤ : SimpleGraph (Fin (2 * k + 1))).deleteEdges {s(u, v)}).Adj u v := by
      rw [heq]; exact (SimpleGraph.top_adj u v).mpr huv
    simp [SimpleGraph.deleteEdges_adj] at hadj

/-- The triangular prism `K_6 \setminus C_6` on `Fin 6`: two vertices are adjacent iff they are
distinct and non-consecutive modulo `6`. -/
@[expose] def complCycle6 : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ¬ (v - u = 1 ∨ u - v = 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [or_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Decidability of adjacency in `complCycle6`. -/
instance instDecidableRelComplCycle6Adj : DecidableRel complCycle6.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ (v - u = 1 ∨ u - v = 1)))
@[simp, grind =] theorem complCycle6_adj (u v : Fin 6) :
    complCycle6.Adj u v ↔ u ≠ v ∧ ¬ (v - u = 1 ∨ u - v = 1) := .rfl
/-- `complCycle6` is not a clique (`complCycle6 ≠ ⊤`), as `0` and `1` are non-adjacent. -/
theorem complCycle6_ne_top : complCycle6 ≠ ⊤ := fun h ↦ by
  have h01 : complCycle6.Adj 0 1 := h ▸ (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 0 1)
  simp [complCycle6_adj] at h01
/-- **Single-rotation Windmill non-uniqueness counterexample**: although `complCycle6` is not a
clique, every vertex flips its opinion under `majorityUpdate` for all `6` rotations of
`windmillLabel 3`. -/
theorem complCycle6_passes_windmill (r v : Fin 6) :
    majorityUpdate complCycle6.toDigraph (windmillLabel 3 r) v = !(windmillLabel 3 r v) := by
  rw [majorityUpdate_def]; fin_cases r <;> fin_cases v <;> decide
/-- `windmillProtocol 3` returns `true` on the non-clique `complCycle6`. -/
theorem windmillProtocol_complCycle6_eq_true :
    (windmillProtocol 3 (by decide)).run (majorityUpdate complCycle6.toDigraph) = true :=
  (windmillProtocol_run_eq_true_iff_of_not (k := 3) (by decide) (majorityUpdate_not _)).mpr
    fun r ↦ funext (complCycle6_passes_windmill r)
end WindmillAndCliques
end Papers.arxiv_2601_07619
