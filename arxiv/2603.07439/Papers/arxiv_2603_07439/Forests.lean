module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   Daniel A. Jaume, "2-switch: transition and stability on forests and pseudoforests",
   arXiv:2603.07439 (v1), https://arxiv.org/abs/2603.07439. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07439.Defs

/-!
# T-Switches, F-Switches, and the Forest Transition Theorem

This module formalizes Sections 2 and 3 of `arXiv:2603.07439v3` (*2-switch: transition and
stability on forests and pseudoforests* by Victor N. Schvöllner, Adrián Pastine, and
Daniel A. Jaume), proving path characterizations of t-switches and f-switches, component-count
invariance on $\mathcal{F}(d)$, leaf-trimming lifting (`tauiL`), trimmable-leaf creation
(`ponerhojascompartidas`), connectedness of $\mathcal{F}(d)$ (`IPTT`), the explicit transition
algorithm (`forestTransitionAlg`), and sharp step and distance bounds (`transbosques`).

## Main declarations

- **Section 2 (`sectiontswitch`)**: `isTSwitch_iff_path`,
  `componentCount_eq_of_isAcyclic_of_hasDegreeSeq`, `isTree_of_isAcyclic_of_hasDegreeSeq`,
  `isFSwitch_of_not_reachable`, `isFSwitch_iff_same_component`, `isFSwitch_iff_path_of_reachable`,
  `isFSwitch_iff_not_reachable_or_path`.
- **Section 3 (`sectionFTT`)**: `tauiL`, `ponerhojascompartidas`, `exists_fSwitchSeq`,
  `forestRealizationGraph_preconnected`, `forestRealizationGraph_connected`, `IPTT`, `etaneq1`,
  `iteratedCore`, `forestTransitionAlg`, `forestTransitionAlg_spec`,
  `forestTransitionAlg_length_le_iteratedCore`, `forestTransitionAlg_length_le`,
  `transbosques_iteratedCore`, `transbosques`, `transbosques_of_disjoint`.

## Source correspondence

- Section 2 (`\label{sectiontswitch}`, L328–405): t-switch and f-switch characterizations and
  equal component count across $\mathcal{F}(d)$.
- Section 3 (`\label{sectionFTT}`, L407–538): Lemmas `\ref{tauiL}`, `\ref{ponerhojascompartidas}`,
  and `\ref{etaneq1}`, Theorem `\ref{IPTT}`, Algorithm `\ref{algtrans}`, and Theorem
  `\ref{transbosques}`.

## Formalization Notes

Theorem `\ref{transbosques}` (L503–530) claims $|E(F') \cap E(F_i)| \ge |E(F') \cap E(F_{i-1})|
+ 1$, which fails when internal shared edges separate non-trimmable leaves (even on 8-vertex
trees with $\mathrm{dist}_{\mathcal{F}(d)}(T_1, T_2) = 3 > |E(T_2) \setminus E(T_1)| - 1 = 2$).
We prove $\mathrm{dist}_{\mathcal{F}(d)}(F, F') \le |E(F'[\mathrm{iteratedCore}(F, F')])| - 1
\le |E(F')| - 1$ for $F \neq F'$, recovering $|E(F') \setminus E(F)| - 1$ when no shared edges
remain in `iteratedCore F F'` (in particular when $E(F) \cap E(F') = \varnothing$).
-/

public section

namespace Papers.arxiv_2603_07439

open SimpleGraph

/-! ### 1. Degree-Sum, Edge-Count, and Constrained Walk Preliminaries -/

section Preliminaries

variable {V : Type*}

lemma isConstrainedSwitchSeq_isAcyclic_cons (F F' : SimpleGraph V) (τ : TwoSwitch V)
    (θ : List (TwoSwitch V)) :
    IsConstrainedSwitchSeq SimpleGraph.IsAcyclic F F' (τ :: θ) ↔
      IsFSwitch τ F ∧ IsConstrainedSwitchSeq SimpleGraph.IsAcyclic (τ.apply F) F' θ := by
  rw [isConstrainedSwitchSeq_cons, isFSwitch_iff]
  exact ⟨fun ⟨hF, hτ, hθ⟩ ↦ ⟨⟨hF, hτ, hθ.left⟩, hθ⟩, fun ⟨⟨hF, hτ, _⟩, hθ⟩ ↦ ⟨hF, hτ, hθ⟩⟩

/-- Every constrained 2-switch sequence between realizations in `constrainedRealizationGraph d P`
induces a walk of the exact same length. -/
theorem IsConstrainedSwitchSeq.exists_walk_length_eq [Finite V] {d : V → ℕ}
    {P : SimpleGraph V → Prop} {G H : ConstrainedRealization d P} {θ : List (TwoSwitch V)}
    (hθ : IsConstrainedSwitchSeq P G.1.1 H.1.1 θ) :
    ∃ w : (constrainedRealizationGraph d P).Walk G H, w.length = θ.length := by
  induction θ generalizing G with
  | nil =>
    cases Subtype.ext (Subtype.ext ((isConstrainedSwitchSeq_nil P _ _).mp hθ).2)
    exact ⟨.nil, rfl⟩
  | cons τ θ ih =>
    rcases (isConstrainedSwitchSeq_cons P _ _ τ θ).mp hθ with ⟨_, hτ, hrest⟩
    let G' : ConstrainedRealization d P := ⟨⟨τ.apply G.1.1, τ.hasDegreeSeq_apply G.1.2⟩, hrest.left⟩
    have hadj : (constrainedRealizationGraph d P).Adj G G' :=
      (constrainedRealizationGraph_adj d P G G').mpr ((adjByTwoSwitch_iff _ _).mpr ⟨τ, hτ, rfl⟩)
    obtain ⟨w, hw⟩ := ih (G := G') hrest
    exact ⟨.cons hadj w, by simp [hw]⟩

theorem IsConstrainedSwitchSeq.reachable_constrainedRealizationGraph [Finite V] {d : V → ℕ}
    {P : SimpleGraph V → Prop} {G H : ConstrainedRealization d P} {θ : List (TwoSwitch V)}
    (hθ : IsConstrainedSwitchSeq P G.1.1 H.1.1 θ) :
    (constrainedRealizationGraph d P).Reachable G H :=
  (hθ.exists_walk_length_eq).choose.reachable

theorem IsConstrainedSwitchSeq.dist_le_length [Finite V] {d : V → ℕ}
    {P : SimpleGraph V → Prop} {G H : ConstrainedRealization d P} {θ : List (TwoSwitch V)}
    (hθ : IsConstrainedSwitchSeq P G.1.1 H.1.1 θ) :
    (constrainedRealizationGraph d P).dist G H ≤ θ.length := by
  obtain ⟨w, hw⟩ := hθ.exists_walk_length_eq
  exact hw ▸ SimpleGraph.dist_le w

/-- Handshaking identity in terms of `HasDegreeSeq` and `edgeSet.ncard`. -/
theorem HasDegreeSeq.two_mul_ncard_edgeSet [Fintype V] {d : V → ℕ} {G : SimpleGraph V}
    (hd : HasDegreeSeq d G) : 2 * G.edgeSet.ncard = ∑ v : V, d v := by
  classical
  have hdeg := (hasDegreeSeq_iff_degree d G).mp hd
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_congr rfl fun v _ ↦ hdeg v

/-- Any two finite realizations of the same degree sequence have the same number of edges. -/
theorem ncard_edgeSet_eq_of_hasDegreeSeq [Finite V] {d : V → ℕ} {G H : SimpleGraph V}
    (hG : HasDegreeSeq d G) (hH : HasDegreeSeq d H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  have : Fintype V := Fintype.ofFinite V
  have h1 := hG.two_mul_ncard_edgeSet
  have h2 := hH.two_mul_ncard_edgeSet
  omega

end Preliminaries

/-! ### 2. T-Switches, Component Counts on $\mathcal{F}(d)$, and F-Switches -/

section TSwitchAndFSwitch

variable {V : Type*}

/-- Any two finite forests with the same degree sequence have the same number of connected
components (Section 2, L362–363). -/
theorem componentCount_eq_of_isAcyclic_of_hasDegreeSeq [Finite V] {d : V → ℕ}
    {F₁ F₂ : SimpleGraph V} (hF₁ : F₁.IsAcyclic) (hF₂ : F₂.IsAcyclic)
    (hd₁ : HasDegreeSeq d F₁) (hd₂ : HasDegreeSeq d F₂) :
    componentCount F₁ = componentCount F₂ := by
  have h1 := hF₁.ncard_edgeSet_add_card_connectedComponent
  have h2 := hF₂.ncard_edgeSet_add_card_connectedComponent
  have he := ncard_edgeSet_eq_of_hasDegreeSeq hd₁ hd₂
  rw [componentCount_def, componentCount_def]; omega

/-- If `d` is the degree sequence of a tree, then every forest realizing `d` is also a tree
(Section 2, L364). -/
theorem isTree_of_isAcyclic_of_hasDegreeSeq [Finite V] {d : V → ℕ}
    {F₁ F₂ : SimpleGraph V} (hF₁ : F₁.IsTree) (hF₂ : F₂.IsAcyclic)
    (hd₁ : HasDegreeSeq d F₁) (hd₂ : HasDegreeSeq d F₂) :
    F₂.IsTree := by
  rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card] at hF₁ ⊢
  exact ⟨hF₂, ncard_edgeSet_eq_of_hasDegreeSeq hd₂ hd₁ ▸ hF₁.2⟩

private lemma reachable_sup_edge_cases {G : SimpleGraph V} {x y u v : V}
    (hr : (G ⊔ SimpleGraph.edge x y).Reachable u v) :
    G.Reachable u v ∨ (G.Reachable u x ∧ G.Reachable y v) ∨
      (G.Reachable u y ∧ G.Reachable x v) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact Or.inl .rfl
  | @cons a m b hadj _ ih =>
    rcases hadj with hadjG | hadjE
    · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hadjG.reachable.trans h1)
      · exact Or.inr (Or.inl ⟨hadjG.reachable.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hadjG.reachable.trans h1, h2⟩)
    · rcases (edge_adj x y a m).mp hadjE with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl ⟨.rfl, h1⟩)
        · exact Or.inr (Or.inl ⟨.rfl, h2⟩)
        · exact Or.inl h2
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inr ⟨.rfl, h1⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨.rfl, h2⟩)

private lemma reachable_deleteEdges_or_endpoint {G : SimpleGraph V} {S : Set (Sym2 V)}
    {u v : V} (hr : G.Reachable u v) :
    (G.deleteEdges S).Reachable u v ∨ ∃ x y : V, s(x, y) ∈ S ∧ (G.deleteEdges S).Reachable u x := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact Or.inl .rfl
  | @cons a m b hadj _ ih =>
    by_cases hmem : s(a, m) ∈ S
    · exact Or.inr ⟨a, m, hmem, .rfl⟩
    · have hadj' : (G.deleteEdges S).Adj a m := deleteEdges_adj.mpr ⟨hadj, hmem⟩
      exact ih.imp (hadj'.reachable.trans ·) fun ⟨x, y, hs, hux⟩ ↦
        ⟨x, y, hs, hadj'.reachable.trans hux⟩

private lemma reachable_deleteEdges_singleton_cases {G : SimpleGraph V} {x y u v : V}
    (hr : G.Reachable u v) :
    (G.deleteEdges {s(x, y)}).Reachable u v ∨
      (G.deleteEdges {s(x, y)}).Reachable u x ∨ (G.deleteEdges {s(x, y)}).Reachable u y := by
  rcases reachable_deleteEdges_or_endpoint (S := {s(x, y)}) hr with h1 | ⟨p, q, hpq, hup⟩
  · exact Or.inl h1
  · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hpq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl hup)
    · exact Or.inr (Or.inr hup)

private lemma not_reachable_deleteEdges_of_adj {F : SimpleGraph V} {S : Set (Sym2 V)} {x y : V}
    (hF : F.IsAcyclic) (hxy : F.Adj x y) (hmem : s(x, y) ∈ S) :
    ¬ (F.deleteEdges S).Reachable x y := by
  have hbr := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hF hxy)
  refine fun hr ↦ hbr (hr.mono fun u v h ↦ ?_)
  exact deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp h).1,
    fun h1 ↦ (deleteEdges_adj.mp h).2 ((Set.mem_singleton_iff.mp h1) ▸ hmem)⟩

private lemma not_reachable_deleted_ab {F : SimpleGraph V} {τ : TwoSwitch V}
    (hF : F.IsAcyclic) (hτ : τ.IsValid F) :
    ¬ (F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).Reachable τ.a τ.b :=
  not_reachable_deleteEdges_of_adj hF ((τ.isValid_iff F).mp hτ).2.2.2.2.2.2.1 (Or.inl rfl)

private lemma not_reachable_deleted_cd {F : SimpleGraph V} {τ : TwoSwitch V}
    (hF : F.IsAcyclic) (hτ : τ.IsValid F) :
    ¬ (F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).Reachable τ.c τ.d :=
  not_reachable_deleteEdges_of_adj hF ((τ.isValid_iff F).mp hτ).2.2.2.2.2.2.2.1 (Or.inr rfl)

private lemma not_both_cross_reachable_deleted {F : SimpleGraph V} {τ : TwoSwitch V}
    (hF : F.IsAcyclic) (hτ : τ.IsValid F) :
    ¬ ((F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).Reachable τ.b τ.c ∧
        (F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).Reachable τ.a τ.d) := by
  rintro ⟨hbc, had⟩
  rcases (τ.isValid_iff F).mp hτ with ⟨_, hac_ne, had_ne, _, _, _, hab, hcd, _, _⟩
  have hne : s(τ.c, τ.d) ≠ s(τ.a, τ.b) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hac_ne h1.symm; exact had_ne h2.symm]
  have hle : F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)} ≤ F.deleteEdges {s(τ.a, τ.b)} :=
    fun _ _ h ↦ deleteEdges_adj.mpr
      ⟨(deleteEdges_adj.mp h).1, fun h1 ↦ (deleteEdges_adj.mp h).2 (Or.inl h1)⟩
  have hcd₁ : (F.deleteEdges {s(τ.a, τ.b)}).Adj τ.c τ.d := deleteEdges_adj.mpr ⟨hcd, hne⟩
  exact not_reachable_deleteEdges_of_adj hF hab (Set.mem_singleton _)
    ((had.mono hle).trans (hcd₁.symm.reachable.trans (hbc.symm.mono hle)))

private lemma isAcyclic_apply_iff {F : SimpleGraph V} {τ : TwoSwitch V}
    (hF : F.IsAcyclic) (hτ : τ.IsValid F) :
    (τ.apply F).IsAcyclic ↔
      ¬ (F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).Reachable τ.a τ.c ∧
      ¬ (F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).Reachable τ.b τ.d := by
  let F₀ := F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
  rcases (τ.isValid_iff F).mp hτ with ⟨hab, hac, _, hbc, hbd, _, _, _, nac, nbd⟩
  have hF₀ : F₀.IsAcyclic := hF.anti (deleteEdges_le _)
  have hnac₀ : ¬ F₀.Adj τ.a τ.c := fun h ↦ nac (deleteEdges_le _ h)
  have hne_ac_bd : s(τ.b, τ.d) ≠ s(τ.a, τ.c) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hab h1.symm; exact hbc h1]
  have hnbd₁ : ¬ (F₀ ⊔ SimpleGraph.edge τ.a τ.c).Adj τ.b τ.d := by
    rw [sup_adj, edge_adj]
    rintro (h1 | ⟨h1, _⟩)
    · exact nbd (deleteEdges_le _ h1)
    · exact hne_ac_bd (Sym2.eq_iff.mpr h1)
  rw [τ.apply_of_isValid hτ, isAcyclic_sup_fromEdgeSet_iff, isAcyclic_sup_fromEdgeSet_iff]
  have h1 : (F₀.Reachable τ.a τ.c → τ.a = τ.c ∨ F₀.Adj τ.a τ.c) ↔ ¬ F₀.Reachable τ.a τ.c := by
    simp [hac, hnac₀]
  have h2 : ((F₀ ⊔ SimpleGraph.edge τ.a τ.c).Reachable τ.b τ.d →
      τ.b = τ.d ∨ (F₀ ⊔ SimpleGraph.edge τ.a τ.c).Adj τ.b τ.d) ↔
      ¬ (F₀ ⊔ SimpleGraph.edge τ.a τ.c).Reachable τ.b τ.d := by
    simp [hbd, hnbd₁]
  rw [h1, h2]
  refine ⟨fun ⟨⟨_, hnac_r⟩, hnbd_r⟩ ↦ ⟨hnac_r, fun hr ↦ hnbd_r (hr.mono le_sup_left)⟩, ?_⟩
  rintro ⟨hnac_r, hnbd_r⟩
  refine ⟨⟨hF₀, hnac_r⟩, fun hr ↦ ?_⟩
  rcases reachable_sup_edge_cases hr with hr₀ | ⟨hba, _⟩ | ⟨hbc_r, had_r⟩
  · exact hnbd_r hr₀
  · exact not_reachable_deleted_ab hF hτ hba.symm
  · exact not_both_cross_reachable_deleted hF hτ ⟨hbc_r, had_r⟩

/-- Two edges in distinct connected components of `G` automatically form a valid 2-switch
(Section 2, L386). -/
theorem isValid_of_adj_of_not_reachable {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d) (hnr : ¬ G.Reachable a c) :
    (⟨a, b, c, d⟩ : TwoSwitch V).IsValid G := by
  rw [TwoSwitch.isValid_iff]; dsimp only
  refine ⟨hab.ne, fun h ↦ hnr (h ▸ .rfl), fun h ↦ hnr (h ▸ hcd.symm.reachable),
    fun h ↦ hnr (h ▸ hab.reachable), fun h ↦ hnr (hab.reachable.trans (h ▸ hcd.symm.reachable)),
    hcd.ne, hab, hcd, fun hac ↦ hnr hac.reachable,
    fun hbd ↦ hnr (hab.reachable.trans (hbd.reachable.trans hcd.symm.reachable))⟩

/-- A valid 2-switch between edges in different connected components of a forest is always an
f-switch (Section 2, item 2, L386). -/
theorem isFSwitch_of_not_reachable {F : SimpleGraph V} {τ : TwoSwitch V}
    (hF : F.IsAcyclic) (hτ : τ.IsValid F) (hnr : ¬ F.Reachable τ.a τ.c) :
    IsFSwitch τ F := by
  rw [isFSwitch_iff, isAcyclic_apply_iff hF hτ]
  rcases (τ.isValid_iff F).mp hτ with ⟨_, _, _, _, _, _, hab, hcd, _, _⟩
  exact ⟨hF, hτ, fun hr ↦ hnr (hr.mono (deleteEdges_le _)),
    fun hr ↦ hnr (hab.reachable.trans ((hr.mono (deleteEdges_le _)).trans hcd.symm.reachable))⟩

/-- Any two edges in distinct connected components of a forest form an f-switch. -/
theorem isFSwitch_mk_of_adj_of_not_reachable {F : SimpleGraph V} {a b c d : V}
    (hF : F.IsAcyclic) (hab : F.Adj a b) (hcd : F.Adj c d) (hnr : ¬ F.Reachable a c) :
    IsFSwitch ⟨a, b, c, d⟩ F :=
  isFSwitch_of_not_reachable hF (isValid_of_adj_of_not_reachable hab hcd hnr) hnr

private lemma deleted_reachable_bc_iff_exists_path_ad {F : SimpleGraph V} {τ : TwoSwitch V}
    (hF : F.IsAcyclic) (hτ : τ.IsValid F) :
    (F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).Reachable τ.b τ.c ↔
      ∃ p : F.Path τ.a τ.d, τ.b ∈ p.1.support ∧ τ.c ∈ p.1.support := by
  classical
  have hnab := not_reachable_deleted_ab hF hτ
  have hncd := not_reachable_deleted_cd hF hτ
  rcases τ with ⟨a, b, c, d⟩
  rcases (TwoSwitch.isValid_iff ⟨a, b, c, d⟩ F).mp hτ with ⟨_, hac, had, _, hbd, _, eab, ecd, _, _⟩
  dsimp only at hnab hncd hac had hbd eab ecd ⊢
  constructor
  · intro hr
    obtain ⟨q, hq⟩ := hr.exists_isPath
    have ha_not : a ∉ q.support := fun ha ↦ hnab (q.takeUntil a ha).reachable.symm
    have hd_not : d ∉ q.support := fun hd ↦ hncd (hr.symm.trans (q.takeUntil d hd).reachable)
    let qF : F.Walk b c := q.mapLe (deleteEdges_le _)
    have hqF_supp : qF.support = q.support := by simp [qF]
    have hp₁ : (qF.concat ecd).IsPath :=
      (Walk.isPath_def _ |>.mpr (hqF_supp ▸ hq.support_nodup)).concat (hqF_supp ▸ hd_not) ecd
    have ha_not' : a ∉ (qF.concat ecd).support := by
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton]
      rintro (ha | rfl) <;> [exact ha_not (hqF_supp ▸ ha); exact had rfl]
    exact ⟨⟨.cons eab (qF.concat ecd), hp₁.cons ha_not'⟩, by simp,
      by simp [Walk.support_concat, qF.end_mem_support]⟩
  · rintro ⟨⟨p, hp⟩, hb_mem, hc_mem⟩
    cases p with
    | nil => exact absurd rfl had
    | @cons _ w _ hadj₁ r =>
      have hbw : b = w := by simpa using hF.eq_snd_of_adj_start hp eab hb_mem
      subst hbw
      have ha_not_r : a ∉ r.support := ((Walk.cons_isPath_iff hadj₁ r).mp hp).2
      have hc_mem_r : c ∈ r.support := (List.mem_cons.mp hc_mem).resolve_left (hac ·.symm)
      let s := r.reverse
      have hs_path : s.IsPath := hp.of_cons.reverse
      have hc_mem_s : c ∈ s.support := by simpa [s, Walk.support_reverse] using hc_mem_r
      have ha_not_s : a ∉ s.support := by simpa [s, Walk.support_reverse] using ha_not_r
      cases hs_eq : s with
      | nil => exact absurd rfl hbd.symm
      | @cons _ w' _ hadj₂ t =>
        have hs_path' : (Walk.cons hadj₂ t).IsPath := hs_eq ▸ hs_path
        have hcw : c = w' := by
          simpa using hF.eq_snd_of_adj_start hs_path' ecd.symm (hs_eq ▸ hc_mem_s)
        subst hcw
        have ha_not_t : a ∉ t.support := fun h ↦ (hs_eq ▸ ha_not_s) (List.mem_cons_of_mem _ h)
        have hd_not_t : d ∉ t.support := ((Walk.cons_isPath_iff hadj₂ t).mp hs_path').2
        refine (t.toDeleteEdges _ fun e he hmem ↦ ?_).reachable.symm
        rcases hmem with rfl | rfl
        · exact ha_not_t (t.fst_mem_support_of_mem_edges he)
        · exact hd_not_t (t.snd_mem_support_of_mem_edges he)

private lemma deleted_reachable_ad_iff_exists_path_bc {F : SimpleGraph V} {τ : TwoSwitch V}
    (hF : F.IsAcyclic) (hτ : τ.IsValid F) :
    (F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).Reachable τ.a τ.d ↔
      ∃ p : F.Path τ.b τ.c, τ.a ∈ p.1.support ∧ τ.d ∈ p.1.support := by
  rcases (τ.isValid_iff F).mp hτ with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  have hτ' : (⟨τ.b, τ.a, τ.d, τ.c⟩ : TwoSwitch V).IsValid F := by
    rw [TwoSwitch.isValid_iff]; dsimp only
    exact ⟨hab.symm, hbd, hbc, had, hac, hcd.symm, eab.symm, ecd.symm, nbd, nac⟩
  have hset : ({s(τ.b, τ.a), s(τ.d, τ.c)} : Set (Sym2 V)) = {s(τ.a, τ.b), s(τ.c, τ.d)} := by
    simp [Sym2.eq_swap]
  simpa [hset] using deleted_reachable_bc_iff_exists_path_ad hF hτ'

private lemma deleted_four_cases_of_reachable {F : SimpleGraph V} {τ : TwoSwitch V}
    (hτ : τ.IsValid F) (hr : F.Reachable τ.a τ.c) :
    let F₀ := F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
    F₀.Reachable τ.a τ.c ∨ F₀.Reachable τ.a τ.d ∨
      F₀.Reachable τ.b τ.c ∨ F₀.Reachable τ.b τ.d := by
  intro F₀
  rcases (τ.isValid_iff F).mp hτ with ⟨_, hac, had, _, _, _, _, ecd, _, _⟩
  let F₁ := F.deleteEdges {s(τ.a, τ.b)}
  have hF₀_eq : F₁.deleteEdges {s(τ.c, τ.d)} = F₀ := by
    rw [deleteEdges_deleteEdges, Set.union_singleton, Set.pair_comm]
  have hne : s(τ.c, τ.d) ≠ s(τ.a, τ.b) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hac h1.symm; exact had h2.symm]
  have hecd₁ : F₁.Adj τ.c τ.d := deleteEdges_adj.mpr ⟨ecd, hne⟩
  rcases reachable_deleteEdges_singleton_cases (x := τ.a) (y := τ.b) hr.symm with h1 | h1 | hcb₁
  · rcases reachable_deleteEdges_singleton_cases (x := τ.c) (y := τ.d) h1.symm with h0 | h0 | h0
    · exact Or.inl (hF₀_eq ▸ h0)
    · exact Or.inl (hF₀_eq ▸ h0)
    · exact Or.inr (Or.inl (hF₀_eq ▸ h0))
  · rcases reachable_deleteEdges_singleton_cases (x := τ.c) (y := τ.d) h1.symm with h0 | h0 | h0
    · exact Or.inl (hF₀_eq ▸ h0)
    · exact Or.inl (hF₀_eq ▸ h0)
    · exact Or.inr (Or.inl (hF₀_eq ▸ h0))
  · rcases reachable_deleteEdges_singleton_cases (x := τ.c) (y := τ.d)
        (hcb₁.symm.trans hecd₁.reachable) with h0 | h0 | h0
    · exact Or.inr (Or.inr (Or.inr (hF₀_eq ▸ h0)))
    · exact Or.inr (Or.inr (Or.inl (hF₀_eq ▸ h0)))
    · exact Or.inr (Or.inr (Or.inr (hF₀_eq ▸ h0)))

/-- Path characterization of f-switches when `τ.a` and `τ.c` lie in the same connected component
of `F` (Section 2, item 1, L384). -/
theorem isFSwitch_iff_path_of_reachable {F : SimpleGraph V} {τ : TwoSwitch V}
    (hF : F.IsAcyclic) (hτ : τ.IsValid F) (hr : F.Reachable τ.a τ.c) :
    IsFSwitch τ F ↔
      (∃ p : F.Path τ.a τ.d, τ.b ∈ p.1.support ∧ τ.c ∈ p.1.support) ∨
        (∃ p : F.Path τ.b τ.c, τ.a ∈ p.1.support ∧ τ.d ∈ p.1.support) := by
  rw [isFSwitch_iff, isAcyclic_apply_iff hF hτ,
    ← deleted_reachable_bc_iff_exists_path_ad hF hτ,
    ← deleted_reachable_ad_iff_exists_path_bc hF hτ]
  have hnab := not_reachable_deleted_ab hF hτ
  have hncd := not_reachable_deleted_cd hF hτ
  refine ⟨fun ⟨_, _, hnac, hnbd⟩ ↦ ?_, ?_⟩
  · rcases deleted_four_cases_of_reachable hτ hr with h1 | h2 | h3 | h4
    · exact absurd h1 hnac
    · exact Or.inr h2
    · exact Or.inl h3
    · exact absurd h4 hnbd
  · rintro (hbc | had)
    · exact ⟨hF, hτ, fun hac ↦ hnab (hac.trans hbc.symm), fun hbd ↦ hncd (hbc.symm.trans hbd)⟩
    · exact ⟨hF, hτ, fun hac ↦ hncd (hac.symm.trans had), fun hbd ↦ hnab (had.trans hbd.symm)⟩

/-- Complete characterization of f-switches on any forest `F` (Section 2, L382–387). -/
theorem isFSwitch_iff_not_reachable_or_path {F : SimpleGraph V} {τ : TwoSwitch V}
    (hF : F.IsAcyclic) (hτ : τ.IsValid F) :
    IsFSwitch τ F ↔
      ¬ F.Reachable τ.a τ.c ∨
        (∃ p : F.Path τ.a τ.d, τ.b ∈ p.1.support ∧ τ.c ∈ p.1.support) ∨
        (∃ p : F.Path τ.b τ.c, τ.a ∈ p.1.support ∧ τ.d ∈ p.1.support) := by
  by_cases hr : F.Reachable τ.a τ.c
  · rw [isFSwitch_iff_path_of_reachable hF hτ hr]
    exact ⟨Or.inr, fun h ↦ h.elim (absurd hr) id⟩
  · exact ⟨fun _ ↦ Or.inl hr, fun _ ↦ isFSwitch_of_not_reachable hF hτ hr⟩

private lemma connected_apply_of_isTree_of_isFSwitch {T : SimpleGraph V} {τ : TwoSwitch V}
    (hT : T.IsTree) (hτ : τ.IsValid T) (hF : IsFSwitch τ T) :
    (τ.apply T).Connected := by
  have : Nonempty V := hT.connected.nonempty
  let F₀ := T.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
  have hle : F₀ ≤ τ.apply T := τ.apply_of_isValid hτ ▸ le_sup_of_le_left le_sup_left
  have hac' : (τ.apply T).Adj τ.a τ.c := by simp [τ.adj_apply_of_isValid hτ]
  have hbd' : (τ.apply T).Adj τ.b τ.d := by simp [τ.adj_apply_of_isValid hτ]
  have hcore : F₀.Reachable τ.b τ.c ∨ F₀.Reachable τ.a τ.d := by
    have hp := (isFSwitch_iff_path_of_reachable hT.isAcyclic hτ (hT.connected τ.a τ.c)).mp hF
    rwa [← deleted_reachable_bc_iff_exists_path_ad hT.isAcyclic hτ,
      ← deleted_reachable_ad_iff_exists_path_bc hT.isAcyclic hτ] at hp
  have hall_to_a : ∀ z ∈ ({τ.a, τ.b, τ.c, τ.d} : Set V), (τ.apply T).Reachable z τ.a := by
    rcases hcore with hbc | had
    · have hcb' := hbc.symm.mono hle
      rintro z (rfl | rfl | rfl | rfl)
      · exact .rfl
      · exact hcb'.symm.trans hac'.symm.reachable
      · exact hac'.symm.reachable
      · exact hbd'.symm.reachable.trans (hcb'.symm.trans hac'.symm.reachable)
    · have had' := had.mono hle
      rintro z (rfl | rfl | rfl | rfl)
      · exact .rfl
      · exact hbd'.reachable.trans had'.symm
      · exact hac'.symm.reachable
      · exact had'.symm
  have hto_a : ∀ u : V, (τ.apply T).Reachable u τ.a := fun u ↦ by
    rcases reachable_deleteEdges_or_endpoint
        (S := {s(τ.a, τ.b), s(τ.c, τ.d)}) (hT.connected u τ.a) with hu | ⟨x, _, hxy, hux⟩
    · exact hu.mono hle
    · refine (hux.mono hle).trans (hall_to_a x ?_)
      rcases hxy with h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  exact ⟨fun u v ↦ (hto_a u).trans (hto_a v).symm⟩

/-- **Path characterization of t-switches** (Section 2, L334–359): a valid 2-switch `τ` on a tree
`T` is a t-switch if and only if either the unique path in `T` between `τ.a` and `τ.d` passes
through `τ.b` and `τ.c`, or the unique path in `T` between `τ.b` and `τ.c` passes through `τ.a`
and `τ.d`. -/
theorem isTSwitch_iff_path {T : SimpleGraph V} {τ : TwoSwitch V}
    (hT : T.IsTree) (hτ : τ.IsValid T) :
    IsTSwitch τ T ↔
      (∃ p : T.Path τ.a τ.d, τ.b ∈ p.1.support ∧ τ.c ∈ p.1.support) ∨
        (∃ p : T.Path τ.b τ.c, τ.a ∈ p.1.support ∧ τ.d ∈ p.1.support) := by
  rw [← isFSwitch_iff_path_of_reachable hT.isAcyclic hτ (hT.connected τ.a τ.c),
    isTSwitch_iff, isFSwitch_iff]
  refine ⟨fun ⟨_, _, hT'⟩ ↦ ⟨hT.isAcyclic, hτ, hT'.isAcyclic⟩, fun hF ↦ ⟨hT, hτ, ?_⟩⟩
  exact ⟨connected_apply_of_isTree_of_isFSwitch hT hτ ((isFSwitch_iff τ T).mpr hF), hF.2.2⟩

/-- Same-component characterization of f-switches on any connected component `C` containing all
four active vertices of `τ` (Section 2, item 1, L384). -/
theorem isFSwitch_iff_isTSwitch_induce_supp {F : SimpleGraph V} {τ : TwoSwitch V}
    (hF : F.IsAcyclic) (hτ : τ.IsValid F) {C : F.ConnectedComponent}
    (ha : τ.a ∈ C.supp) (hb : τ.b ∈ C.supp) (hc : τ.c ∈ C.supp) (hd : τ.d ∈ C.supp) :
    IsFSwitch τ F ↔
      IsTSwitch ⟨⟨τ.a, ha⟩, ⟨τ.b, hb⟩, ⟨τ.c, hc⟩, ⟨τ.d, hd⟩⟩ (F.induce C.supp) := by
  classical
  let τC : TwoSwitch C.supp := ⟨⟨τ.a, ha⟩, ⟨τ.b, hb⟩, ⟨τ.c, hc⟩, ⟨τ.d, hd⟩⟩
  have hτC : τC.IsValid (F.induce C.supp) := by
    rcases (τ.isValid_iff F).mp hτ with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
    rw [TwoSwitch.isValid_iff]
    exact ⟨Subtype.coe_ne_coe.mp hab, Subtype.coe_ne_coe.mp hac, Subtype.coe_ne_coe.mp had,
      Subtype.coe_ne_coe.mp hbc, Subtype.coe_ne_coe.mp hbd, Subtype.coe_ne_coe.mp hcd,
      eab, ecd, nac, nbd⟩
  have hTC : (F.induce C.supp).IsTree := hF.isTree_connectedComponent C
  rw [isFSwitch_iff_path_of_reachable hF hτ (C.reachable_of_mem_supp ha hc),
    isTSwitch_iff_path hTC hτC]
  have path_iff (u v x y : C.supp) :
      (∃ p : F.Path u.1 v.1, x.1 ∈ p.1.support ∧ y.1 ∈ p.1.support) ↔
      (∃ p : (F.induce C.supp).Path u v, x ∈ p.1.support ∧ y ∈ p.1.support) := by
    constructor
    · rintro ⟨⟨p, hp⟩, hx, hy⟩
      have hsupp : ∀ z ∈ p.support, z ∈ C.supp := fun z hz ↦
        (ConnectedComponent.mem_supp_iff C z).mpr
          ((ConnectedComponent.sound (p.takeUntil z hz).reachable.symm).trans
            ((ConnectedComponent.mem_supp_iff C u.1).mp u.2))
      let pC : (F.induce C.supp).Walk u v :=
        (p.induce C.supp hsupp).copy (Subtype.ext rfl) (Subtype.ext rfl)
      have hpC_map : pC.support.map Subtype.val = p.support := by simp [pC, Walk.support_induce]
      refine ⟨⟨pC, Walk.isPath_def _ |>.mpr
          ((List.nodup_map_iff Subtype.val_injective).mp (hpC_map.symm ▸ hp.support_nodup))⟩,
        (List.mem_map_of_injective Subtype.val_injective).mp (hpC_map.symm ▸ hx),
        (List.mem_map_of_injective Subtype.val_injective).mp (hpC_map.symm ▸ hy)⟩
    · rintro ⟨p, hx, hy⟩
      let pF : F.Path u.1 v.1 := p.mapEmbedding (Embedding.induce C.supp)
      have hpF : pF.1.support = p.1.support.map Subtype.val := by
        simpa [pF] using Walk.support_map (Embedding.induce C.supp).toHom p.1
      exact ⟨pF, hpF ▸ List.mem_map_of_mem hx, hpF ▸ List.mem_map_of_mem hy⟩
  exact or_congr (path_iff τC.a τC.d τC.b τC.c) (path_iff τC.b τC.c τC.a τC.d)

/-- If `τ.a` and `τ.c` lie in the same connected component `C` of a forest `F`, `τ` is an f-switch
on `F` if and only if its restriction to `F.induce C.supp` is a t-switch (Section 2, item 1,
L384). -/
theorem isFSwitch_iff_same_component {F : SimpleGraph V} {τ : TwoSwitch V}
    (hF : F.IsAcyclic) (hτ : τ.IsValid F) (hr : F.Reachable τ.a τ.c) :
    let C := F.connectedComponentMk τ.a
    IsFSwitch τ F ↔
      IsTSwitch
        ⟨⟨τ.a, (ConnectedComponent.mem_supp_iff C τ.a).mpr rfl⟩,
         ⟨τ.b, (ConnectedComponent.mem_supp_iff C τ.b).mpr
           (ConnectedComponent.sound ((τ.isValid_iff F).mp hτ).2.2.2.2.2.2.1.symm.reachable)⟩,
         ⟨τ.c, (ConnectedComponent.mem_supp_iff C τ.c).mpr (ConnectedComponent.sound hr.symm)⟩,
         ⟨τ.d, (ConnectedComponent.mem_supp_iff C τ.d).mpr (ConnectedComponent.sound
           (((τ.isValid_iff F).mp hτ).2.2.2.2.2.2.2.1.symm.reachable.trans hr.symm))⟩⟩
        (F.induce C.supp) :=
  isFSwitch_iff_isTSwitch_induce_supp hF hτ _ _ _ _

end TSwitchAndFSwitch

/-! ### 3. Trimmable Leaves, Forest Transition (`IPTT`), Algorithm 1, and Distance Bounds -/

section ForestTransition

universe u

private lemma adj_iff_of_mem_trimmableLeaves {V : Type*} {G H : SimpleGraph V} {ℓ : V}
    (hℓ : ℓ ∈ trimmableLeaves G H) (u : V) : G.Adj ℓ u ↔ H.Adj ℓ u := by
  rcases (mem_trimmableLeaves G H ℓ).mp hℓ with ⟨hG1, hH1, v, hGv, hHv⟩
  obtain ⟨w₁, hw₁⟩ := Set.ncard_eq_one.mp hG1
  obtain ⟨w₂, hw₂⟩ := Set.ncard_eq_one.mp hH1
  have hv₁ : v = w₁ := Set.mem_singleton_iff.mp (hw₁ ▸ (hGv : v ∈ G.neighborSet ℓ))
  have hv₂ : v = w₂ := Set.mem_singleton_iff.mp (hw₂ ▸ (hHv : v ∈ H.neighborSet ℓ))
  exact Set.ext_iff.mp (by rw [hw₁, hw₂, ← hv₁, ← hv₂] : G.neighborSet ℓ = H.neighborSet ℓ) u

private lemma subsingleton_neighborSet_of_mem_trimmableLeaves {V : Type*} {G H : SimpleGraph V}
    {ℓ : V} (hℓ : ℓ ∈ trimmableLeaves G H) : (G.neighborSet ℓ).Subsingleton := by
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp ((mem_trimmableLeaves G H ℓ).mp hℓ).1
  exact hw ▸ Set.subsingleton_singleton

private lemma isAcyclic_of_induce_of_subsingleton_neighborSet {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : (G.induce S).IsAcyclic)
    (hsub : ∀ x, x ∉ S → (G.neighborSet x).Subsingleton) : G.IsAcyclic := by
  classical
  intro v c hc
  have hsupp : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
    by_contra hzS
    have hc' : (c.rotate z hz).IsCycle := hc.rotate hz
    exact hc'.snd_ne_penultimate (hsub z hzS
      ((c.rotate z hz).adj_snd hc'.not_nil) ((c.rotate z hz).adj_penultimate hc'.not_nil).symm)
  refine hS (c.induce S hsupp) ((Walk.isCycle_map_iff_of_injective
    (f := (Embedding.induce S).toHom) Subtype.val_injective).mp ?_)
  rwa [Walk.map_induce]

private lemma lift_twoSwitch_isValid_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    (τ : TwoSwitch S) :
    (⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩ : TwoSwitch V).IsValid G ↔ τ.IsValid (G.induce S) := by
  rw [TwoSwitch.isValid_iff, TwoSwitch.isValid_iff]; dsimp only
  simp only [ne_eq, Subtype.ext_iff, induce_adj]

private lemma induce_apply_lift_twoSwitch {V : Type*} {G : SimpleGraph V} {S : Set V}
    {τ : TwoSwitch S} (hτ : τ.IsValid (G.induce S)) :
    (((⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩ : TwoSwitch V).apply G).induce S) = τ.apply (G.induce S) := by
  have hτV := (lift_twoSwitch_isValid_iff τ).mpr hτ
  ext ⟨u, hu⟩ ⟨v, hv⟩
  have sym2_sub (x y : S) : s(⟨u, hu⟩, ⟨v, hv⟩) = s(x, y) ↔ s(u, v) = s(x.1, y.1) := by
    simp only [Sym2.eq_iff, Subtype.ext_iff]
  rw [induce_adj, TwoSwitch.adj_apply_of_isValid hτV, TwoSwitch.adj_apply_of_isValid hτ,
    induce_adj]; dsimp only; simp only [ne_eq, sym2_sub]

private lemma adj_apply_lift_twoSwitch_of_notMem {V : Type*} {G : SimpleGraph V} {S : Set V}
    {τ : TwoSwitch S} (hτ : τ.IsValid (G.induce S)) {x : V} (hx : x ∉ S) (y : V) :
    ((⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩ : TwoSwitch V).apply G).Adj x y ↔ G.Adj x y := by
  have hne (p q : S) : s(x, y) ≠ s(p.1, q.1) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hx p.2; exact hx q.2]
  rw [TwoSwitch.adj_apply_of_isValid ((lift_twoSwitch_isValid_iff τ).mpr hτ)]; dsimp only
  simp [hne τ.a τ.b, hne τ.c τ.d, hne τ.a τ.c, hne τ.b τ.d]

private lemma lift_constrainedSwitchSeq_isAcyclic {V : Type*} {F F' : SimpleGraph V} {S : Set V}
    (hsub : ∀ x, x ∉ S → (F.neighborSet x).Subsingleton)
    (hsame : ∀ x, x ∉ S → ∀ y, F.Adj x y ↔ F'.Adj x y) {θ' : List (TwoSwitch S)}
    (hθ' : IsConstrainedSwitchSeq SimpleGraph.IsAcyclic (F.induce S) (F'.induce S) θ') :
    IsConstrainedSwitchSeq SimpleGraph.IsAcyclic F F'
      (θ'.map fun τ ↦ ⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩) := by
  induction θ' generalizing F with
  | nil =>
    rcases (isConstrainedSwitchSeq_nil SimpleGraph.IsAcyclic _ _).mp hθ' with ⟨hAcycS, heqS⟩
    rw [List.map_nil, isConstrainedSwitchSeq_nil]
    refine ⟨isAcyclic_of_induce_of_subsingleton_neighborSet hAcycS hsub, ?_⟩
    ext u v
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · exact Eq.to_iff (congrFun (congrFun (congrArg SimpleGraph.Adj heqS) ⟨u, hu⟩) ⟨v, hv⟩)
      · rw [adj_comm, hsame v hv u, adj_comm]
    · exact hsame u hu v
  | cons τ θ' ih =>
    rcases (isConstrainedSwitchSeq_cons SimpleGraph.IsAcyclic _ _ τ θ').mp hθ' with
      ⟨hAcycS, hτ, hrest⟩
    rw [List.map_cons, isConstrainedSwitchSeq_cons]
    refine ⟨isAcyclic_of_induce_of_subsingleton_neighborSet hAcycS hsub,
      (lift_twoSwitch_isValid_iff τ).mpr hτ, ih ?_ ?_ (induce_apply_lift_twoSwitch hτ ▸ hrest)⟩
    · exact fun x hx _ hy _ hz ↦ hsub x hx
        ((adj_apply_lift_twoSwitch_of_notMem hτ hx _).mp hy)
        ((adj_apply_lift_twoSwitch_of_notMem hτ hx _).mp hz)
    · exact fun x hx y ↦ (adj_apply_lift_twoSwitch_of_notMem hτ hx y).trans (hsame x hx y)

/-- **Lemma `\ref{tauiL}`** (Section 3, L418–427): any f-switch sequence transforming
`F.induce (trimmableLeaves F F')ᶜ` into `F'.induce (trimmableLeaves F F')ᶜ` lifts to an f-switch
sequence of the same length transforming `F` into `F'`. -/
theorem tauiL {V : Type*} {F F' : SimpleGraph V}
    {θ' : List (TwoSwitch ↑(trimmableLeaves F F')ᶜ)}
    (hθ' : IsConstrainedSwitchSeq SimpleGraph.IsAcyclic
      (F.induce (trimmableLeaves F F')ᶜ) (F'.induce (trimmableLeaves F F')ᶜ) θ') :
    IsConstrainedSwitchSeq SimpleGraph.IsAcyclic F F'
      (θ'.map fun τ ↦ ⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩) :=
  lift_constrainedSwitchSeq_isAcyclic
    (fun _ hx ↦ subsingleton_neighborSet_of_mem_trimmableLeaves (not_not.mp hx))
    (fun _ hx y ↦ adj_iff_of_mem_trimmableLeaves (not_not.mp hx) y) hθ'

private noncomputable def trimmedDegreeSeq {V : Type*} (F F' : SimpleGraph V) :
    ↑(trimmableLeaves F F')ᶜ → ℕ :=
  fun u ↦ ((F.induce (trimmableLeaves F F')ᶜ).neighborSet u).ncard

private lemma hasDegreeSeq_trimmedDegreeSeq_left {V : Type*} (F F' : SimpleGraph V) :
    HasDegreeSeq (trimmedDegreeSeq F F') (F.induce (trimmableLeaves F F')ᶜ) :=
  (hasDegreeSeq_iff _ _).mpr fun _ ↦ rfl

private lemma ncard_neighborSet_induce_eq_inter {V : Type*} (G : SimpleGraph V) (S : Set V)
    (u : S) : ((G.induce S).neighborSet u).ncard = (G.neighborSet u.1 ∩ S).ncard := by
  have himg : Subtype.val '' ((G.induce S).neighborSet u) = G.neighborSet u.1 ∩ S := by
    ext x; simp only [Set.mem_image, mem_neighborSet, induce_adj, Set.mem_inter_iff]
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨hw, w.2⟩, fun ⟨hx, hxS⟩ ↦ ⟨⟨x, hxS⟩, hx, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma hasDegreeSeq_trimmedDegreeSeq_right {V : Type*} [Finite V] {d : V → ℕ}
    {F F' : SimpleGraph V} (hd : HasDegreeSeq d F) (hd' : HasDegreeSeq d F') :
    HasDegreeSeq (trimmedDegreeSeq F F') (F'.induce (trimmableLeaves F F')ᶜ) := by
  rw [hasDegreeSeq_iff]; intro u
  let Λ := trimmableLeaves F F'
  have split (G : SimpleGraph V) (hG : HasDegreeSeq d G) :
      (G.neighborSet u.1 ∩ Λᶜ).ncard + (G.neighborSet u.1 ∩ Λ).ncard = d u.1 := by
    have hdisj : Disjoint (G.neighborSet u.1 ∩ Λᶜ) (G.neighborSet u.1 ∩ Λ) :=
      Disjoint.mono inf_le_right inf_le_right disjoint_compl_left
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ← Set.inter_union_distrib_left, Set.compl_union_self, Set.inter_univ,
      (hasDegreeSeq_iff d G).mp hG u.1]
  have hinter : F.neighborSet u.1 ∩ Λ = F'.neighborSet u.1 ∩ Λ := by
    ext x; simp only [Set.mem_inter_iff, mem_neighborSet]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(adj_iff_of_mem_trimmableLeaves h2 u.1).mp h1.symm |>.symm, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(adj_iff_of_mem_trimmableLeaves h2 u.1).mpr h1.symm |>.symm, h2⟩⟩
  dsimp only [trimmedDegreeSeq]
  rw [ncard_neighborSet_induce_eq_inter, ncard_neighborSet_induce_eq_inter]
  have hF := split F hd; have hF' := split F' hd'; rw [hinter] at hF
  change (F'.neighborSet u.1 ∩ Λᶜ).ncard = (F.neighborSet u.1 ∩ Λᶜ).ncard; omega

private lemma ncard_edgeSet_induce_compl_trimmableLeaves_add_one_le {V : Type*} [Finite V]
    {F F' : SimpleGraph V} (hΛ : (trimmableLeaves F F').Nonempty) :
    (F'.induce (trimmableLeaves F F')ᶜ).edgeSet.ncard + 1 ≤ F'.edgeSet.ncard := by
  obtain ⟨ℓ, hℓ⟩ := hΛ
  rcases (mem_trimmableLeaves F F' ℓ).mp hℓ with ⟨_, _, v, _, hF'v⟩
  let Λ := trimmableLeaves F F'
  have hsub : Sym2.map Subtype.val '' (F'.induce Λᶜ).edgeSet ⊆ F'.edgeSet \ {s(ℓ, v)} := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with | _ x y =>
      refine ⟨he, fun h ↦ ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨hx, _⟩ | ⟨_, hy⟩ <;> [exact x.2 (hx ▸ hℓ); exact y.2 (hy ▸ hℓ)]
  have hmem : s(ℓ, v) ∈ F'.edgeSet := hF'v
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    Set.ncard_sdiff_singleton_of_mem hmem] at hle
  have hpos : 1 ≤ F'.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(ℓ, v), hmem⟩
  change (F'.induce Λᶜ).edgeSet.ncard + 1 ≤ F'.edgeSet.ncard; omega

private lemma induce_compl_trimmableLeaves_ne {V : Type*} {F F' : SimpleGraph V}
    (hF : F.IsAcyclic) (hne : F ≠ F') :
    F.induce (trimmableLeaves F F')ᶜ ≠ F'.induce (trimmableLeaves F F')ᶜ := fun heq ↦
  hne ((isConstrainedSwitchSeq_nil _ _ _).mp
    (tauiL ((isConstrainedSwitchSeq_nil _ _ _).mpr ⟨hF.induce _, heq⟩))).2

private lemma exists_leaf_neighbor_deg_ge_two_of_exists_deg_ge_two {V : Type*} [Finite V]
    {d : V → ℕ} {F' : SimpleGraph V} (hF' : F'.IsAcyclic) (hd' : HasDegreeSeq d F')
    (h2 : ∃ z : V, 2 ≤ d z) : ∃ ℓ u : V, d ℓ = 1 ∧ F'.Adj ℓ u ∧ 2 ≤ d u := by
  have : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨z, hz⟩ := h2
  obtain ⟨y, hzy⟩ : (F'.neighborSet z).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), (hasDegreeSeq_iff d F').mp hd' z]; omega
  let C := F'.connectedComponentMk z
  let T' := F'.induce C.supp
  have hT' : T'.IsTree := hF'.isTree_connectedComponent C
  have hzC : z ∈ C.supp := (ConnectedComponent.mem_supp_iff C z).mpr rfl
  have hyC : y ∈ C.supp :=
    (ConnectedComponent.mem_supp_iff C y).mpr (ConnectedComponent.sound hzy.symm.reachable)
  have : Nontrivial C.supp := ⟨⟨z, hzC⟩, ⟨y, hyC⟩, Subtype.coe_ne_coe.mp hzy.ne⟩
  have deg_eq (x : C.supp) : T'.degree x = d x.1 := by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset,
      ncard_neighborSet_induce_eq_inter]
    have hsub : F'.neighborSet x.1 ⊆ C.supp := fun w hw ↦
      (ConnectedComponent.mem_supp_iff C w).mpr
        ((ConnectedComponent.sound hw.symm.reachable).trans
          ((ConnectedComponent.mem_supp_iff C x.1).mp x.2))
    rw [Set.inter_eq_self_of_subset_left hsub, (hasDegreeSeq_iff d F').mp hd' x.1]
  obtain ⟨ℓC, hdegℓ⟩ := hT'.exists_vert_degree_one_of_nontrivial
  have hdℓ : d ℓC.1 = 1 := deg_eq ℓC ▸ hdegℓ
  obtain ⟨uC, hℓu, huniq_ℓ⟩ := degree_eq_one_iff_existsUnique_adj.mp hdegℓ
  refine ⟨ℓC.1, uC.1, hdℓ, hℓu, ?_⟩
  by_contra hlt
  have hdu_pos : 1 ≤ T'.degree uC := T'.card_neighborFinset_eq_degree uC ▸
    Finset.card_pos.mpr ⟨ℓC, (mem_neighborFinset T' uC ℓC).mpr hℓu.symm⟩
  have hdegu1 : T'.degree uC = 1 := by have := deg_eq uC; omega
  obtain ⟨wC, _, huniq_u⟩ := degree_eq_one_iff_existsUnique_adj.mp hdegu1
  have htrap {a b : C.supp} (p : T'.Walk a b) : a = ℓC ∨ a = uC → b = ℓC ∨ b = uC := by
    induction p with
    | nil => exact id
    | @cons _ p₂ _ hadj _ ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (huniq_ℓ p₂ hadj))
      · exact ih (Or.inl ((huniq_u p₂ hadj).trans (huniq_u ℓC hℓu.symm).symm))
  rcases htrap (hT'.connected ℓC ⟨z, hzC⟩).some (Or.inl rfl) with hzℓ | hzu
  · have : d z = 1 := congrArg (fun x : C.supp ↦ d x.1) hzℓ.symm ▸ hdℓ; omega
  · have : d z = 1 := congrArg (fun x : C.supp ↦ d x.1) hzu.symm ▸ (deg_eq uC ▸ hdegu1); omega

private lemma exists_leaf_of_ne_of_all_deg_le_one {V : Type*} [Finite V] {d : V → ℕ}
    {F F' : SimpleGraph V} (hd : HasDegreeSeq d F) (hd' : HasDegreeSeq d F')
    (hne : F ≠ F') (hle : ∀ z : V, d z ≤ 1) : ∃ ℓ u : V, d ℓ = 1 ∧ F'.Adj ℓ u := by
  have hne_edges : F'.edgeSet.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : F.edgeSet.ncard = 0 :=
      (ncard_edgeSet_eq_of_hasDegreeSeq hd hd').trans (by simp [hemp])
    exact hne ((edgeSet_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp h0)).trans
      (edgeSet_eq_empty.mp hemp).symm)
  obtain ⟨e, he⟩ := hne_edges
  induction e using Sym2.ind with | _ ℓ u =>
    have hadj : F'.Adj ℓ u := he
    have hpos : 1 ≤ d ℓ :=
      ((hasDegreeSeq_iff d F').mp hd' ℓ) ▸ (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hadj⟩
    have := hle ℓ
    exact ⟨ℓ, u, by omega, hadj⟩

private lemma exists_fSwitch_creating_trimmableLeaf {V : Type*} [Finite V] {d : V → ℕ}
    {F F' : SimpleGraph V} (hF : F.IsAcyclic) (hd : HasDegreeSeq d F) (hd' : HasDegreeSeq d F')
    (hΛ : trimmableLeaves F F' = ∅) {ℓ u : V} (hdℓ : d ℓ = 1) (hℓu' : F'.Adj ℓ u)
    (hcase : (∀ z : V, d z ≤ 1) ∨ 2 ≤ d u) :
    ∃ τ : TwoSwitch V, IsFSwitch τ F ∧ ℓ ∈ trimmableLeaves (τ.apply F) F' := by
  have hNℓ1 : (F.neighborSet ℓ).ncard = 1 := ((hasDegreeSeq_iff d F).mp hd ℓ).trans hdℓ
  have hNℓ1' : (F'.neighborSet ℓ).ncard = 1 := ((hasDegreeSeq_iff d F').mp hd' ℓ).trans hdℓ
  obtain ⟨v, hNv⟩ := Set.ncard_eq_one.mp hNℓ1
  have hℓv : F.Adj ℓ v := (Set.ext_iff.mp hNv v).mpr rfl
  have huv_ne : u ≠ v := fun h ↦ by
    have hm : ℓ ∈ trimmableLeaves F F' :=
      (mem_trimmableLeaves F F' ℓ).mpr ⟨hNℓ1, hNℓ1', u, h ▸ hℓv, hℓu'⟩
    rw [hΛ] at hm; exact hm
  have hnℓu : ¬ F.Adj ℓ u := fun h ↦ huv_ne ((Set.ext_iff.mp hNv u).mp h)
  have mk_mem (w : V) (hsw : IsFSwitch ⟨ℓ, v, u, w⟩ F) :
      ℓ ∈ trimmableLeaves ((⟨ℓ, v, u, w⟩ : TwoSwitch V).apply F) F' := by
    let τ : TwoSwitch V := ⟨ℓ, v, u, w⟩
    have hval := ((isFSwitch_iff τ F).mp hsw).2.1
    exact (mem_trimmableLeaves _ _ ℓ).mpr
      ⟨((hasDegreeSeq_iff d _).mp (τ.hasDegreeSeq_apply hd) ℓ).trans hdℓ, hNℓ1', u,
        (τ.adj_apply_of_isValid hval _ _).mpr (Or.inr (Or.inl rfl)), hℓu'⟩
  by_cases hnr : ¬ F.Reachable ℓ u
  · have hdu_pos : 1 ≤ d u := hcase.elim
      (fun _ ↦ ((hasDegreeSeq_iff d F').mp hd' u) ▸
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨ℓ, hℓu'.symm⟩)
      fun h2 ↦ by omega
    obtain ⟨w, huw⟩ : (F.neighborSet u).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), (hasDegreeSeq_iff d F).mp hd u]; exact hdu_pos
    have hsw := isFSwitch_mk_of_adj_of_not_reachable hF hℓv huw hnr
    exact ⟨⟨ℓ, v, u, w⟩, hsw, mk_mem w hsw⟩
  · push Not at hnr
    have hdu2 : 2 ≤ d u := by
      rcases hcase with hall | h2
      · exfalso
        obtain ⟨p, hp⟩ := hnr.exists_isPath
        cases p with
        | nil => exact hℓu'.ne rfl
        | @cons _ m₁ _ h1 q =>
          have hm₁ : m₁ = v := (Set.ext_iff.mp hNv m₁).mp h1; subst hm₁
          cases q with
          | nil => exact huv_ne.symm rfl
          | @cons _ m₂ _ h2 r =>
            have hv_le1 : (F.neighborSet m₁).ncard ≤ 1 :=
              ((hasDegreeSeq_iff d F).mp hd m₁) ▸ hall m₁
            have hm₂ℓ : m₂ = ℓ := by
              by_contra hne_m
              have hpair : ({m₂, ℓ} : Set V).ncard ≤ (F.neighborSet m₁).ncard :=
                Set.ncard_le_ncard (fun x hx ↦ by
                  rcases hx with rfl | rfl <;> [exact h2; exact hℓv.symm]) (Set.toFinite _)
              rw [Set.ncard_pair hne_m] at hpair; omega
            subst hm₂ℓ
            exact ((Walk.cons_isPath_iff h1 _).mp hp).2
              (List.mem_cons_of_mem _ r.start_mem_support)
      · exact h2
    classical
    obtain ⟨p, hp⟩ := hnr.exists_isPath
    let pr := p.reverse
    have hex_w : ∃ w ∈ F.neighborSet u, w ≠ pr.snd := by
      by_contra! hsub
      have hle : (F.neighborSet u).ncard ≤ ({pr.snd} : Set V).ncard :=
        Set.ncard_le_ncard (fun x hx ↦ Set.mem_singleton_iff.mpr (hsub x hx)) (Set.toFinite _)
      rw [Set.ncard_singleton, (hasDegreeSeq_iff d F).mp hd u] at hle; omega
    obtain ⟨w, (huw : F.Adj u w), hwz₀⟩ := hex_w
    have hw_not_p : w ∉ p.support := fun hwp ↦
      hwz₀ (hF.eq_snd_of_adj_start hp.reverse huw (by simpa [pr, Walk.support_reverse] using hwp))
    cases p with
    | nil => exact absurd rfl hℓu'.ne
    | @cons _ m₁ _ h1 q =>
      have hm₁ : m₁ = v := (Set.ext_iff.mp hNv m₁).mp h1; subst hm₁
      have hw_not_q : w ∉ q.support := fun h ↦ hw_not_p (List.mem_cons_of_mem _ h)
      have hnvw : ¬ F.Adj m₁ w := fun hvw ↦ by
        have heq_path : (⟨q.concat huw, hp.of_cons.concat hw_not_q huw⟩ : F.Path m₁ w) =
            Path.singleton hvw := (hF.subsingleton_path m₁ w).elim _ _
        have hlen : (q.concat huw).length = 1 :=
          congrArg (fun x : F.Path m₁ w ↦ x.1.length) heq_path
        rw [Walk.length_concat] at hlen
        exact huv_ne (Walk.eq_of_length_eq_zero (by omega : q.length = 0)).symm
      have hwℓ : w ≠ ℓ := fun h ↦ hw_not_p (h ▸ List.mem_cons_self ..)
      have hwv : w ≠ m₁ := fun h ↦ hw_not_q (h ▸ q.start_mem_support)
      have hval : (⟨ℓ, m₁, u, w⟩ : TwoSwitch V).IsValid F := by
        rw [TwoSwitch.isValid_iff]; dsimp only
        exact ⟨hℓv.ne, hℓu'.ne, hwℓ.symm, huv_ne.symm, hwv.symm, huw.ne, hℓv, huw, hnℓu, hnvw⟩
      have hsw : IsFSwitch ⟨ℓ, m₁, u, w⟩ F := by
        rw [isFSwitch_iff_path_of_reachable hF hval hnr]; dsimp only
        exact Or.inl ⟨⟨(Walk.cons h1 q).concat huw, hp.concat hw_not_p huw⟩,
          Walk.support_subset_support_concat _ huw (List.mem_cons_of_mem _ q.start_mem_support),
          Walk.support_subset_support_concat _ huw (List.mem_cons_of_mem _ q.end_mem_support)⟩
      exact ⟨⟨ℓ, m₁, u, w⟩, hsw, mk_mem w hsw⟩

/-- **Lemma `\ref{ponerhojascompartidas}`** (Section 3, L429–448): for any two distinct finite
forests `F ≠ F'` with the same degree sequence `d` and no trimmable leaves, there exists an
f-switch `τ` on `F` creating a trimmable leaf between `τ(F)` and `F'`. -/
theorem ponerhojascompartidas {V : Type*} [Finite V] {d : V → ℕ} {F F' : SimpleGraph V}
    (hF : F.IsAcyclic) (hF' : F'.IsAcyclic)
    (hd : HasDegreeSeq d F) (hd' : HasDegreeSeq d F')
    (hne : F ≠ F') (hΛ : trimmableLeaves F F' = ∅) :
    ∃ τ : TwoSwitch V, IsFSwitch τ F ∧ (trimmableLeaves (τ.apply F) F').Nonempty := by
  by_cases h2 : ∃ z : V, 2 ≤ d z
  · obtain ⟨ℓ, u, hdℓ, hℓu', hdu⟩ :=
      exists_leaf_neighbor_deg_ge_two_of_exists_deg_ge_two hF' hd' h2
    obtain ⟨τ, hsw, hmem⟩ :=
      exists_fSwitch_creating_trimmableLeaf hF hd hd' hΛ hdℓ hℓu' (Or.inr hdu)
    exact ⟨τ, hsw, ℓ, hmem⟩
  · push Not at h2
    have hle : ∀ z : V, d z ≤ 1 := fun z ↦ Nat.lt_succ_iff.mp (h2 z)
    obtain ⟨ℓ, u, hdℓ, hℓu'⟩ := exists_leaf_of_ne_of_all_deg_le_one hd hd' hne hle
    obtain ⟨τ, hsw, hmem⟩ :=
      exists_fSwitch_creating_trimmableLeaf hF hd hd' hΛ hdℓ hℓu' (Or.inl hle)
    exact ⟨τ, hsw, ℓ, hmem⟩

/-- **Lemma `\ref{etaneq1}`** (Section 3, L492–500): if `G` and `H` have the same degree sequence,
then `|E(G) \ E(H)| ≠ 1`. -/
theorem etaneq1 {V : Type*} [Finite V] {d : V → ℕ} {G H : SimpleGraph V}
    (hG : HasDegreeSeq d G) (hH : HasDegreeSeq d H) :
    (G.edgeSet \ H.edgeSet).ncard ≠ 1 := by
  intro h1
  have split (A B : Set (Sym2 V)) : (A ∩ B).ncard + (A \ B).ncard = A.ncard := by
    rw [← Set.ncard_union_eq (Disjoint.mono inf_le_right le_rfl disjoint_sdiff_self_right)
      (Set.toFinite _) (Set.toFinite _), Set.inter_union_sdiff]
  have h2 : (H.edgeSet \ G.edgeSet).ncard = 1 := by
    have hG_s := split G.edgeSet H.edgeSet
    have hH_s := split H.edgeSet G.edgeSet
    rw [Set.inter_comm H.edgeSet G.edgeSet] at hH_s
    have heq := ncard_edgeSet_eq_of_hasDegreeSeq hG hH; omega
  obtain ⟨e₁, he₁⟩ := Set.ncard_eq_one.mp h1
  obtain ⟨e₂, he₂⟩ := Set.ncard_eq_one.mp h2
  have he₁_mem : e₁ ∈ G.edgeSet \ H.edgeSet := he₁ ▸ Set.mem_singleton e₁
  induction e₁ using Sym2.ind with | _ a b =>
    have habG : G.Adj a b := he₁_mem.1
    have hnabH : ¬ H.Adj a b := he₁_mem.2
    have exists_diff (u w : V) (huwG : G.Adj u w) (hnuwH : ¬ H.Adj u w) :
        ∃ z : V, H.Adj u z ∧ ¬ G.Adj u z := by
      by_contra! hsub
      have heqN : H.neighborSet u = G.neighborSet u :=
        Set.eq_of_subset_of_ncard_le (fun z hz ↦ hsub z hz)
          (((hasDegreeSeq_iff d G).mp hG u).trans ((hasDegreeSeq_iff d H).mp hH u).symm).le
          (Set.toFinite _)
      exact hnuwH ((Set.ext_iff.mp heqN w).mpr huwG)
    obtain ⟨x, haxH, hnaxG⟩ := exists_diff a b habG hnabH
    obtain ⟨y, hbyH, hnbyG⟩ := exists_diff b a habG.symm (hnabH ·.symm)
    have hx_e₂ : s(a, x) = e₂ :=
      Set.mem_singleton_iff.mp (he₂ ▸ (⟨haxH, hnaxG⟩ : s(a, x) ∈ H.edgeSet \ G.edgeSet))
    have hy_e₂ : s(b, y) = e₂ :=
      Set.mem_singleton_iff.mp (he₂ ▸ (⟨hbyH, hnbyG⟩ : s(b, y) ∈ H.edgeSet \ G.edgeSet))
    rcases Sym2.eq_iff.mp (hx_e₂.trans hy_e₂.symm) with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact habG.ne rfl
    · exact hnabH haxH

/-- Iterated leaf-trimmed active vertex set obtained by repeatedly deleting `trimmableLeaves`
until none remain (the active vertex set at Step 2(a) of Algorithm 1). -/
noncomputable def iteratedCore {V : Type u} [Finite V] (F F' : SimpleGraph V) : Set V := by
  classical
  exact if h : (trimmableLeaves F F').Nonempty then
    Subtype.val '' iteratedCore
      (F.induce (trimmableLeaves F F')ᶜ) (F'.induce (trimmableLeaves F F')ᶜ)
  else Set.univ
termination_by F'.edgeSet.ncard
decreasing_by
  exact Nat.lt_of_add_one_le (ncard_edgeSet_induce_compl_trimmableLeaves_add_one_le h)

lemma iteratedCore_of_nonempty {V : Type u} [Finite V] {F F' : SimpleGraph V}
    (h : (trimmableLeaves F F').Nonempty) :
    iteratedCore F F' = Subtype.val '' iteratedCore
      (F.induce (trimmableLeaves F F')ᶜ) (F'.induce (trimmableLeaves F F')ᶜ) := by
  rw [iteratedCore]; simp only [h, ↓reduceDIte]

lemma iteratedCore_of_eq_empty {V : Type u} [Finite V] {F F' : SimpleGraph V}
    (h : trimmableLeaves F F' = ∅) : iteratedCore F F' = Set.univ := by
  rw [iteratedCore]; simp only [h, Set.not_nonempty_empty, ↓reduceDIte]

/-- **Algorithm 1** (Section 3, L468–489): explicit recursive transition
algorithm computing a sequence of f-switches transforming `F` into `F'` by alternating
trimmable-leaf deletion (`tauiL`) and leaf-creating f-switches (`ponerhojascompartidas`). -/
noncomputable def forestTransitionAlg {V : Type u} [Finite V] {d : V → ℕ}
    (F F' : SimpleGraph V) (hF : F.IsAcyclic) (hF' : F'.IsAcyclic)
    (hd : HasDegreeSeq d F) (hd' : HasDegreeSeq d F') : List (TwoSwitch V) := by
  classical
  exact if hEq : F = F' then []
  else if hΛ : (trimmableLeaves F F').Nonempty then
    (forestTransitionAlg (F.induce (trimmableLeaves F F')ᶜ) (F'.induce (trimmableLeaves F F')ᶜ)
      (hF.induce _) (hF'.induce _) (hasDegreeSeq_trimmedDegreeSeq_left F F')
      (hasDegreeSeq_trimmedDegreeSeq_right hd hd')).map fun τ ↦ ⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩
  else
    let hEx := ponerhojascompartidas hF hF' hd hd' hEq (Set.not_nonempty_iff_eq_empty.mp hΛ)
    let τ := hEx.choose
    let F₁ := τ.apply F
    τ :: (forestTransitionAlg (F₁.induce (trimmableLeaves F₁ F')ᶜ)
      (F'.induce (trimmableLeaves F₁ F')ᶜ) (((isFSwitch_iff τ F).mp hEx.choose_spec.1).2.2.induce _)
      (hF'.induce _) (hasDegreeSeq_trimmedDegreeSeq_left F₁ F')
      (hasDegreeSeq_trimmedDegreeSeq_right (τ.hasDegreeSeq_apply hd) hd')).map
        fun σ ↦ ⟨σ.a.1, σ.b.1, σ.c.1, σ.d.1⟩
termination_by F'.edgeSet.ncard
decreasing_by
  · exact Nat.lt_of_add_one_le (ncard_edgeSet_induce_compl_trimmableLeaves_add_one_le hΛ)
  · exact Nat.lt_of_add_one_le
      (ncard_edgeSet_induce_compl_trimmableLeaves_add_one_le hEx.choose_spec.2)

/-- **Correctness of Algorithm 1**: `forestTransitionAlg` outputs a valid
f-switch sequence transforming `F` into `F'`. -/
theorem forestTransitionAlg_spec {V : Type u} [Finite V] {d : V → ℕ}
    (F F' : SimpleGraph V) (hF : F.IsAcyclic) (hF' : F'.IsAcyclic)
    (hd : HasDegreeSeq d F) (hd' : HasDegreeSeq d F') :
    IsConstrainedSwitchSeq SimpleGraph.IsAcyclic F F'
      (forestTransitionAlg F F' hF hF' hd hd') := by
  suffices ∀ (n : ℕ) {W : Type u} [Finite W] {dW : W → ℕ}
      (G G' : SimpleGraph W) (hG : G.IsAcyclic) (hG' : G'.IsAcyclic)
      (hdG : HasDegreeSeq dW G) (hdG' : HasDegreeSeq dW G'), G'.edgeSet.ncard = n →
      IsConstrainedSwitchSeq SimpleGraph.IsAcyclic G G'
        (forestTransitionAlg G G' hG hG' hdG hdG') from
    this F'.edgeSet.ncard F F' hF hF' hd hd' rfl
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro W _ dW G G' hG hG' hdG hdG' hn
  rw [forestTransitionAlg]; split_ifs with hEq hΛ
  · exact (isConstrainedSwitchSeq_nil _ _ _).mpr ⟨hG, hEq⟩
  · exact tauiL (ih _ (hn ▸ Nat.lt_of_add_one_le
      (ncard_edgeSet_induce_compl_trimmableLeaves_add_one_le hΛ)) _ _ (hG.induce _)
      (hG'.induce _) (hasDegreeSeq_trimmedDegreeSeq_left G G')
      (hasDegreeSeq_trimmedDegreeSeq_right hdG hdG') rfl)
  · let hEx := ponerhojascompartidas hG hG' hdG hdG' hEq (Set.not_nonempty_iff_eq_empty.mp hΛ)
    rw [isConstrainedSwitchSeq_isAcyclic_cons]
    exact ⟨hEx.choose_spec.1, tauiL (ih _ (hn ▸ Nat.lt_of_add_one_le
      (ncard_edgeSet_induce_compl_trimmableLeaves_add_one_le hEx.choose_spec.2)) _ _ _ _
      (hasDegreeSeq_trimmedDegreeSeq_left _ G')
      (hasDegreeSeq_trimmedDegreeSeq_right (hEx.choose.hasDegreeSeq_apply hdG) hdG') rfl)⟩

/-- **Forest Transition Existence** (`\label{IPTT}`, Section 3, L453–465): for any two finite
forests `F` and `F'` with the same degree sequence `d`, there exists an f-switch sequence
transforming `F` into `F'`. -/
theorem exists_fSwitchSeq {V : Type*} [Finite V] {d : V → ℕ} {F F' : SimpleGraph V}
    (hF : F.IsAcyclic) (hF' : F'.IsAcyclic)
    (hd : HasDegreeSeq d F) (hd' : HasDegreeSeq d F') :
    ∃ θ : List (TwoSwitch V), IsConstrainedSwitchSeq SimpleGraph.IsAcyclic F F' θ :=
  ⟨forestTransitionAlg F F' hF hF' hd hd', forestTransitionAlg_spec F F' hF hF' hd hd'⟩

/-- Unconditional preconnectedness of the forest realization graph $\mathcal{F}(d)$ for every
degree sequence `d` on a finite vertex type `V` (even when $V(\mathcal{F}(d)) = \varnothing$). -/
theorem forestRealizationGraph_preconnected {V : Type*} [Finite V] (d : V → ℕ) :
    (forestRealizationGraph d).Preconnected := fun F F' ↦
  (exists_fSwitchSeq F.2 F'.2 F.1.2 F'.1.2).choose_spec.reachable_constrainedRealizationGraph

/-- **Theorem `\ref{IPTT}`** (Section 3, L453–465): whenever `d` has at least one forest
realization, the forest realization graph $\mathcal{F}(d)$ is connected. -/
theorem forestRealizationGraph_connected {V : Type*} [Finite V] (d : V → ℕ)
    [Nonempty (ConstrainedRealization d SimpleGraph.IsAcyclic)] :
    (forestRealizationGraph d).Connected :=
  ⟨forestRealizationGraph_preconnected d⟩

/-- Paper-label alias for Theorem `\ref{IPTT}` (`forestRealizationGraph_connected`). -/
theorem IPTT {V : Type*} [Finite V] (d : V → ℕ)
    [Nonempty (ConstrainedRealization d SimpleGraph.IsAcyclic)] :
    (forestRealizationGraph d).Connected :=
  forestRealizationGraph_connected d

private lemma ncard_sdiff_induce_equiv {U U' : Type*} {G₁ G₂ : SimpleGraph U}
    {H₁ H₂ : SimpleGraph U'} (ev : U ≃ U')
    (h1 : ∀ a b, H₁.Adj (ev a) (ev b) ↔ G₁.Adj a b)
    (h2 : ∀ a b, H₂.Adj (ev a) (ev b) ↔ G₂.Adj a b) :
    (H₁.edgeSet \ H₂.edgeSet).ncard = (G₁.edgeSet \ G₂.edgeSet).ncard := by
  have himg : Sym2.map ev '' (G₁.edgeSet \ G₂.edgeSet) = H₁.edgeSet \ H₂.edgeSet := by
    ext p; induction p using Sym2.ind with | _ x y =>
      simp only [Set.mem_image, Set.mem_sdiff, mem_edgeSet]
      refine ⟨?_, fun ⟨hxy1, hnxy2⟩ ↦ ⟨s(ev.symm x, ev.symm y),
        ⟨(h1 _ _).mp (by simpa using hxy1), fun h ↦ hnxy2 (by simpa using (h2 _ _).mpr h)⟩,
        by change s(ev (ev.symm x), ev (ev.symm y)) = s(x, y); simp⟩⟩
      rintro ⟨q, ⟨hq1, hq2⟩, heq⟩
      induction q using Sym2.ind with | _ a b =>
        rcases Sym2.eq_iff.mp (heq : s(ev a, ev b) = s(x, y)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(h1 a b).mpr hq1, fun h ↦ hq2 ((h2 a b).mp h)⟩
        · exact ⟨((h1 a b).mpr hq1).symm, fun h ↦ hq2 ((h2 a b).mp h.symm)⟩
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective ev.injective)]

private lemma ncard_edgeSet_induce_image_subtype {V : Type*} (G : SimpleGraph V)
    (S : Set V) (T : Set S) :
    (G.induce (Subtype.val '' T)).edgeSet.ncard = ((G.induce S).induce T).edgeSet.ncard := by
  let ev : T ≃ ↑(Subtype.val '' T) := Equiv.Set.image Subtype.val T Subtype.val_injective
  simpa using ncard_sdiff_induce_equiv (G₁ := (G.induce S).induce T) (G₂ := ⊥)
    (H₁ := G.induce (Subtype.val '' T)) (H₂ := ⊥) ev (fun _ _ ↦ by simp [ev]) (fun _ _ ↦ Iff.rfl)

private lemma ncard_edgeSet_induce_univ {V : Type*} (G : SimpleGraph V) :
    (G.induce (Set.univ : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
  simpa using (ncard_sdiff_induce_equiv (G₁ := G.induce Set.univ) (G₂ := ⊥) (H₁ := G) (H₂ := ⊥)
    (Equiv.Set.univ V) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)).symm

private lemma ncard_edgeSet_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).edgeSet.ncard ≤ G.edgeSet.ncard := by
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective (f := Subtype.val (p := (· ∈ S)))
    Subtype.val_injective)]
  exact Set.ncard_le_ncard
    (by rintro _ ⟨e, he, rfl⟩; induction e using Sym2.ind; exact he) (Set.toFinite _)

private lemma two_le_ncard_sdiff_of_ne_of_hasDegreeSeq {V : Type*} [Finite V] {d : V → ℕ}
    {G H : SimpleGraph V} (hG : HasDegreeSeq d G) (hH : HasDegreeSeq d H) (hne : G ≠ H) :
    2 ≤ (H.edgeSet \ G.edgeSet).ncard := by
  have hnot0 : (H.edgeSet \ G.edgeSet).ncard ≠ 0 := fun h0 ↦
    hne (edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le
      (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp h0))
      (ncard_edgeSet_eq_of_hasDegreeSeq hG hH).le (Set.toFinite _)).symm)
  have hnot1 := etaneq1 hH hG; omega

/-- **Sharp step bound for Algorithm 1** in terms of `iteratedCore F F'`: for
any two distinct forests `F ≠ F'` realizing `d`, Algorithm 1 performs at most
`|(F'.induce (iteratedCore F F')).edgeSet| - 1` f-switches. -/
theorem forestTransitionAlg_length_le_iteratedCore {V : Type u} [Finite V] {d : V → ℕ}
    {F F' : SimpleGraph V} (hF : F.IsAcyclic) (hF' : F'.IsAcyclic)
    (hd : HasDegreeSeq d F) (hd' : HasDegreeSeq d F') (hne : F ≠ F') :
    (forestTransitionAlg F F' hF hF' hd hd').length ≤
      (F'.induce (iteratedCore F F')).edgeSet.ncard - 1 := by
  suffices ∀ (n : ℕ) {W : Type u} [Finite W] {dW : W → ℕ}
      {G G' : SimpleGraph W} (hG : G.IsAcyclic) (hG' : G'.IsAcyclic)
      (hdG : HasDegreeSeq dW G) (hdG' : HasDegreeSeq dW G'), G ≠ G' → G'.edgeSet.ncard = n →
      (forestTransitionAlg G G' hG hG' hdG hdG').length ≤
        (G'.induce (iteratedCore G G')).edgeSet.ncard - 1 from
    this F'.edgeSet.ncard hF hF' hd hd' hne rfl
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro W _ dW G G' hG hG' hdG hdG' hGG' hn
  rw [forestTransitionAlg]; split_ifs with hEq hΛ
  · exact absurd hEq hGG'
  · rw [List.length_map, iteratedCore_of_nonempty hΛ, ncard_edgeSet_induce_image_subtype]
    exact ih _ (hn ▸ Nat.lt_of_add_one_le
      (ncard_edgeSet_induce_compl_trimmableLeaves_add_one_le hΛ))
      (hG.induce _) (hG'.induce _) (hasDegreeSeq_trimmedDegreeSeq_left G G')
      (hasDegreeSeq_trimmedDegreeSeq_right hdG hdG') (induce_compl_trimmableLeaves_ne hG hGG') rfl
  · have hΛ0 : trimmableLeaves G G' = ∅ := Set.not_nonempty_iff_eq_empty.mp hΛ
    rw [iteratedCore_of_eq_empty hΛ0, ncard_edgeSet_induce_univ]
    let hEx := ponerhojascompartidas hG hG' hdG hdG' hGG' hΛ0
    let G₁ := hEx.choose.apply G
    have hG₁ : G₁.IsAcyclic := ((isFSwitch_iff hEx.choose G).mp hEx.choose_spec.1).2.2
    have hd₁ : HasDegreeSeq dW G₁ := hEx.choose.hasDegreeSeq_apply hdG
    let H₁ := G₁.induce (trimmableLeaves G₁ G')ᶜ
    let H' := G'.induce (trimmableLeaves G₁ G')ᶜ
    have hm_le : H'.edgeSet.ncard + 1 ≤ G'.edgeSet.ncard :=
      ncard_edgeSet_induce_compl_trimmableLeaves_add_one_le hEx.choose_spec.2
    simp only [List.length_cons, List.length_map]
    change (forestTransitionAlg H₁ H' (hG₁.induce _) (hG'.induce _)
      (hasDegreeSeq_trimmedDegreeSeq_left G₁ G')
      (hasDegreeSeq_trimmedDegreeSeq_right hd₁ hdG')).length + 1 ≤ G'.edgeSet.ncard - 1
    by_cases hH : H₁ = H'
    · have hzero : (forestTransitionAlg H₁ H' (hG₁.induce _) (hG'.induce _)
          (hasDegreeSeq_trimmedDegreeSeq_left G₁ G')
          (hasDegreeSeq_trimmedDegreeSeq_right hd₁ hdG')).length = 0 := by
        rw [forestTransitionAlg]; simp only [hH, ↓reduceDIte, List.length_nil]
      have h2G' : 2 ≤ G'.edgeSet.ncard :=
        (two_le_ncard_sdiff_of_ne_of_hasDegreeSeq hdG hdG' hGG').trans
          (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _))
      omega
    · have hih := ih _ (hn ▸ Nat.lt_of_add_one_le hm_le) (G := H₁) (G' := H')
        (hG₁.induce _) (hG'.induce _) (hasDegreeSeq_trimmedDegreeSeq_left G₁ G')
        (hasDegreeSeq_trimmedDegreeSeq_right hd₁ hdG') hH rfl
      have hcore_le := ncard_edgeSet_induce_le H' (iteratedCore H₁ H')
      have h2H' : 2 ≤ H'.edgeSet.ncard :=
        (two_le_ncard_sdiff_of_ne_of_hasDegreeSeq (hasDegreeSeq_trimmedDegreeSeq_left G₁ G')
          (hasDegreeSeq_trimmedDegreeSeq_right hd₁ hdG') hH).trans
          (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _))
      omega

/-- Unconditional step bound for Algorithm 1 on distinct forests `F ≠ F'`: at most
`|E(F')| - 1` f-switches. -/
theorem forestTransitionAlg_length_le {V : Type u} [Finite V] {d : V → ℕ}
    {F F' : SimpleGraph V} (hF : F.IsAcyclic) (hF' : F'.IsAcyclic)
    (hd : HasDegreeSeq d F) (hd' : HasDegreeSeq d F') (hne : F ≠ F') :
    (forestTransitionAlg F F' hF hF' hd hd').length ≤ F'.edgeSet.ncard - 1 := by
  have h1 := forestTransitionAlg_length_le_iteratedCore hF hF' hd hd' hne
  have h2 := ncard_edgeSet_induce_le F' (iteratedCore F F'); omega

private lemma ncard_sdiff_induce_compl_trimmableLeaves {V : Type*} (F F' : SimpleGraph V) :
    ((F'.induce (trimmableLeaves F F')ᶜ).edgeSet \
      (F.induce (trimmableLeaves F F')ᶜ).edgeSet).ncard = (F'.edgeSet \ F.edgeSet).ncard := by
  let Λ := trimmableLeaves F F'
  have himg : Sym2.map Subtype.val '' ((F'.induce Λᶜ).edgeSet \ (F.induce Λᶜ).edgeSet) =
      F'.edgeSet \ F.edgeSet := by
    ext e; induction e using Sym2.ind with | _ x y =>
      simp only [Set.mem_image, Set.mem_sdiff, mem_edgeSet]
      refine ⟨?_, fun ⟨hxy', hnxy⟩ ↦ ⟨s(⟨x, fun hx ↦ hnxy
          ((adj_iff_of_mem_trimmableLeaves hx y).mpr hxy')⟩,
        ⟨y, fun hy ↦ hnxy ((adj_iff_of_mem_trimmableLeaves hy x).mpr hxy'.symm).symm⟩),
        ⟨hxy', hnxy⟩, rfl⟩⟩
      rintro ⟨p, ⟨hp1, hp2⟩, heq⟩
      induction p using Sym2.ind with | _ a b =>
        rcases Sym2.eq_iff.mp (heq : s(a.1, b.1) = s(x, y)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hp1, hp2⟩
        · exact ⟨hp1.symm, fun h ↦ hp2 h.symm⟩
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), himg]

private lemma ncard_sdiff_induce_iteratedCore {V : Type u} [Finite V] (F F' : SimpleGraph V) :
    ((F'.induce (iteratedCore F F')).edgeSet \ (F.induce (iteratedCore F F')).edgeSet).ncard =
      (F'.edgeSet \ F.edgeSet).ncard := by
  suffices ∀ (n : ℕ) {W : Type u} [Finite W] (G G' : SimpleGraph W), G'.edgeSet.ncard = n →
      ((G'.induce (iteratedCore G G')).edgeSet \ (G.induce (iteratedCore G G')).edgeSet).ncard =
        (G'.edgeSet \ G.edgeSet).ncard from this F'.edgeSet.ncard F F' rfl
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro W _ G G' hn
  by_cases hΛ : (trimmableLeaves G G').Nonempty
  · let H := G.induce (trimmableLeaves G G')ᶜ
    let H' := G'.induce (trimmableLeaves G G')ᶜ
    let T := iteratedCore H H'
    let ev : T ≃ ↑(Subtype.val '' T) := Equiv.Set.image Subtype.val T Subtype.val_injective
    rw [iteratedCore_of_nonempty hΛ, ncard_sdiff_induce_equiv (G₁ := H'.induce T)
      (G₂ := H.induce T) ev (fun _ _ ↦ by simp [ev, H']) (fun _ _ ↦ by simp [ev, H]),
      ih _ (hn ▸ Nat.lt_of_add_one_le (ncard_edgeSet_induce_compl_trimmableLeaves_add_one_le hΛ))
        H H' rfl,
      ncard_sdiff_induce_compl_trimmableLeaves]
  · rw [iteratedCore_of_eq_empty (Set.not_nonempty_iff_eq_empty.mp hΛ)]
    exact (ncard_sdiff_induce_equiv (Equiv.Set.univ W)
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)).symm

/-- Exact `|E(F') \ E(F)| - 1` step bound for Algorithm 1 whenever no shared edges remain on
`iteratedCore F F'`. -/
theorem forestTransitionAlg_length_le_sdiff_of_disjoint_iteratedCore {V : Type u} [Finite V]
    {d : V → ℕ} {F F' : SimpleGraph V} (hF : F.IsAcyclic) (hF' : F'.IsAcyclic)
    (hd : HasDegreeSeq d F) (hd' : HasDegreeSeq d F') (hne : F ≠ F')
    (hdisj : Disjoint (F.induce (iteratedCore F F')).edgeSet
      (F'.induce (iteratedCore F F')).edgeSet) :
    (forestTransitionAlg F F' hF hF' hd hd').length ≤ (F'.edgeSet \ F.edgeSet).ncard - 1 := by
  rw [← ncard_sdiff_induce_iteratedCore F F', hdisj.symm.sdiff_eq_left]
  exact forestTransitionAlg_length_le_iteratedCore hF hF' hd hd' hne

/-- Exact `|E(F') \ E(F)| - 1` step bound for Algorithm 1 when `E(F)` and `E(F')` are disjoint. -/
theorem forestTransitionAlg_length_le_sdiff_of_disjoint {V : Type u} [Finite V] {d : V → ℕ}
    {F F' : SimpleGraph V} (hF : F.IsAcyclic) (hF' : F'.IsAcyclic)
    (hd : HasDegreeSeq d F) (hd' : HasDegreeSeq d F') (hne : F ≠ F')
    (hdisj : Disjoint F.edgeSet F'.edgeSet) :
    (forestTransitionAlg F F' hF hF' hd hd').length ≤ (F'.edgeSet \ F.edgeSet).ncard - 1 := by
  rw [hdisj.symm.sdiff_eq_left]
  exact forestTransitionAlg_length_le hF hF' hd hd' hne

/-- **Sharp repaired Theorem `\ref{transbosques}`** in terms of `iteratedCore`: for any two
distinct vertices `F ≠ F'` in $\mathcal{F}(d)$,
$\mathrm{dist}_{\mathcal{F}(d)}(F, F') \le |E(F'[\mathrm{iteratedCore}(F, F')])| - 1$. -/
theorem transbosques_iteratedCore {V : Type u} [Finite V] {d : V → ℕ}
    {F F' : ConstrainedRealization d SimpleGraph.IsAcyclic} (hne : F ≠ F') :
    (forestRealizationGraph d).dist F F' ≤
      (F'.1.1.induce (iteratedCore F.1.1 F'.1.1)).edgeSet.ncard - 1 :=
  (forestTransitionAlg_spec F.1.1 F'.1.1 F.2 F'.2 F.1.2 F'.1.2).dist_le_length.trans
    (forestTransitionAlg_length_le_iteratedCore F.2 F'.2 F.1.2 F'.1.2
      fun h ↦ hne (Subtype.ext (Subtype.ext h)))

/-- **Repaired Theorem `\ref{transbosques}`** (Section 3, L525–534): for any two distinct forest
realizations `F ≠ F'` in $\mathcal{F}(d)$,
$\mathrm{dist}_{\mathcal{F}(d)}(F, F') \le |E(F')| - 1$. -/
theorem transbosques {V : Type u} [Finite V] {d : V → ℕ}
    {F F' : ConstrainedRealization d SimpleGraph.IsAcyclic} (hne : F ≠ F') :
    (forestRealizationGraph d).dist F F' ≤ F'.1.1.edgeSet.ncard - 1 :=
  (forestTransitionAlg_spec F.1.1 F'.1.1 F.2 F'.2 F.1.2 F'.1.2).dist_le_length.trans
    (forestTransitionAlg_length_le F.2 F'.2 F.1.2 F'.1.2
      fun h ↦ hne (Subtype.ext (Subtype.ext h)))

/-- **Exact `|E(F') \ E(F)| - 1` distance bound** whenever no shared
edges remain on `iteratedCore F F'`. -/
theorem transbosques_of_disjoint_iteratedCore {V : Type u} [Finite V] {d : V → ℕ}
    {F F' : ConstrainedRealization d SimpleGraph.IsAcyclic} (hne : F ≠ F')
    (hdisj : Disjoint (F.1.1.induce (iteratedCore F.1.1 F'.1.1)).edgeSet
      (F'.1.1.induce (iteratedCore F.1.1 F'.1.1)).edgeSet) :
    (forestRealizationGraph d).dist F F' ≤ (F'.1.1.edgeSet \ F.1.1.edgeSet).ncard - 1 :=
  (forestTransitionAlg_spec F.1.1 F'.1.1 F.2 F'.2 F.1.2 F'.1.2).dist_le_length.trans
    (forestTransitionAlg_length_le_sdiff_of_disjoint_iteratedCore F.2 F'.2 F.1.2 F'.1.2
      (fun h ↦ hne (Subtype.ext (Subtype.ext h))) hdisj)

/-- **Exact `|E(F') \ E(F)| - 1` distance bound** when `F` and `F'` are
edge-disjoint (`Disjoint F.edgeSet F'.edgeSet`). -/
theorem transbosques_of_disjoint {V : Type u} [Finite V] {d : V → ℕ}
    {F F' : ConstrainedRealization d SimpleGraph.IsAcyclic} (hne : F ≠ F')
    (hdisj : Disjoint F.1.1.edgeSet F'.1.1.edgeSet) :
    (forestRealizationGraph d).dist F F' ≤ (F'.1.1.edgeSet \ F.1.1.edgeSet).ncard - 1 :=
  (forestTransitionAlg_spec F.1.1 F'.1.1 F.2 F'.2 F.1.2 F'.1.2).dist_le_length.trans
    (forestTransitionAlg_length_le_sdiff_of_disjoint F.2 F'.2 F.1.2 F'.1.2
      (fun h ↦ hne (Subtype.ext (Subtype.ext h))) hdisj)

end ForestTransition

end Papers.arxiv_2603_07439
