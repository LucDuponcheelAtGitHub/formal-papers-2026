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
public import Papers.arxiv_2603_07439.StabilityGeneral
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.SimpleGraph.EdgeCover.Basic
public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Basic.Real.Basic
import Papers.arxiv_2603_07439.Forests

/-!
# Stability of Matching, Edge-Cover, Adjacency Rank/Nullity, Path-Covering, and Zero-Forcing

This module formalizes Subsections 8.1 and 8.5 of `arXiv:2603.07439v3` (*2-switch: transition
and stability on forests and pseudoforests* by Victor N. Schvöllner, Adrián Pastine, and Daniel A.
Jaume) on canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- **Matching and edge-cover stability (Subsection 8.1)**: `matchlem1`, `matchlem2`,
  `matching_stable`, Gallai's identity `edgeCoverNumber_add_maxMatchingSize` (`IsIsolateFree`),
  `edgecover_stable_of_forall_pos_deg`, `edgecover_stable`, `matching_hasIntervalProperty`,
  `edgecover_hasIntervalProperty`, `edgecover_hasIntervalProperty_of_forall_pos_deg`.
- **Bevis–Gutman forest rank and `\label{rank_null}`**:
  `rank_adjMatrix_eq_two_mul_maxMatchingSize_of_isAcyclic`, `rank_null_field`, `rank_null`.
- **Path-covering, zero-forcing, and Z-Grundy domination (Subsection 8.5)**:
  `isPathCover_bot`, `pathCoveringNumber_le_componentCount`,
  `exists_isPathCover_componentCount_eq`, `Teo_Stability_PathCovering`,
  `pathCoveringNumber_le_zeroForcingNumber`,
  `pathCoveringNumber_eq_zeroForcingNumber_of_isAcyclic`, `zero_forc_stable`,
  `zgrundydom_teo_citado`, `zgrundy_stable`, `pathCovering_hasIntervalProperty`,
  `zeroForcing_hasIntervalPropertyIn_forests`, `zGrundy_hasIntervalPropertyIn_forests`.

## Source correspondence

Corresponds to the compiled TeX source of `arXiv:2603.07439v3`:
- Subsection 8.1 (`\label{sectionmatchingnumber}`, L1246–1332): `\label{matchlem1}`, Gallai's
  theorem $\epsilon(G) + \mu(G) = |G|$, matching and edge-cover interval properties,
  Bevis–Gutman rank
  identity $\mathrm{rank}(F) = 2\mu(F)$, and Corollary `\label{rank_null}`.
- Subsection 8.5 (`\label{sectionpathcover}`, L1526–1600): `\label{Teo_Stability_PathCovering}`,
  AIM Proposition 4.2 ($\pi(G) \le Z(G)$ and $\pi(F) = Z(F)$ on forests), Theorem
  `\label{zgrundydom_teo_citado}`,
  and the interval properties of $\pi$, $Z$, and $\gamma_{\mathrm{gr}}^Z$.

## Formalization Notes

- Gallai's identity $\epsilon(G) + \mu(G) = |G|$ fails when `G` has isolated vertices (see
  `Papers/arxiv_2603_07439/Errata.lean`); `edgeCoverNumber_add_maxMatchingSize` and
  `edgecover_stable_of_forall_pos_deg` require `IsIsolateFree`, while unconditional
  `edgecover_stable` also holds because 2-switches preserve isolated vertices.
- `zgrundydom_teo_citado` and `zgrundy_stable` are stated unconditionally using the isolate-free
  extension `SimpleGraph.zGrundyDominationNumber_add_zeroForcingNumber_eq_card`.
-/

public section

namespace Papers.arxiv_2603_07439

open SimpleGraph

/-! ### 1. Matching Number, Edge-Covering Number, and Gallai's Identity -/

section MatchingAndEdgeCover

variable {V : Type*}

private lemma twoSwitch_removed_mem_iff {τ : TwoSwitch V} {G : SimpleGraph V} {e₁ e₂ : Sym2 V}
    (hτ : τ.IsBetween G e₁ e₂) :
    (s(τ.a, τ.b) = e₁ ∧ s(τ.c, τ.d) = e₂) ∨ (s(τ.a, τ.b) = e₂ ∧ s(τ.c, τ.d) = e₁) :=
  ((τ.isBetween_iff G e₁ e₂).mp hτ).2

private lemma twoSwitch_removed_ne {τ : TwoSwitch V} {G : SimpleGraph V} (h : τ.IsValid G) :
    s(τ.a, τ.b) ≠ s(τ.c, τ.d) := by
  rcases (τ.isValid_iff G).mp h with ⟨_, hac, had, _, _, _, _, _, _, _⟩
  rw [ne_eq, Sym2.eq_iff]
  rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hac h1; exact had h1]

private lemma twoSwitch_added_disjoint {τ : TwoSwitch V} {G : SimpleGraph V} (h : τ.IsValid G) :
    Disjoint (s(τ.a, τ.c) : Set V) (s(τ.b, τ.d) : Set V) := by
  rcases (τ.isValid_iff G).mp h with ⟨hab, _, had, hbc, _, hcd, _, _, _, _⟩
  rw [Set.disjoint_left]
  intro v hv1 hv2
  simp only [SetLike.mem_coe, Sym2.mem_iff] at hv1 hv2
  rcases hv1 with rfl | rfl <;> rcases hv2 with h1 | h2
  · exact hab h1
  · exact had h2
  · exact hbc h1.symm
  · exact hcd h2

private lemma twoSwitch_added_ne {τ : TwoSwitch V} {G : SimpleGraph V} (h : τ.IsValid G) :
    s(τ.a, τ.c) ≠ s(τ.b, τ.d) := fun heq ↦
  Set.disjoint_left.mp (twoSwitch_added_disjoint h) (Sym2.mem_mk_left _ _)
    (heq ▸ Sym2.mem_mk_left _ _)

/-- **Lemma `\label{matchlem1}`** (Subsection 8.1, L1251–1260): if `M` is a maximum matching of
`G` and `τ` is a 2-switch between edges `e₁` and `e₂` that are either both in `M` or both outside
`M`, then $\mu(G) \le \mu(\tau(G))$. -/
theorem matchlem1 [Fintype V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) (hcard : M.card = G.maxMatchingSize)
    {τ : TwoSwitch V} {e₁ e₂ : Sym2 V} (hτ : τ.IsBetween G e₁ e₂)
    (hcase : (e₁ ∈ M ∧ e₂ ∈ M) ∨ (e₁ ∉ M ∧ e₂ ∉ M)) :
    G.maxMatchingSize ≤ (τ.apply G).maxMatchingSize := by
  classical
  have hval : τ.IsValid G := ((τ.isBetween_iff G e₁ e₂).mp hτ).1
  rcases hcase with ⟨he₁, he₂⟩ | ⟨hn₁, hn₂⟩
  · have hmem : s(τ.a, τ.b) ∈ M ∧ s(τ.c, τ.d) ∈ M := (twoSwitch_removed_mem_iff hτ).elim
      (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ he₁, h2 ▸ he₂⟩) fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ he₂, h2 ▸ he₁⟩
    let M' : Finset (Sym2 V) := (M.erase s(τ.a, τ.b)).erase s(τ.c, τ.d)
    have hcd_er : s(τ.c, τ.d) ∈ M.erase s(τ.a, τ.b) :=
      Finset.mem_erase.mpr ⟨(twoSwitch_removed_ne hval).symm, hmem.2⟩
    have hM'card : M'.card + 2 = M.card := by
      have h1 := Finset.card_erase_add_one hcd_er; have h2 := Finset.card_erase_add_one hmem.1
      dsimp only [M']; omega
    have hnot_vert : ∀ e ∈ M', τ.a ∉ e ∧ τ.b ∉ e ∧ τ.c ∉ e ∧ τ.d ∉ e := fun e heM' ↦ by
      obtain ⟨hncd, he2⟩ := Finset.mem_erase.mp heM'
      obtain ⟨hnab, heM⟩ := Finset.mem_erase.mp he2
      exact ⟨fun ha ↦ hnab (hM.eq_of_mem heM hmem.1 ha (Sym2.mem_mk_left _ _)),
        fun hb ↦ hnab (hM.eq_of_mem heM hmem.1 hb (Sym2.mem_mk_right _ _)),
        fun hc ↦ hncd (hM.eq_of_mem heM hmem.2 hc (Sym2.mem_mk_left _ _)),
        fun hd ↦ hncd (hM.eq_of_mem heM hmem.2 hd (Sym2.mem_mk_right _ _))⟩
    let N : Finset (Sym2 V) := insert s(τ.a, τ.c) (insert s(τ.b, τ.d) M')
    have hbd_not : s(τ.b, τ.d) ∉ M' := fun hm ↦ (hnot_vert _ hm).2.1 (Sym2.mem_mk_left _ _)
    have hac_not : s(τ.a, τ.c) ∉ insert s(τ.b, τ.d) M' := by
      rw [Finset.mem_insert, not_or]
      exact ⟨twoSwitch_added_ne hval, fun hm ↦ (hnot_vert _ hm).1 (Sym2.mem_mk_left _ _)⟩
    have hNcard : N.card = M.card := by
      dsimp only [N]
      rw [Finset.card_insert_of_notMem hac_not, Finset.card_insert_of_notMem hbd_not]; omega
    have hN : (τ.apply G).IsMatchingSet (N : Set (Sym2 V)) := by
      rw [isMatchingSet_iff]
      refine ⟨fun e heN ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · rw [τ.edgeSet_apply_of_isValid hval]
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp heN) with rfl | heN'
        · exact Or.inr (Or.inl rfl)
        · rcases Finset.mem_insert.mp heN' with rfl | heM'
          · exact Or.inr (Or.inr rfl)
          · obtain ⟨h1, heM'2⟩ := Finset.mem_erase.mp heM'
            obtain ⟨h2, heM⟩ := Finset.mem_erase.mp heM'2
            exact Or.inl ⟨hM.1 heM, by simp [h2, h1]⟩
      · simp only [N, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        have d_ac : ∀ e ∈ M', Disjoint (s(τ.a, τ.c) : Set V) (e : Set V) := fun e he ↦
          Set.disjoint_left.mpr fun v hv1 hv2 ↦ (Sym2.mem_iff.mp hv1).elim
            (fun h ↦ (hnot_vert e he).1 (h ▸ hv2)) (fun h ↦ (hnot_vert e he).2.2.1 (h ▸ hv2))
        have d_bd : ∀ e ∈ M', Disjoint (s(τ.b, τ.d) : Set V) (e : Set V) := fun e he ↦
          Set.disjoint_left.mpr fun v hv1 hv2 ↦ (Sym2.mem_iff.mp hv1).elim
            (fun h ↦ (hnot_vert e he).2.1 (h ▸ hv2)) (fun h ↦ (hnot_vert e he).2.2.2 (h ▸ hv2))
        rcases hx with rfl | rfl | hxM' <;> rcases hy with rfl | rfl | hyM'
        exacts [absurd rfl hxy, twoSwitch_added_disjoint hval, d_ac y hyM',
          (twoSwitch_added_disjoint hval).symm, absurd rfl hxy, d_bd y hyM',
          (d_ac x hxM').symm, (d_bd x hxM').symm,
          hM.2 (Finset.mem_erase.mp (Finset.mem_erase.mp hxM').2).2
            (Finset.mem_erase.mp (Finset.mem_erase.mp hyM').2).2 hxy]
    exact hcard ▸ hNcard ▸ hN.card_le_maxMatchingSize
  · have hnot : s(τ.a, τ.b) ∉ M ∧ s(τ.c, τ.d) ∉ M := (twoSwitch_removed_mem_iff hτ).elim
      (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hn₁, h2 ▸ hn₂⟩) fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hn₂, h2 ▸ hn₁⟩
    have hM' : (τ.apply G).IsMatchingSet (M : Set (Sym2 V)) := by
      rw [isMatchingSet_iff]; refine ⟨fun e he ↦ ?_, hM.2⟩
      rw [τ.edgeSet_apply_of_isValid hval]
      exact Or.inl ⟨hM.1 he, fun hm ↦ hm.elim (fun h ↦ hnot.1 (h ▸ he)) fun h ↦ hnot.2 (h ▸ he)⟩
    exact hcard ▸ hM'.card_le_maxMatchingSize

/-- **Lemma `\label{matchlem2}`** (Subsection 8.1, L1262–1269): if `M` is a maximum matching of
`G` and `τ` is a 2-switch between `e₁ ∈ M` and `e₂ ∉ M`, then $\mu(G) - 1 \le \mu(\tau(G))$. -/
theorem matchlem2 [Fintype V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) (hcard : M.card = G.maxMatchingSize)
    {τ : TwoSwitch V} {e₁ e₂ : Sym2 V} (hτ : τ.IsBetween G e₁ e₂)
    (he₁ : e₁ ∈ M) (he₂ : e₂ ∉ M) :
    G.maxMatchingSize - 1 ≤ (τ.apply G).maxMatchingSize := by
  classical
  have hval : τ.IsValid G := ((τ.isBetween_iff G e₁ e₂).mp hτ).1
  let M' : Finset (Sym2 V) := M.erase e₁
  have hM' : (τ.apply G).IsMatchingSet (M' : Set (Sym2 V)) := by
    rw [isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, hM.2.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))⟩
    obtain ⟨hne₁, heM⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp he)
    have hne₂ : e ≠ e₂ := fun heq ↦ he₂ (heq ▸ heM)
    rw [τ.edgeSet_apply_of_isValid hval]; refine Or.inl ⟨hM.1 heM, fun hmem ↦ ?_⟩
    rcases twoSwitch_removed_mem_iff hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hmem with rfl | rfl <;> [exact hne₁ h1; exact hne₂ h2]
    · rcases hmem with rfl | rfl <;> [exact hne₂ h1; exact hne₁ h2]
  have hcard' : M'.card = M.card - 1 := Finset.card_erase_of_mem he₁
  have hle := hM'.card_le_maxMatchingSize; omega

/-- **Theorem `\label{matching_stable}`** (Subsection 8.1, L1273–1280): the matching number
$\mu(G)$ is 2-switch-stable. -/
theorem matching_stable [Fintype V] :
    IsStable (fun G : SimpleGraph V ↦ (G.maxMatchingSize : ℤ)) := by
  refine isStable_of_sub_one_le fun G τ hτ ↦ ?_
  obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  let e₁ := s(τ.a, τ.b); let e₂ := s(τ.c, τ.d)
  have hbtw₁ : τ.IsBetween G e₁ e₂ := (τ.isBetween_iff G e₁ e₂).mpr ⟨hτ, Or.inl ⟨rfl, rfl⟩⟩
  have hbtw₂ : τ.IsBetween G e₂ e₁ := (τ.isBetween_iff G e₂ e₁).mpr ⟨hτ, Or.inr ⟨rfl, rfl⟩⟩
  by_cases h1 : e₁ ∈ M <;> by_cases h2 : e₂ ∈ M
  · have hle := matchlem1 hM hcard hbtw₁ (Or.inl ⟨h1, h2⟩); omega
  · have hle := matchlem2 hM hcard hbtw₁ h1 h2; omega
  · have hle := matchlem2 hM hcard hbtw₂ h2 h1; omega
  · have hle := matchlem1 hM hcard hbtw₁ (Or.inr ⟨h1, h2⟩); omega

/-- Valid 2-switches preserve `SimpleGraph.IsIsolateFree` on finite graphs because they preserve
every vertex degree. -/
theorem isIsolateFree_twoSwitch_apply_iff [Finite V] (G : SimpleGraph V) (τ : TwoSwitch V) :
    (τ.apply G).IsIsolateFree ↔ G.IsIsolateFree := by
  have hd := τ.hasDegreeSeq_apply
    ((hasDegreeSeq_iff (fun v ↦ (G.neighborSet v).ncard) G).mpr fun _ ↦ rfl)
  simp only [isIsolateFree_def]; refine forall_congr' fun v ↦ ?_
  rw [← Set.ncard_pos (Set.toFinite _), ← Set.ncard_pos (Set.toFinite _),
    (hasDegreeSeq_iff _ _).mp hd v]

/-- If every entry of `d` is at least `1`, every finite realization of `d` is isolate-free. -/
theorem isIsolateFree_of_hasDegreeSeq [Finite V] {d : V → ℕ} (hd : ∀ v, 1 ≤ d v)
    {G : SimpleGraph V} (hG : HasDegreeSeq d G) : G.IsIsolateFree := by
  rw [isIsolateFree_def]; intro v
  rw [← Set.ncard_pos (Set.toFinite _), (hasDegreeSeq_iff d G).mp hG v]; exact hd v

/-- Graphs with an isolated vertex have no edge covers, so `edgeCoverNumber G = 0`. -/
theorem edgeCoverNumber_eq_zero_of_not_isIsolateFree [Fintype V] {G : SimpleGraph V}
    (hniso : ¬ G.IsIsolateFree) : edgeCoverNumber G = 0 := by
  rw [isIsolateFree_iff] at hniso; push Not at hniso; rcases hniso with ⟨v, hv⟩
  have hemp : G.edgeCoverFinsets = ∅ := by
    ext F
    simp only [PaperLib.SimpleGraph.mem_edgeCoverFinsets, PaperLib.SimpleGraph.isEdgeCover_iff,
      Finset.notMem_empty, iff_false, not_and]
    intro hsub hcov; obtain ⟨e, heF, hve⟩ := hcov v
    induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact hv b (hsub heF)
      · exact hv a (hsub heF).symm
  have hset : {k : ℕ | ∃ F ∈ G.edgeCoverFinsets, F.card = k} = ∅ := by ext k; simp [hemp]
  rw [edgeCoverNumber_def, hset, Nat.sInf_empty]

private lemma edgeFinset_mem_edgeCoverFinsets [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hiso : G.IsIsolateFree) : G.edgeFinset ∈ G.edgeCoverFinsets := by
  rw [PaperLib.SimpleGraph.mem_edgeCoverFinsets, G.coe_edgeFinset,
    PaperLib.SimpleGraph.isEdgeCover_edgeSet_iff]
  exact (isIsolateFree_iff G).mp hiso

/-- **Gallai's edge-cover / matching identity** (Subsection 8.1, L1298): for every finite
isolate-free simple graph `G`, $\epsilon(G) + \mu(G) = |V(G)|$. -/
theorem edgeCoverNumber_add_maxMatchingSize [Fintype V] {G : SimpleGraph V}
    (hiso : G.IsIsolateFree) :
    edgeCoverNumber G + G.maxMatchingSize = Fintype.card V := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    let U : Finset V := (edgeMatchingVerts M)ᶜ
    have hchoose : ∀ v : V, ∃ w : V, G.Adj v w := (isIsolateFree_iff G).mp hiso
    let pickEdge : V → Sym2 V := fun v ↦ s(v, (hchoose v).choose)
    let F : Finset (Sym2 V) := M ∪ U.image pickEdge
    have hF : F ∈ G.edgeCoverFinsets := by
      rw [PaperLib.SimpleGraph.mem_edgeCoverFinsets, PaperLib.SimpleGraph.isEdgeCover_iff]
      refine ⟨fun e he ↦ ?_, fun v ↦ ?_⟩
      · rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with heM | heU
        · exact hM.1 heM
        · rcases Finset.mem_image.mp heU with ⟨u, _, rfl⟩; exact (hchoose u).choose_spec
      · by_cases hv : v ∈ edgeMatchingVerts M
        · obtain ⟨e, heM, hve⟩ := mem_edgeMatchingVerts_iff.mp hv
          exact ⟨e, Finset.mem_coe.mpr (Finset.mem_union_left _ heM), hve⟩
        · exact ⟨pickEdge v, Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hv))),
            Sym2.mem_mk_left _ _⟩
    have hec_le : edgeCoverNumber G ≤ F.card := by
      rw [edgeCoverNumber_def]; exact Nat.sInf_le ⟨F, hF, rfl⟩
    have hF_le : F.card ≤ M.card + U.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have hsplit := Finset.card_add_card_compl (edgeMatchingVerts M)
    rw [hM.card_edgeMatchingVerts, hcard] at hsplit
    change 2 * G.maxMatchingSize + U.card = Fintype.card V at hsplit; omega
  · obtain ⟨F, hF, hFcard⟩ := Nat.sInf_mem
      (⟨G.edgeFinset.card, G.edgeFinset, edgeFinset_mem_edgeCoverFinsets hiso, rfl⟩ :
        ({k : ℕ | ∃ F ∈ G.edgeCoverFinsets, F.card = k}).Nonempty)
    rw [← edgeCoverNumber_def] at hFcard
    have hFcov : PaperLib.SimpleGraph.IsEdgeCover G (F : Set (Sym2 V)) :=
      (PaperLib.SimpleGraph.mem_edgeCoverFinsets G F).mp hF
    let H : SimpleGraph V := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
    have hH_edges : H.edgeSet = (F : Set (Sym2 V)) := by
      ext e; induction e using Sym2.ind with | _ a b =>
        exact ⟨fun h ↦ ((fromEdgeSet_adj ..).mp h).1, fun h ↦ (fromEdgeSet_adj ..).mpr
          ⟨h, (hFcov.1 h).ne⟩⟩
    have hcomp_ex : ∀ C : H.ConnectedComponent,
        ∃ e : Sym2 V, e ∈ F ∧ ∀ z : V, z ∈ e → z ∈ C.supp := fun C ↦ by
      obtain ⟨v, hvC⟩ := C.nonempty_supp; obtain ⟨e, heF, hve⟩ := hFcov.2 v
      refine ⟨e, heF, fun z hze ↦ ?_⟩
      induction e using Sym2.ind with | _ a b =>
        have hadjH : H.Adj a b := (fromEdgeSet_adj ..).mpr ⟨heF, (hFcov.1 heF).ne⟩
        simp only [Sym2.mem_iff] at hve hze
        rcases hve with rfl | rfl <;> rcases hze with rfl | rfl
        exacts [hvC, C.mem_supp_of_adj_mem_supp hvC hadjH,
          C.mem_supp_of_adj_mem_supp hvC hadjH.symm, hvC]
    let compEdge : H.ConnectedComponent → Sym2 V := fun C ↦ (hcomp_ex C).choose
    have hcompEdge_spec : ∀ C : H.ConnectedComponent,
        compEdge C ∈ F ∧ ∀ z : V, z ∈ compEdge C → z ∈ C.supp := fun C ↦ (hcomp_ex C).choose_spec
    have hcompEdge_inj : Function.Injective compEdge := fun C₁ C₂ heq ↦ by
      obtain ⟨v, hv⟩ : ∃ v : V, v ∈ compEdge C₁ := by
        induction compEdge C₁ using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
      exact ConnectedComponent.eq_of_common_vertex
        ((hcompEdge_spec C₁).2 v hv) ((hcompEdge_spec C₂).2 v (heq ▸ hv))
    have : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
    let M₀ : Finset (Sym2 V) := Finset.univ.image compEdge
    have hM₀_card : M₀.card = Nat.card H.ConnectedComponent := by
      rw [Finset.card_image_of_injective _ hcompEdge_inj, Finset.card_univ,
        Nat.card_eq_fintype_card]
    have hM₀ : G.IsMatchingSet (M₀ : Set (Sym2 V)) := by
      rw [isMatchingSet_iff]; refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨C, _, rfl⟩
        exact hFcov.1 (hcompEdge_spec C).1
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨C₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨C₂, _, rfl⟩
        have hCne : C₁ ≠ C₂ := fun h ↦ hne (congrArg compEdge h)
        rw [Set.disjoint_left]
        exact fun v hv₁ hv₂ ↦ hCne (ConnectedComponent.eq_of_common_vertex
          ((hcompEdge_spec C₁).2 v hv₁) ((hcompEdge_spec C₂).2 v hv₂))
    have hle_match : Nat.card H.ConnectedComponent ≤ G.maxMatchingSize :=
      hM₀_card ▸ hM₀.card_le_maxMatchingSize
    have hverts := H.card_verts_le_card_edgeFinset_add_card_connectedComponent
    rw [← Set.ncard_coe_finset, coe_edgeFinset, hH_edges, Set.ncard_coe_finset, hFcard]
      at hverts
    omega

/-- Isolate-free single-step stability bound for the edge-covering number via Gallai's identity:
if `G` has no isolated vertices and `τ` is valid on `G`, then
$|\epsilon(\tau(G)) - \epsilon(G)| \le 1$. -/
theorem abs_edgeCoverNumber_apply_sub_le_one_of_isIsolateFree [Fintype V] {G : SimpleGraph V}
    (hiso : G.IsIsolateFree) (τ : TwoSwitch V) (hτ : τ.IsValid G) :
    |(edgeCoverNumber (τ.apply G) : ℤ) - (edgeCoverNumber G : ℤ)| ≤ 1 := by
  have hiso' : (τ.apply G).IsIsolateFree := (isIsolateFree_twoSwitch_apply_iff G τ).mpr hiso
  have h1 := edgeCoverNumber_add_maxMatchingSize hiso
  have h2 := edgeCoverNumber_add_maxMatchingSize hiso'
  have hmu := (isStable_iff_forall_twoSwitch _).mp matching_stable G τ hτ
  rw [abs_le] at hmu ⊢
  omega

/-- **Corollary `\label{edgecover_stable}`** (Subsection 8.1, L1291–1299), guarded to isolate-free
degree sequences (`∀ v, 1 ≤ d v`) where Gallai's identity $\epsilon(G) = |G| - \mu(G)$ holds. -/
theorem edgecover_stable_of_forall_pos_deg [Fintype V] {d : V → ℕ} (hd : ∀ v, 1 ≤ d v) :
    IsStableIn d Set.univ (fun G : SimpleGraph V ↦ (edgeCoverNumber G : ℤ)) :=
  (isStableIn_iff _ _ _).mpr fun G _ τ hτ _ ↦
    abs_edgeCoverNumber_apply_sub_le_one_of_isIsolateFree
      (isIsolateFree_of_hasDegreeSeq hd G.2) τ hτ

/-- Unconditional 2-switch stability of `edgeCoverNumber` (using `edgeCoverNumber G = 0` when `G`
has isolated vertices, preserved by every 2-switch). -/
theorem edgecover_stable [Fintype V] :
    IsStable (fun G : SimpleGraph V ↦ (edgeCoverNumber G : ℤ)) := by
  rw [isStable_iff_forall_twoSwitch]; intro G τ hτ
  by_cases hiso : G.IsIsolateFree
  · exact abs_edgeCoverNumber_apply_sub_le_one_of_isIsolateFree hiso τ hτ
  · have hniso' : ¬ (τ.apply G).IsIsolateFree :=
      fun h ↦ hiso ((isIsolateFree_twoSwitch_apply_iff G τ).mp h)
    rw [edgeCoverNumber_eq_zero_of_not_isIsolateFree hiso,
      edgeCoverNumber_eq_zero_of_not_isIsolateFree hniso']; simp

/-- **Theorem (Subsection 8.1, L1301–1307)**: the matching number $\mu$ has the interval property
on every connected induced subgraph of $\mathcal{G}(d)$. -/
theorem matching_hasIntervalProperty [Fintype V] (d : V → ℕ) :
    HasIntervalProperty d (fun G : SimpleGraph V ↦ (G.maxMatchingSize : ℤ)) :=
  stable_implies_int_prop matching_stable d

/-- **Theorem (Subsection 8.1, L1301–1307)**: the edge-covering number $\epsilon$ has the interval
property on every connected induced subgraph of $\mathcal{G}(d)$. -/
theorem edgecover_hasIntervalProperty [Fintype V] (d : V → ℕ) :
    HasIntervalProperty d (fun G : SimpleGraph V ↦ (edgeCoverNumber G : ℤ)) :=
  stable_implies_int_prop edgecover_stable d

/-- Non-degenerate isolate-free specialization of the edge-covering interval property for degree
sequences with `∀ v, 1 ≤ d v`. -/
theorem edgecover_hasIntervalProperty_of_forall_pos_deg [Fintype V] {d : V → ℕ}
    (hd : ∀ v, 1 ≤ d v) {S : Set (DegreeRealization d)}
    (hconn : ((realizationGraph d).induce S).Connected) :
    HasIntervalPropertyIn d S (fun G : SimpleGraph V ↦ (edgeCoverNumber G : ℤ)) :=
  printparamgeneral hconn ((edgecover_stable_of_forall_pos_deg hd).mono (Set.subset_univ S))

end MatchingAndEdgeCover

/-! ### 2. Bevis–Gutman Adjacency Rank and Nullity on Forests -/

section ForestRankAndNullity

universe u

private lemma maxMatchingSize_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).maxMatchingSize = 0 := by
  refine Nat.le_zero.mp ((maxMatchingSize_le_iff).mpr fun M hM ↦ ?_)
  have hM0 : M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by simpa using hM.1 he
  simp [hM0]

private lemma exists_leaf_edge_of_isAcyclic_of_edgeFinset_nonempty {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) (hne : F.edgeFinset.Nonempty) :
    ∃ ℓ u : V, ℓ ≠ u ∧ F.Adj ℓ u ∧ F.neighborFinset ℓ = {u} := by
  classical
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ x y =>
    have hxy : F.Adj x y := F.mem_edgeFinset.mp he
    let C := F.connectedComponentMk x
    let T := C.toSimpleGraph
    have hT : T.IsTree := hF.isTree_connectedComponent C
    have hxC : x ∈ C := ConnectedComponent.connectedComponentMk_mem
    have hyC : y ∈ C := C.mem_supp_of_adj_mem_supp hxC hxy
    have : Nontrivial C := ⟨⟨x, hxC⟩, ⟨y, hyC⟩, Subtype.coe_ne_coe.mp hxy.ne⟩
    obtain ⟨ℓC, hdegℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨uC, hℓuC, huniqC⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hdegℓ
    have hℓu : F.Adj ℓC.1 uC.1 := (C.toSimpleGraph_adj ℓC.2 uC.2).mp hℓuC
    refine ⟨ℓC.1, uC.1, hℓu.ne, hℓu, ?_⟩
    ext w
    rw [F.mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun hℓw ↦ ?_, fun hwu ↦ hwu ▸ hℓu⟩
    have hwC : w ∈ C := C.mem_supp_of_adj_mem_supp ℓC.2 hℓw
    exact congrArg Subtype.val (huniqC ⟨w, hwC⟩ ((C.toSimpleGraph_adj ℓC.2 hwC).mpr hℓw))

private lemma maxMatchingSize_eq_induce_compl_pair_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {ℓ u : V}
    (_hne : ℓ ≠ u) (hℓu : F.Adj ℓ u) (hNℓ : F.neighborFinset ℓ = {u}) :
    F.maxMatchingSize = (F.induce (({ℓ, u} : Finset V) : Set V)ᶜ).maxMatchingSize + 1 := by
  let S : Set V := (({ℓ, u} : Finset V) : Set V)ᶜ
  let F' := F.induce S
  have hℓS : ℓ ∉ S := by simp [S]
  have huS : u ∉ S := by simp [S]
  have huniq : ∀ w : V, F.Adj ℓ w → w = u := fun w hw ↦ by
    have := F.mem_neighborFinset ℓ w |>.mpr hw; rwa [hNℓ, Finset.mem_singleton] at this
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := F.exists_isMatchingSet_card_eq_maxMatchingSize
    let M_bad := M.filter fun e ↦ ℓ ∈ e ∨ u ∈ e
    let M_good := M.filter fun e ↦ ¬ (ℓ ∈ e ∨ u ∈ e)
    have hbad_le : M_bad.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      have mem_u : ∀ e ∈ M_bad, u ∈ e := fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨heM, hℓe | hue⟩
        · induction e using Sym2.ind with | _ a b =>
            have hab : F.Adj a b := hM.1 heM
            rcases Sym2.mem_iff.mp hℓe with rfl | rfl
            · rw [huniq b hab]; exact Sym2.mem_mk_right _ _
            · rw [huniq a hab.symm]; exact Sym2.mem_mk_left _ _
        · exact hue
      exact hM.eq_of_mem (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1
        (mem_u e₁ he₁) (mem_u e₂ he₂)
    have hsplit := Finset.card_filter_add_card_filter_not (s := M) (p := fun e ↦ ℓ ∈ e ∨ u ∈ e)
    change M_bad.card + M_good.card = M.card at hsplit
    let M' : Finset (Sym2 S) :=
      Finset.univ.filter fun e' : Sym2 S ↦ Sym2.map Subtype.val e' ∈ M_good
    have hM'card : M'.card = M_good.card := by
      refine Finset.card_bij (fun e' _ ↦ Sym2.map Subtype.val e')
        (fun e' he' ↦ (Finset.mem_filter.mp he').2)
        (fun _ _ _ _ heq ↦ Sym2.map.injective Subtype.val_injective heq) fun e he ↦ ?_
      have hnot : ¬ (ℓ ∈ e ∨ u ∈ e) := (Finset.mem_filter.mp he).2
      have memS : ∀ v ∈ e, v ∈ S := fun v hv ↦ by
        simp only [S, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hnot (Or.inl (h ▸ hv)), fun h ↦ hnot (Or.inr (h ▸ hv))⟩
      induction e using Sym2.ind with | _ a b =>
        exact ⟨s(⟨a, memS a (Sym2.mem_mk_left _ _)⟩, ⟨b, memS b (Sym2.mem_mk_right _ _)⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using he⟩, rfl⟩
    have hM' : F'.IsMatchingSet (M' : Set (Sym2 S)) := by
      rw [isMatchingSet_iff]
      refine ⟨fun e' he' ↦ ?_, fun e₁' he₁' e₂' he₂' hne' ↦ ?_⟩
      · have hmg := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2
        induction e' using Sym2.ind with | _ a b => exact hM.1 (Finset.mem_filter.mp hmg).1
      · have hm₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he₁')).2).1
        have hm₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he₂')).2).1
        have hdisj := hM.2 hm₁ hm₂ fun h ↦ hne' (Sym2.map.injective Subtype.val_injective h)
        dsimp only at hdisj ⊢; rw [Set.disjoint_left] at hdisj ⊢
        exact fun w hw₁ hw₂ ↦
          hdisj (Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩) (Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩)
    have hgood_le := hM'.card_le_maxMatchingSize
    change M'.card ≤ (F.induce (({ℓ, u} : Finset V) : Set V)ᶜ).maxMatchingSize at hgood_le
    omega
  · obtain ⟨M', hM', hcard'⟩ := F'.exists_isMatchingSet_card_eq_maxMatchingSize
    let M : Finset (Sym2 V) := insert s(ℓ, u) (M'.image (Sym2.map Subtype.val))
    have hnot : s(ℓ, u) ∉ M'.image (Sym2.map Subtype.val) := by
      rintro hmem; rcases Finset.mem_image.mp hmem with ⟨e', _, heq⟩
      rcases Sym2.mem_map.mp (heq ▸ Sym2.mem_mk_left _ _) with ⟨w, _, hw⟩
      exact hℓS (hw ▸ w.2)
    have hMcard : M.card = M'.card + 1 := by
      dsimp only [M]; rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    have hM : F.IsMatchingSet (M : Set (Sym2 V)) := by
      rw [isMatchingSet_iff]
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne' ↦ ?_⟩
      · simp only [M, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
          Finset.mem_coe] at he
        rcases he with rfl | ⟨e', he', rfl⟩
        · exact hℓu
        · induction e' using Sym2.ind with | _ a b => exact hM'.1 he'
      · simp only [M, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
          Finset.mem_coe] at he₁ he₂
        have disj_lu : ∀ e' ∈ M', Disjoint (s(ℓ, u) : Set V)
            ((Sym2.map Subtype.val e' : Sym2 V) : Set V) := fun e' _ ↦
          Set.disjoint_left.mpr fun v hv1 hv2 ↦ by
            rcases Sym2.mem_map.mp hv2 with ⟨w, _, rfl⟩
            rcases Sym2.mem_iff.mp hv1 with h | h <;> [exact hℓS (h ▸ w.2); exact huS (h ▸ w.2)]
        rcases he₁ with rfl | ⟨e₁', he₁', rfl⟩ <;> rcases he₂ with rfl | ⟨e₂', he₂', rfl⟩
        exacts [absurd rfl hne', disj_lu e₂' he₂', (disj_lu e₁' he₁').symm, by
          have hdisj := hM'.2 he₁' he₂' fun h ↦ hne' (congrArg (Sym2.map Subtype.val) h)
          dsimp only at hdisj ⊢; rw [Set.disjoint_left] at hdisj ⊢; intro v hv₁ hv₂
          rcases Sym2.mem_map.mp hv₁ with ⟨w₁, hw₁, rfl⟩
          rcases Sym2.mem_map.mp hv₂ with ⟨w₂, hw₂, hw_eq⟩
          exact hdisj hw₁ (Subtype.ext hw_eq.symm ▸ hw₂)]
    have hle := hM.card_le_maxMatchingSize
    change M.card ≤ F.maxMatchingSize at hle
    change M'.card = (F.induce (({ℓ, u} : Finset V) : Set V)ᶜ).maxMatchingSize at hcard'
    omega

private lemma adjMatrix_nullity_eq_induce_compl_pair {V K : Type*} [Fintype V] [DecidableEq V]
    [Field K] {F : SimpleGraph V} [DecidableRel F.Adj] {ℓ u : V}
    (hne : ℓ ≠ u) (hℓu : F.Adj ℓ u) (hNℓ : F.neighborFinset ℓ = {u}) :
    (F.adjMatrix K).nullity =
      ((F.induce (({ℓ, u} : Finset V) : Set V)ᶜ).adjMatrix K).nullity := by
  let T : Finset V := {ℓ, u}; let S : Set V := (T : Set V)ᶜ; let F' := F.induce S
  have hℓS : ℓ ∉ S := by simp [S, T]
  have huS : u ∉ S := by simp [S, T]
  have huniq : ∀ w : V, F.Adj ℓ w → w = u := fun w hw ↦ by
    have := F.mem_neighborFinset ℓ w |>.mpr hw; rwa [hNℓ, Finset.mem_singleton] at this
  have hsum_split : ∀ f : V → K, ∑ v : V, f v = f ℓ + f u + ∑ w : S, f w.1 := fun f ↦ by
    have hTc : ∑ v ∈ Tᶜ, f v = ∑ w : S, f w.1 := (Finset.sum_coe_sort Tᶜ f).symm.trans
      (Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ by simp [S, T]) _ _ fun _ ↦ rfl)
    rw [← Finset.sum_add_sum_compl T f, show ∑ v ∈ T, f v = f ℓ + f u from Finset.sum_pair hne,
      hTc]
  have hker_u : ∀ x : V → K, (F.adjMatrix K).mulVec x = 0 → x u = 0 := fun x hx ↦ by
    have hℓ := congrFun hx ℓ; rwa [adjMatrix_mulVec_apply, hNℓ, Finset.sum_singleton] at hℓ
  have hker_ell : ∀ x : V → K, (F.adjMatrix K).mulVec x = 0 →
      x ℓ = -∑ w : S, F.adjMatrix K u w.1 * x w.1 := fun x hx ↦ by
    have hu_eq := congrFun hx u; change ∑ v : V, F.adjMatrix K u v * x v = 0 at hu_eq
    rw [hsum_split, hker_u x hx, mul_zero, add_zero] at hu_eq
    have huℓ : F.adjMatrix K u ℓ = 1 := by simp [adjMatrix_apply, hℓu.symm]
    rw [huℓ, one_mul] at hu_eq; exact eq_neg_of_add_eq_zero_left hu_eq
  have hker_S : ∀ x : V → K, (F.adjMatrix K).mulVec x = 0 →
      (F'.adjMatrix K).mulVec (fun w : S ↦ x w.1) = 0 := fun x hx ↦ by
    ext w; have hw_eq := congrFun hx w.1
    change ∑ v : V, F.adjMatrix K w.1 v * x v = 0 at hw_eq
    rw [hsum_split, hker_u x hx, mul_zero, add_zero] at hw_eq
    have hw_nℓ : ¬ F.Adj w.1 ℓ := fun hadj ↦
      w.2 (huniq w.1 hadj.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
    have hwℓ : F.adjMatrix K w.1 ℓ = 0 := by simp [adjMatrix_apply, hw_nℓ]
    rw [hwℓ, zero_mul, zero_add] at hw_eq
    change ∑ z : S, F'.adjMatrix K w z * x z.1 = 0; simpa [F', adjMatrix_apply] using hw_eq
  let invMap (y : S → K) : V → K := fun v ↦
    if hv : v ∈ S then y ⟨v, hv⟩ else if v = ℓ then -∑ w : S, F.adjMatrix K u w.1 * y w else 0
  have hinvS : ∀ y (w : S), invMap y w.1 = y w := fun y w ↦ by simp [invMap, w.2]
  have hinvℓ : ∀ y, invMap y ℓ = -∑ w : S, F.adjMatrix K u w.1 * y w :=
    fun y ↦ by simp [invMap, hℓS]
  have hinvu : ∀ y, invMap y u = 0 := fun y ↦ by simp [invMap, huS, hne.symm]
  let e : LinearMap.ker (F.adjMatrix K).mulVecLin ≃ₗ[K]
      LinearMap.ker (F'.adjMatrix K).mulVecLin :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨fun w : S ↦ x w.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢; exact hker_S x hx⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨y, hy⟩ ↦ ⟨invMap y, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy ⊢; ext v
        change ∑ z : V, F.adjMatrix K v z * invMap y z = 0
        rw [hsum_split, hinvℓ, hinvu, mul_zero, add_zero]; simp_rw [hinvS]
        by_cases hvℓ : v = ℓ
        · rw [hvℓ, show F.adjMatrix K ℓ ℓ = 0 by simp [adjMatrix_apply], zero_mul, zero_add]
          exact Finset.sum_eq_zero fun w _ ↦ by
            have hnw : ¬ F.Adj ℓ w.1 := fun hadj ↦ w.2 ((huniq w.1 hadj).symm ▸
              Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
            simp [adjMatrix_apply, hnw]
        by_cases hvu : v = u
        · rw [hvu, show F.adjMatrix K u ℓ = 1 by simp [adjMatrix_apply, hℓu.symm], one_mul,
            neg_add_cancel]
        have hvS : v ∈ S := by simp [S, T, hvℓ, hvu]
        have hnvℓ : ¬ F.Adj v ℓ := fun hadj ↦ hvu (huniq v hadj.symm)
        have hy_v := congrFun hy ⟨v, hvS⟩
        change ∑ w : S, F'.adjMatrix K ⟨v, hvS⟩ w * y w = 0 at hy_v
        rw [show F.adjMatrix K v ℓ = 0 by simp [adjMatrix_apply, hnvℓ], zero_mul, zero_add,
          show ∑ w : S, F.adjMatrix K v w.1 * y w = 0 by simpa [F', adjMatrix_apply] using hy_v]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx; ext v
        by_cases hvℓ : v = ℓ
        · rw [hvℓ]; exact (hinvℓ _).trans (hker_ell x hx).symm
        by_cases hvu : v = u
        · rw [hvu]; exact (hinvu _).trans (hker_u x hx).symm
        exact hinvS _ ⟨v, by simp [S, T, hvℓ, hvu]⟩
      right_inv := fun ⟨y, _⟩ ↦ by ext w; exact hinvS y w }
  rw [Matrix.nullity_def, Matrix.nullity_def]; exact e.finrank_eq

/-- **Bevis–Gutman Theorem** (Subsection 8.1, L1314–1315): for every finite acyclic graph `F`
and every field `K`, $\mathrm{rank}_K(A(F)) = 2\mu(F)$. -/
theorem rank_adjMatrix_eq_two_mul_maxMatchingSize_of_isAcyclic
    {V : Type u} (K : Type*) [Fintype V] [Field K] {F : SimpleGraph V}
    [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    (F.adjMatrix K).rank = 2 * F.maxMatchingSize := by
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] {G : SimpleGraph W}
      [DecidableRel G.Adj], Fintype.card W = n → G.IsAcyclic →
      (G.adjMatrix K).rank = 2 * G.maxMatchingSize from
    this (Fintype.card V) rfl hF
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro W _ G _ hcard hG
  have : DecidableEq W := Classical.decEq W
  by_cases hemp : G.edgeFinset = ∅
  · have hbot : G = ⊥ := G.edgeFinset_eq_empty.mp hemp
    rw [show G.adjMatrix K = 0 by ext i j; simp [hbot], Matrix.rank_zero,
      show G.maxMatchingSize = 0 from hbot ▸ maxMatchingSize_bot, mul_zero]
  · obtain ⟨ℓ, u, hne, hℓu, hNℓ⟩ :=
      exists_leaf_edge_of_isAcyclic_of_edgeFinset_nonempty hG
        (Finset.nonempty_iff_ne_empty.mpr hemp)
    let S : Set W := (({ℓ, u} : Finset W) : Set W)ᶜ
    have hcardS : Fintype.card S + 2 = Fintype.card W := by
      have hsplit := Nat.card_congr (Equiv.Set.sumCompl (({ℓ, u} : Finset W) : Set W))
      rw [Nat.card_sum, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]
        at hsplit
      simp only [← Nat.card_eq_fintype_card]; dsimp only [S]; omega
    have hih := ih (Fintype.card S) (by omega) rfl (hG.induce S)
    have hmatch := maxMatchingSize_eq_induce_compl_pair_add_one hne hℓu hNℓ
    have hnull := adjMatrix_nullity_eq_induce_compl_pair (K := K) hne hℓu hNℓ
    have hrnG := Matrix.rank_add_nullity (G.adjMatrix K)
    have hrnG' := Matrix.rank_add_nullity ((G.induce S).adjMatrix K)
    dsimp only [S] at hcardS hih hrnG'; omega

/-- Field-general version of Corollary `\label{rank_null}` (Subsection 8.1, L1316–1322): for
any field `K` and any f-switch `τ` on a finite forest `F`,
$|\mathrm{rank}(\tau(F)) - \mathrm{rank}(F)| = |\mathrm{null}(\tau(F)) - \mathrm{null}(F)|
\in \{0, 2\}$. -/
theorem rank_null_field {V : Type*} (K : Type*) [Fintype V] [Field K] {F : SimpleGraph V}
    {τ : TwoSwitch V} (hsw : IsFSwitch τ F)
    [DecidableRel F.Adj] [DecidableRel (τ.apply F).Adj] :
    |(((τ.apply F).adjMatrix K).rank : ℤ) - ((F.adjMatrix K).rank : ℤ)| =
      |(((τ.apply F).adjMatrix K).nullity : ℤ) - ((F.adjMatrix K).nullity : ℤ)| ∧
      |(((τ.apply F).adjMatrix K).rank : ℤ) - ((F.adjMatrix K).rank : ℤ)| ∈ ({0, 2} : Set ℤ) := by
  rcases (isFSwitch_iff τ F).mp hsw with ⟨hF, hτ, hF'⟩
  have hrkF := rank_adjMatrix_eq_two_mul_maxMatchingSize_of_isAcyclic K hF
  have hrkF' := rank_adjMatrix_eq_two_mul_maxMatchingSize_of_isAcyclic K hF'
  have hrnF := Matrix.rank_add_nullity (F.adjMatrix K)
  have hrnF' := Matrix.rank_add_nullity ((τ.apply F).adjMatrix K)
  have hstab := (isStable_iff_forall_twoSwitch _).mp matching_stable F τ hτ
  rw [abs_le] at hstab
  have hneg : (((τ.apply F).adjMatrix K).nullity : ℤ) - ((F.adjMatrix K).nullity : ℤ) =
      -((((τ.apply F).adjMatrix K).rank : ℤ) - ((F.adjMatrix K).rank : ℤ)) := by omega
  refine ⟨by rw [hneg, abs_neg], ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdiff : (((τ.apply F).adjMatrix K).rank : ℤ) - ((F.adjMatrix K).rank : ℤ) =
      2 * (((τ.apply F).maxMatchingSize : ℤ) - (F.maxMatchingSize : ℤ)) := by omega
  rcases (by omega : ((τ.apply F).maxMatchingSize : ℤ) - F.maxMatchingSize = -1 ∨
      ((τ.apply F).maxMatchingSize : ℤ) - F.maxMatchingSize = 0 ∨
      ((τ.apply F).maxMatchingSize : ℤ) - F.maxMatchingSize = 1) with h | h | h <;>
    simp [hdiff, h]

/-- **Corollary `\label{rank_null}`** (Subsection 8.1, L1316–1322): for any f-switch `τ` on a
finite forest `F`,
$|\mathrm{rank}(\tau(F)) - \mathrm{rank}(F)| = |\mathrm{null}(\tau(F)) - \mathrm{null}(F)|
\in \{0, 2\}$ for the real adjacency matrix `adjMatrix ℝ`. -/
theorem rank_null {V : Type*} [Fintype V] {F : SimpleGraph V} {τ : TwoSwitch V}
    (hsw : IsFSwitch τ F) [DecidableRel F.Adj] [DecidableRel (τ.apply F).Adj] :
    |(((τ.apply F).adjMatrix ℝ).rank : ℤ) - ((F.adjMatrix ℝ).rank : ℤ)| =
      |(((τ.apply F).adjMatrix ℝ).nullity : ℤ) - ((F.adjMatrix ℝ).nullity : ℤ)| ∧
      |(((τ.apply F).adjMatrix ℝ).rank : ℤ) - ((F.adjMatrix ℝ).rank : ℤ)| ∈ ({0, 2} : Set ℤ) :=
  rank_null_field ℝ hsw

end ForestRankAndNullity

/-! ### 3. Path-Covering Number Stability -/

section PathCoveringStability

variable {V : Type*}

/-- The empty spanning subgraph `⊥` is always a path covering of `G`. -/
theorem isPathCover_bot (G : SimpleGraph V) : IsPathCover G ⊥ :=
  (isPathCover_iff G ⊥).mpr ⟨bot_le, (isLinearForest_iff ⊥).mpr ⟨isAcyclic_bot, fun _ ↦ by simp⟩⟩

/-- The path-covering number of `G` is at most the component count of any path covering `Φ`. -/
theorem pathCoveringNumber_le_componentCount {G Φ : SimpleGraph V} (h : IsPathCover G Φ) :
    pathCoveringNumber G ≤ componentCount Φ := by
  rw [pathCoveringNumber_def]; exact Nat.sInf_le ⟨Φ, h, rfl⟩

/-- Every graph admits a path covering attaining `pathCoveringNumber G`. -/
theorem exists_isPathCover_componentCount_eq (G : SimpleGraph V) :
    ∃ Φ : SimpleGraph V, IsPathCover G Φ ∧ componentCount Φ = pathCoveringNumber G := by
  have hmem := Nat.sInf_mem
    (s := {k : ℕ | ∃ Φ : SimpleGraph V, IsPathCover G Φ ∧ componentCount Φ = k})
    ⟨componentCount (⊥ : SimpleGraph V), ⊥, isPathCover_bot G, rfl⟩
  rwa [← pathCoveringNumber_def] at hmem

private lemma isLinearForest_deleteEdges [Finite V] {Φ : SimpleGraph V} (hΦ : IsLinearForest Φ)
    (S : Set (Sym2 V)) : IsLinearForest (Φ.deleteEdges S) := by
  rw [isLinearForest_iff] at hΦ ⊢
  refine ⟨hΦ.1.anti (deleteEdges_le _), fun v ↦ ?_⟩
  have hsub : (Φ.deleteEdges S).neighborSet v ⊆ Φ.neighborSet v :=
    fun _ hw ↦ (deleteEdges_adj.mp hw).1
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hΦ.2 v)

private lemma isAcyclic_ncard_edgeSet_add_componentCount [Finite V] {Φ : SimpleGraph V}
    (hΦ : Φ.IsAcyclic) : Φ.edgeSet.ncard + componentCount Φ = Nat.card V := by
  rw [componentCount_def]; exact hΦ.ncard_edgeSet_add_card_connectedComponent

private lemma not_both_same_reachable_deleted {F : SimpleGraph V} {τ : TwoSwitch V}
    (hF : F.IsAcyclic) (hτ : τ.IsValid F) :
    ¬ ((F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).Reachable τ.a τ.c ∧
        (F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}).Reachable τ.b τ.d) := by
  rintro ⟨hac, hbd⟩
  rcases (τ.isValid_iff F).mp hτ with ⟨_, hac_ne, had_ne, _, _, _, hab, hcd, _, _⟩
  have hne : s(τ.c, τ.d) ≠ s(τ.a, τ.b) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hac_ne h1.symm; exact had_ne h2.symm]
  have hle : F.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)} ≤ F.deleteEdges {s(τ.a, τ.b)} :=
    fun _ _ h ↦ deleteEdges_adj.mpr
      ⟨(deleteEdges_adj.mp h).1, fun h1 ↦ (deleteEdges_adj.mp h).2 (Or.inl h1)⟩
  have hcd₁ : (F.deleteEdges {s(τ.a, τ.b)}).Adj τ.c τ.d := deleteEdges_adj.mpr ⟨hcd, hne⟩
  have hbr := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hF hab)
  exact hbr ((hac.mono hle).trans (hcd₁.reachable.trans (hbd.symm.mono hle)))

private lemma deleteEdges_pair_ncard_neighborSet_le_one {Φ : SimpleGraph V} [Finite V]
    (hdeg : ∀ v : V, (Φ.neighborSet v).ncard ≤ 2) {x y : V} (hxy : Φ.Adj x y)
    (S : Set (Sym2 V)) (hmem : s(x, y) ∈ S) :
    ((Φ.deleteEdges S).neighborSet x).ncard ≤ 1 := by
  have hsub : (Φ.deleteEdges S).neighborSet x ⊆ Φ.neighborSet x \ {y} := fun _ hw ↦
    ⟨(deleteEdges_adj.mp hw).1, fun hwy ↦ (deleteEdges_adj.mp hw).2 (hwy ▸ hmem)⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_sdiff_singleton_of_mem hxy] at hle; have := hdeg x; omega

private lemma isLinearForest_sup_edge_of_deg_le_one [Finite V] {H : SimpleGraph V}
    (hH : H.IsAcyclic) (hdeg : ∀ v : V, (H.neighborSet v).ncard ≤ 2) {x y : V}
    (hx : (H.neighborSet x).ncard ≤ 1) (hy : (H.neighborSet y).ncard ≤ 1)
    (hnr : ¬ H.Reachable x y) :
    IsLinearForest (H ⊔ SimpleGraph.edge x y) := by
  rw [isLinearForest_iff]
  refine ⟨hH.sup_edge_of_not_reachable hnr, fun v ↦ ?_⟩
  by_cases hvx : v = x
  · subst hvx
    have hsub : (H ⊔ SimpleGraph.edge v y).neighborSet v ⊆ insert y (H.neighborSet v) :=
      fun w hw ↦ hw.elim Or.inr fun ⟨hwE, _⟩ ↦ (Sym2.eq_iff.mp hwE).elim
        (fun ⟨_, h⟩ ↦ Or.inl h) fun ⟨h, _⟩ ↦ absurd (h ▸ .rfl) hnr
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le y (H.neighborSet v)).trans (by omega))
  by_cases hvy : v = y
  · subst hvy
    have hsub : (H ⊔ SimpleGraph.edge x v).neighborSet v ⊆ insert x (H.neighborSet v) :=
      fun w hw ↦ hw.elim Or.inr fun ⟨hwE, _⟩ ↦ (Sym2.eq_iff.mp hwE).elim
        (fun ⟨h, _⟩ ↦ absurd (h ▸ .rfl) hnr) fun ⟨_, h⟩ ↦ Or.inl h
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le x (H.neighborSet v)).trans (by omega))
  have hsub : (H ⊔ SimpleGraph.edge x y).neighborSet v ⊆ H.neighborSet v :=
    fun w hw ↦ hw.elim id fun ⟨hwE, _⟩ ↦ False.elim <|
      (Sym2.eq_iff.mp hwE).elim (fun ⟨h, _⟩ ↦ hvx h) fun ⟨h, _⟩ ↦ hvy h
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hdeg v)

private lemma pathCoveringNumber_apply_le_add_one_of_one_mem [Finite V]
    {G Φ : SimpleGraph V} {τ : TwoSwitch V} (hτ : τ.IsValid G) (hΦle : Φ ≤ G)
    (hΦlin : IsLinearForest Φ) (hΦcard : componentCount Φ = pathCoveringNumber G)
    {e₁ e₂ : Sym2 V} (hbtw : τ.IsBetween G e₁ e₂)
    (he₁ : e₁ ∈ Φ.edgeSet) (he₂ : e₂ ∉ Φ.edgeSet) :
    (pathCoveringNumber (τ.apply G) : ℤ) ≤ (pathCoveringNumber G : ℤ) + 1 := by
  let Φ' := Φ.deleteEdges {e₁}
  have hΦ'lin : IsLinearForest Φ' := isLinearForest_deleteEdges hΦlin _
  have hΦ'le : Φ' ≤ τ.apply G := fun u v huv ↦ by
    obtain ⟨huvΦ, hne₁⟩ := deleteEdges_adj.mp huv
    have hne₂ : s(u, v) ≠ e₂ := fun heq ↦ he₂ (heq ▸ huvΦ)
    rw [τ.adj_apply_of_isValid hτ]
    rcases twoSwitch_removed_mem_iff hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hΦle huvΦ, h1.symm ▸ hne₁, h2.symm ▸ hne₂⟩
    · exact Or.inl ⟨hΦle huvΦ, h1.symm ▸ hne₂, h2.symm ▸ hne₁⟩
  have hΦ'_edges : Φ'.edgeSet.ncard + 1 = Φ.edgeSet.ncard := by
    have heq : Φ'.edgeSet = Φ.edgeSet \ {e₁} := by
      ext e; induction e using Sym2.ind; simp [Φ']
    rw [heq, Set.ncard_sdiff_singleton_of_mem he₁]
    have hpos : 1 ≤ Φ.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, he₁⟩
    omega
  have hcomp := isAcyclic_ncard_edgeSet_add_componentCount ((isLinearForest_iff _).mp hΦlin).1
  have hcomp' := isAcyclic_ncard_edgeSet_add_componentCount ((isLinearForest_iff _).mp hΦ'lin).1
  have hpc_le := pathCoveringNumber_le_componentCount ((isPathCover_iff _ _).mpr ⟨hΦ'le, hΦ'lin⟩)
  omega

/-- **Theorem `\label{Teo_Stability_PathCovering}`** (Subsection 8.5, L1530–1550): the
path-covering number $\pi(G)$ is 2-switch-stable. -/
theorem Teo_Stability_PathCovering [Finite V] :
    IsStable (fun G : SimpleGraph V ↦ (pathCoveringNumber G : ℤ)) := by
  refine isStable_of_le_add_one fun G τ hτ ↦ ?_
  obtain ⟨Φ, hΦ, hΦcard⟩ := exists_isPathCover_componentCount_eq G
  rcases (isPathCover_iff G Φ).mp hΦ with ⟨hΦle, hΦlin⟩
  rcases (isLinearForest_iff Φ).mp hΦlin with ⟨hΦacyc, hΦdeg⟩
  have hcomp_eq := isAcyclic_ncard_edgeSet_add_componentCount hΦacyc
  rcases (τ.isValid_iff G).mp hτ with ⟨h1, hac, h3, h4, hbd, h6, _, _, nac, nbd⟩
  by_cases hab : s(τ.a, τ.b) ∈ Φ.edgeSet <;> by_cases hcd : s(τ.c, τ.d) ∈ Φ.edgeSet
  · have hΦab : Φ.Adj τ.a τ.b := hab
    have hΦcd : Φ.Adj τ.c τ.d := hcd
    have hτΦ : τ.IsValid Φ := (TwoSwitch.isValid_iff _ _).mpr
      ⟨h1, hac, h3, h4, hbd, h6, hΦab, hΦcd, fun h ↦ nac (hΦle h), fun h ↦ nbd (hΦle h)⟩
    let S : Set (Sym2 V) := {s(τ.a, τ.b), s(τ.c, τ.d)}
    let Φ₀ := Φ.deleteEdges S
    have hΦ₀_acyc : Φ₀.IsAcyclic := hΦacyc.anti (deleteEdges_le _)
    have hΦ₀_deg : ∀ v, (Φ₀.neighborSet v).ncard ≤ 2 :=
      fun v ↦ ((isLinearForest_iff _).mp (isLinearForest_deleteEdges hΦlin _)).2 v
    have ha1 := deleteEdges_pair_ncard_neighborSet_le_one hΦdeg hΦab S (by simp [S])
    have hb1 := deleteEdges_pair_ncard_neighborSet_le_one hΦdeg hΦab.symm S (by simp [S])
    have hc1 := deleteEdges_pair_ncard_neighborSet_le_one hΦdeg hΦcd S (by simp [S])
    have hd1 := deleteEdges_pair_ncard_neighborSet_le_one hΦdeg hΦcd.symm S (by simp [S])
    have hΦ₀_edges : Φ₀.edgeSet.ncard + 2 = Φ.edgeSet.ncard := by
      have hsub : S ⊆ Φ.edgeSet := fun e he ↦ by rcases he with rfl | rfl <;> assumption
      have hne_rem := twoSwitch_removed_ne hτΦ
      rw [show Φ₀.edgeSet = Φ.edgeSet \ S by ext e; induction e using Sym2.ind; simp [Φ₀, S],
        Set.ncard_sdiff hsub (Set.toFinite _), Set.ncard_pair hne_rem]
      have := Set.ncard_le_ncard hsub (Set.toFinite _); rw [Set.ncard_pair hne_rem] at this; omega
    have finish_edge : ∀ {x y : V} (hx : (Φ₀.neighborSet x).ncard ≤ 1)
        (hy : (Φ₀.neighborSet y).ncard ≤ 1) (hxy_ne : x ≠ y) (hnr : ¬ Φ₀.Reachable x y)
        (hsym : s(x, y) = s(τ.a, τ.c) ∨ s(x, y) = s(τ.b, τ.d)) (hnΦ : s(x, y) ∉ Φ.edgeSet),
        (pathCoveringNumber (τ.apply G) : ℤ) ≤ (pathCoveringNumber G : ℤ) + 1 :=
      fun {x y} hx hy hxy_ne hnr hsym hnΦ ↦ by
        let Ψ := Φ₀ ⊔ SimpleGraph.edge x y
        have hΨlin : IsLinearForest Ψ :=
          isLinearForest_sup_edge_of_deg_le_one hΦ₀_acyc hΦ₀_deg hx hy hnr
        have hΨle : Ψ ≤ τ.apply G := fun u v huv ↦ by
          rw [τ.adj_apply_of_isValid hτ]
          rcases huv with huv₀ | huvE
          · have h1 := deleteEdges_adj.mp huv₀
            exact Or.inl ⟨hΦle h1.1, fun h ↦ h1.2 (Or.inl h), fun h ↦ h1.2 (Or.inr h)⟩
          · rcases (edge_adj x y u v).mp huvE with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
            · exact Or.inr hsym
            · rw [Sym2.eq_swap]; exact Or.inr hsym
        have hΨ_edges : Ψ.edgeSet = insert s(x, y) Φ₀.edgeSet := by
          ext e; induction e using Sym2.ind with | _ u v =>
            simp only [Ψ, mem_edgeSet, sup_adj, edge_adj, Set.mem_insert_iff, Sym2.eq_iff]
            exact ⟨fun h ↦ h.elim Or.inr fun ⟨h1, _⟩ ↦ Or.inl h1, fun h ↦ h.elim (fun h1 ↦
              Or.inr ⟨h1, by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                [exact hxy_ne; exact hxy_ne.symm]⟩) Or.inl⟩
        have hΨ_card : Ψ.edgeSet.ncard = Φ₀.edgeSet.ncard + 1 := by
          rw [hΨ_edges, Set.ncard_insert_of_notMem (fun h ↦ hnΦ (deleteEdges_le _ h))
            (Set.toFinite _)]
        have hcomp_Ψ :=
          isAcyclic_ncard_edgeSet_add_componentCount ((isLinearForest_iff _).mp hΨlin).1
        have hpc_le :=
          pathCoveringNumber_le_componentCount ((isPathCover_iff _ _).mpr ⟨hΨle, hΨlin⟩)
        omega
    by_cases hnr_ac : ¬ Φ₀.Reachable τ.a τ.c
    · exact finish_edge ha1 hc1 hac hnr_ac (Or.inl rfl) fun h ↦ nac (hΦle h)
    · push Not at hnr_ac
      exact finish_edge hb1 hd1 hbd
        (fun hbd_r ↦ not_both_same_reachable_deleted hΦacyc hτΦ ⟨hnr_ac, hbd_r⟩)
        (Or.inr rfl) fun h ↦ nbd (hΦle h)
  · exact pathCoveringNumber_apply_le_add_one_of_one_mem hτ hΦle hΦlin hΦcard
      ((τ.isBetween_iff G s(τ.a, τ.b) s(τ.c, τ.d)).mpr ⟨hτ, Or.inl ⟨rfl, rfl⟩⟩) hab hcd
  · exact pathCoveringNumber_apply_le_add_one_of_one_mem hτ hΦle hΦlin hΦcard
      ((τ.isBetween_iff G s(τ.c, τ.d) s(τ.a, τ.b)).mpr ⟨hτ, Or.inr ⟨rfl, rfl⟩⟩) hcd hab
  · have hΦle' : Φ ≤ τ.apply G := fun u v huv ↦ by
      rw [τ.adj_apply_of_isValid hτ]
      exact Or.inl ⟨hΦle huv, fun h ↦ hab (h ▸ huv), fun h ↦ hcd (h ▸ huv)⟩
    have hpc_le := pathCoveringNumber_le_componentCount ((isPathCover_iff _ _).mpr ⟨hΦle', hΦlin⟩)
    omega

end PathCoveringStability

/-! ### 4. Zero-Forcing and Z-Grundy Domination Stability in Forests -/

section ZeroForcingAndZGrundy

universe u

/-- **AIM Minimum Rank Group Proposition 4.2 (first inequality)** (`\cite{work2008zero}`,
Subsection 8.5, L1558): for every finite graph `G`, $\pi(G) \le Z(G)$. -/
theorem pathCoveringNumber_le_zeroForcingNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    pathCoveringNumber G ≤ G.zeroForcingNumber := by
  classical
  obtain ⟨B, hB, hBcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  obtain ⟨L, hL, hsnd_nodup, hdisj, _, hsum⟩ :=
    G.exists_isForcingSeq_of_isZeroForcingSet hB
  have hfst_nodup : (L.map Prod.fst).Nodup := hL.isZGrundySeq_map_fst.nodup
  have hfst_inj : ∀ {i₁ i₂ : Fin L.length}, L[i₁.1].1 = L[i₂.1].1 → i₁ = i₂ := fun {i₁ i₂} h ↦ by
    have hfin : (⟨i₁.1, by simp⟩ : Fin (L.map Prod.fst).length) = ⟨i₂.1, by simp⟩ :=
      List.nodup_iff_injective_getElem.mp hfst_nodup (by simpa using h)
    exact Fin.ext (Fin.mk.inj hfin)
  have hsnd_inj : ∀ {i₁ i₂ : Fin L.length}, L[i₁.1].2 = L[i₂.1].2 → i₁ = i₂ := fun {i₁ i₂} h ↦ by
    have hfin : (⟨i₁.1, by simp⟩ : Fin (L.map Prod.snd).length) = ⟨i₂.1, by simp⟩ :=
      List.nodup_iff_injective_getElem.mp hsnd_nodup (by simpa using h)
    exact Fin.ext (Fin.mk.inj hfin)
  let E : Set (Sym2 V) := Set.range fun i : Fin L.length ↦ s(L[i.1].1, L[i.1].2)
  let Φ : SimpleGraph V := SimpleGraph.fromEdgeSet E
  have hE_adj : ∀ i : Fin L.length, G.Adj L[i.1].1 L[i.1].2 := fun i ↦ (hL i).2.2.1
  have hE_nodup : Function.Injective (fun i : Fin L.length ↦ s(L[i.1].1, L[i.1].2)) := by
    have step : ∀ {a b : Fin L.length}, a.1 < b.1 →
        s(L[a.1].1, L[a.1].2) = s(L[b.1].1, L[b.1].2) → False := fun {a b} hlt h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨hfst, _⟩ | ⟨hcross, _⟩
      · exact absurd (hfst_inj hfst) (Fin.ne_of_lt hlt)
      · exact (hL b).2.1 (hcross ▸ forcingPrefix_mono B L hlt.le (hL a).1)
    intro i j hij; by_contra hne
    exact (Fin.val_ne_of_ne hne).lt_or_gt.elim (fun h ↦ step h hij) fun h ↦ step h hij.symm
  have hΦle : Φ ≤ G := fun u v huv ↦ by
    rcases (fromEdgeSet_adj ..).mp huv with ⟨⟨i, hi⟩, _⟩
    have hadj := hE_adj i
    rcases Sym2.eq_iff.mp hi.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj; exact hadj.symm]
  have hΦ_edges : Φ.edgeSet = E := by
    ext e; induction e using Sym2.ind with | _ a b =>
      refine ⟨fun h ↦ ((fromEdgeSet_adj ..).mp h).1, fun ⟨i, hi⟩ ↦ (fromEdgeSet_adj ..).mpr
        ⟨⟨i, hi⟩, fun hab ↦ ?_⟩⟩
      have hd : s(a, b).IsDiag := Sym2.mk_isDiag_iff.mpr hab
      rw [← hi] at hd
      exact (hE_adj i).ne (Sym2.mk_isDiag_iff.mp hd)
  have hΦ_edge_card : Φ.edgeSet.ncard = L.length := by
    rw [hΦ_edges, Set.ncard_range_of_injective hE_nodup, Nat.card_fin]
  have hΦ_deg : ∀ v : V, (Φ.neighborSet v).ncard ≤ 2 := fun v ↦ by
    let s₁ : Set V := {w | ∃ i : Fin L.length, L[i.1].1 = v ∧ L[i.1].2 = w}
    let s₂ : Set V := {w | ∃ i : Fin L.length, L[i.1].2 = v ∧ L[i.1].1 = w}
    have h1 : s₁.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).mpr <| by
      rintro w₁ ⟨i₁, hi₁, rfl⟩ w₂ ⟨i₂, hi₂, rfl⟩; obtain rfl := hfst_inj (hi₁.trans hi₂.symm); rfl
    have h2 : s₂.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).mpr <| by
      rintro w₁ ⟨i₁, hi₁, rfl⟩ w₂ ⟨i₂, hi₂, rfl⟩; obtain rfl := hsnd_inj (hi₁.trans hi₂.symm); rfl
    have hsub : Φ.neighborSet v ⊆ s₁ ∪ s₂ := fun w hw ↦ by
      rcases (fromEdgeSet_adj ..).mp hw with ⟨⟨i, hi⟩, _⟩
      rcases Sym2.eq_iff.mp hi with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl ⟨i, h1', h2'⟩
      · exact Or.inr ⟨i, h2', h1'⟩
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le s₁ s₂)).trans
      (by omega)
  let rankFn : V → ℕ := fun v ↦
    if h : ∃ i : Fin L.length, L[i.1].2 = v then h.choose.1 + 1 else 0
  have hrank_snd : ∀ i : Fin L.length, rankFn L[i.1].2 = i.1 + 1 := fun i ↦ by
    simp only [rankFn]; split_ifs with h
    · exact congrArg (· + 1) (congrArg Fin.val (hsnd_inj h.choose_spec))
    · exact absurd ⟨i, rfl⟩ h
  have hrank_B : ∀ v ∈ B, rankFn v = 0 := fun v hvB ↦ by
    simp only [rankFn]; split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (List.mem_map.mpr ⟨L[i.1], List.getElem_mem i.2, hi⟩)
        (Set.disjoint_left.mp hdisj hvB)
    · rfl
  have hrank_lt : ∀ i : Fin L.length, rankFn L[i.1].1 < rankFn L[i.1].2 := fun i ↦ by
    rw [hrank_snd i]
    rcases (mem_forcingPrefix B L i.1 L[i.1].1).mp (hL i).1 with hBmem | htakemem
    · rw [hrank_B _ hBmem]; omega
    · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp htakemem
      obtain ⟨j, hj, hjeq⟩ := List.mem_take_iff_getElem.mp hp
      have hrj := hrank_snd ⟨j, lt_of_lt_of_le hj (by omega)⟩
      have hj_lt_i : j < i.1 := (lt_min_iff.mp hj).1
      dsimp only at hrj; rw [← hjeq] at hpeq; rw [hpeq] at hrj; omega
  have hadj_uniq_down : ∀ {x w₁ w₂ : V}, Φ.Adj x w₁ → Φ.Adj x w₂ →
      rankFn w₁ ≤ rankFn x → rankFn w₂ ≤ rankFn x → w₁ = w₂ := fun {x w₁ w₂} h1 h2 hr1 hr2 ↦ by
    have extract : ∀ {w : V}, Φ.Adj x w → rankFn w ≤ rankFn x →
        ∃ i : Fin L.length, L[i.1].2 = x ∧ L[i.1].1 = w := fun {w} hw hrw ↦ by
      rcases (fromEdgeSet_adj ..).mp hw with ⟨⟨i, hi⟩, _⟩
      have hlt := hrank_lt i
      rcases Sym2.eq_iff.mp hi with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exfalso; rw [h1', h2'] at hlt; omega
      · exact ⟨i, h2', h1'⟩
    obtain ⟨i₁, hi₁x, hi₁w⟩ := extract h1 hr1
    obtain ⟨i₂, hi₂x, hi₂w⟩ := extract h2 hr2
    obtain rfl := hsnd_inj (hi₁x.trans hi₂x.symm); exact hi₁w.symm.trans hi₂w
  have hΦ_acyc : Φ.IsAcyclic := fun u c hc ↦ by
    let S_supp := c.support.toFinset
    obtain ⟨v, hvS, hvmax⟩ :=
      Finset.exists_max_image S_supp rankFn ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    have hv_supp : v ∈ c.support := List.mem_toFinset.mp hvS
    let c' := c.rotate v hv_supp
    have hc' : c'.IsCycle := hc.rotate hv_supp
    exact hc'.snd_ne_penultimate (hadj_uniq_down (c'.adj_snd hc'.not_nil)
      (c'.adj_penultimate hc'.not_nil).symm
      (hvmax _ (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c v hv_supp).mp
        (c'.getVert_mem_support 1))))
      (hvmax _ (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c v hv_supp).mp
        (c'.getVert_mem_support (c'.length - 1))))))
  have hcomp := isAcyclic_ncard_edgeSet_add_componentCount hΦ_acyc
  have hpc_le := pathCoveringNumber_le_componentCount
    ((isPathCover_iff _ _).mpr ⟨hΦle, (isLinearForest_iff _).mpr ⟨hΦ_acyc, hΦ_deg⟩⟩)
  omega

private lemma hamiltonian_path_of_isTree_deg_le_two {U : Type*} [Fintype U]
    {P : SimpleGraph U} [DecidableRel P.Adj] (hP : P.IsTree) (hdeg : ∀ x : U, P.degree x ≤ 2) :
    ∃ (m : ℕ) (_hm : 1 ≤ m) (v : Fin m → U), Function.Bijective v ∧
      ∀ i j : Fin m, P.Adj (v i) (v j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  classical
  have : Nonempty U := hP.connected.nonempty
  obtain ⟨s₀, s₁, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length P
  have hwalk_cross : ∀ {x y : U} (q : P.Walk x y), x ∉ p.support → y ∈ p.support →
      ∃ w' w : U, w' ∉ p.support ∧ w ∈ p.support ∧ P.Adj w' w := fun {x y} q ↦ by
    induction q with
    | nil => exact fun hx hy ↦ absurd hy hx
    | @cons a b _ hab _ ih =>
      exact fun ha hy ↦ if hb : b ∈ p.support then ⟨a, b, ha, hb, hab⟩ else ih hb hy
  have hall_mem : ∀ z : U, z ∈ p.support := fun z ↦ by
    by_contra hz
    obtain ⟨q, _⟩ := hP.connected.exists_isPath z s₀
    obtain ⟨w', w, hw'not, hw_mem, hadj⟩ := hwalk_cross q hz p.start_mem_support
    obtain ⟨k, hkw, hklen⟩ := Walk.mem_support_iff_exists_getVert.mp hw_mem
    by_cases hk0 : k = 0
    · have hws₀ : w = s₀ := by rw [← hkw, hk0, Walk.getVert_zero]
      subst hws₀
      have hlen := hmax w' s₁ (Walk.cons hadj p) (Walk.cons_isPath_iff hadj p |>.mpr ⟨hp, hw'not⟩)
      simp at hlen
    by_cases hkl : k = p.length
    · have hws₁ : w = s₁ := by rw [← hkw, hkl, Walk.getVert_length]
      subst hws₁
      have hlen := hmax s₀ w' (p.concat hadj.symm) (hp.concat hw'not hadj.symm)
      simp at hlen
    have hadj_prev : P.Adj w (p.getVert (k - 1)) := by
      rw [← hkw]; have h := p.adj_getVert_succ (i := k - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h; exact h.symm
    have hadj_next : P.Adj w (p.getVert (k + 1)) := by
      rw [← hkw]; exact p.adj_getVert_succ (by omega)
    have hne1 : p.getVert (k - 1) ≠ p.getVert (k + 1) := fun heq ↦ by
      have := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) heq
      omega
    have hne2 : p.getVert (k - 1) ≠ w' := fun heq ↦ hw'not (heq ▸ p.getVert_mem_support (k - 1))
    have hne3 : p.getVert (k + 1) ≠ w' := fun heq ↦ hw'not (heq ▸ p.getVert_mem_support (k + 1))
    let T3 : Finset U := {p.getVert (k - 1), p.getVert (k + 1), w'}
    have hT3_sub : T3 ⊆ P.neighborFinset w := fun u hu ↦ by
      rw [P.mem_neighborFinset]; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> [exact hadj_prev; exact hadj_next; exact hadj.symm]
    have hT3_card : T3.card = 3 := by
      dsimp only [T3]
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
        Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
    have hle := P.card_neighborFinset_eq_degree w ▸ Finset.card_le_card hT3_sub
    have := hdeg w; omega
  refine ⟨p.length + 1, by omega, fun i ↦ p.getVert i.1, ?_, fun i j ↦ ?_⟩
  · refine ⟨fun i j hij ↦ Fin.ext (hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) hij),
      fun z ↦ ?_⟩
    obtain ⟨k, hkz, hklen⟩ := Walk.mem_support_iff_exists_getVert.mp (hall_mem z)
    exact ⟨⟨k, by omega⟩, hkz⟩
  · constructor
    · intro hadj
      have hne : i ≠ j := fun h ↦ P.ne_of_adj hadj (congrArg (fun k : Fin _ ↦ p.getVert k.1) h)
      have step : ∀ {a b : Fin (p.length + 1)}, a.1 < b.1 →
          P.Adj (p.getVert a.1) (p.getVert b.1) → a.1 + 1 = b.1 := fun {a b} hab h_adj ↦ by
        by_contra hnot
        have hmid_nbhd : ∀ {k : ℕ}, 0 < k → k < p.length →
            P.neighborFinset (p.getVert k) = {p.getVert (k - 1), p.getVert (k + 1)} :=
          fun {k} hk0 hkl ↦ by
            have ha1 : P.Adj (p.getVert k) (p.getVert (k - 1)) := by
              have h := p.adj_getVert_succ (i := k - 1) (by omega)
              rw [Nat.sub_add_cancel hk0] at h; exact h.symm
            have ha2 : P.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hkl
            have hne_pn : p.getVert (k - 1) ≠ p.getVert (k + 1) := fun heq ↦ by
              have := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
                (by simp only [Set.mem_ofPred_eq]; omega) heq
              omega
            have hsub : ({p.getVert (k - 1), p.getVert (k + 1)} : Finset U) ⊆
                P.neighborFinset (p.getVert k) := fun z hz ↦ by
              rw [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [P.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
            have hcard2 := Finset.card_pair hne_pn
            have hle2 := P.card_neighborFinset_eq_degree (p.getVert k) ▸ hdeg (p.getVert k)
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have check_mid : ∀ {k u' : ℕ}, 0 < k → k < p.length → u' ≤ p.length →
            P.Adj (p.getVert k) (p.getVert u') → u' = k - 1 ∨ u' = k + 1 :=
          fun {k u'} hk0 hkl hu hadj_ku ↦ by
            have hmem := (P.mem_neighborFinset (p.getVert k) (p.getVert u')).mpr hadj_ku
            rw [hmid_nbhd hk0 hkl, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact Or.inl (hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
                (by simp only [Set.mem_ofPred_eq]; omega) h)
            · exact Or.inr (hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
                (by simp only [Set.mem_ofPred_eq]; omega) h)
        by_cases hb : b.1 < p.length
        · have := check_mid (by omega) hb (by omega) h_adj.symm; omega
        · by_cases ha0 : 0 < a.1
          · have := check_mid ha0 (by omega) (by omega) h_adj; omega
          · have hadj_ends : P.Adj s₀ s₁ := by
              have ha0' : a.1 = 0 := by omega
              have hb_eq : b.1 = p.length := by omega
              simpa [ha0', hb_eq, Walk.getVert_zero, Walk.getVert_length] using h_adj
            have heq :=
              hP.isAcyclic.subsingleton_path s₀ s₁ |>.elim ⟨p, hp⟩ (Path.singleton hadj_ends)
            have hlen : p.length = 1 := congrArg (fun x : P.Path s₀ s₁ ↦ x.1.length) heq
            omega
      exact (Fin.val_ne_of_ne hne).lt_or_gt.elim (fun h ↦ Or.inl (step h hadj))
        fun h ↦ Or.inr (step h hadj.symm)
    · rintro (h | h)
      · dsimp only; rw [← h]; exact p.adj_getVert_succ (by omega)
      · dsimp only; rw [← h]; exact (p.adj_getVert_succ (by omega)).symm

private def componentQuotient {V : Type*} (F Φ : SimpleGraph V) :
    SimpleGraph Φ.ConnectedComponent where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ∃ x ∈ C₁.supp, ∃ y ∈ C₂.supp, F.Adj x y
  symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, hxy⟩ ↦ ⟨hne.symm, y, hy, x, hx, hxy.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma quotient_graph_structure {V : Type*} [Finite V] {F Φ : SimpleGraph V}
    (hF : F.IsAcyclic) (hΦle : Φ ≤ F) (hΦacyc : Φ.IsAcyclic) :
    (componentQuotient F Φ).IsAcyclic ∧
      (∀ C : Φ.ConnectedComponent, ∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y → Φ.Adj x y) ∧
      (∀ C₁ C₂ : Φ.ConnectedComponent, C₁ ≠ C₂ →
        ∀ x₁ ∈ C₁.supp, ∀ y₁ ∈ C₂.supp, F.Adj x₁ y₁ →
        ∀ x₂ ∈ C₁.supp, ∀ y₂ ∈ C₂.supp, F.Adj x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Q := componentQuotient F Φ
  have : Fintype Φ.ConnectedComponent := Fintype.ofFinite Φ.ConnectedComponent
  have hcomp_iff : ∀ u v : V, F.Reachable u v ↔
      Q.Reachable (Φ.connectedComponentMk u) (Φ.connectedComponentMk v) := fun u v ↦ by
    constructor
    · rintro ⟨w⟩; induction w with
      | nil => exact .rfl
      | @cons a b _ hab _ ih =>
        by_cases heq : Φ.connectedComponentMk a = Φ.connectedComponentMk b
        · rwa [heq]
        · exact (SimpleGraph.Adj.reachable (G := Q)
            ⟨heq, a, ConnectedComponent.connectedComponentMk_mem, b,
              ConnectedComponent.connectedComponentMk_mem, hab⟩).trans ih
    · rintro ⟨w⟩
      suffices ∀ {C₁ C₂ : Φ.ConnectedComponent}, Q.Walk C₁ C₂ →
          ∀ x ∈ C₁.supp, ∀ y ∈ C₂.supp, F.Reachable x y from
        this w u ConnectedComponent.connectedComponentMk_mem v
          ConnectedComponent.connectedComponentMk_mem
      intro C₁ C₂ q; induction q with
      | nil => exact fun x hx y hy ↦ (ConnectedComponent.reachable_of_mem_supp _ hx hy).mono hΦle
      | @cons C₁ C₂ C₃ h12 _ ih =>
        intro x hx y hy; rcases h12 with ⟨_, a, ha, b, hb, hab⟩
        exact ((ConnectedComponent.reachable_of_mem_supp C₁ hx ha).mono hΦle).trans
          (hab.reachable.trans (ih b hb y hy))
  let qEquiv : Q.ConnectedComponent ≃ F.ConnectedComponent :=
    { toFun := fun c ↦ Quot.liftOn c (fun C ↦ F.connectedComponentMk C.nonempty_supp.some)
        fun C₁ C₂ h ↦ ConnectedComponent.sound ((hcomp_iff _ _).mpr <| by
          rwa [(ConnectedComponent.mem_supp_iff C₁ _).mp C₁.nonempty_supp.some_mem,
            (ConnectedComponent.mem_supp_iff C₂ _).mp C₂.nonempty_supp.some_mem])
      invFun := fun c ↦ Quot.liftOn c (fun v ↦ Q.connectedComponentMk (Φ.connectedComponentMk v))
        fun u v h ↦ ConnectedComponent.sound ((hcomp_iff u v).mp h)
      left_inv := fun c ↦ c.ind fun C ↦ ConnectedComponent.sound <| by
        rw [(ConnectedComponent.mem_supp_iff C _).mp C.nonempty_supp.some_mem]
      right_inv := fun c ↦ c.ind fun v ↦ ConnectedComponent.sound <|
        (ConnectedComponent.reachable_of_mem_supp _
          (Φ.connectedComponentMk v).nonempty_supp.some_mem
          ConnectedComponent.connectedComponentMk_mem).mono hΦle }
  have hQ_comp : Nat.card Q.ConnectedComponent = Nat.card F.ConnectedComponent :=
    Nat.card_congr qEquiv
  have hQ_ex : ∀ e : Q.edgeSet, ∃ d : Sym2 V,
      d ∈ F.edgeSet \ Φ.edgeSet ∧ Sym2.map Φ.connectedComponentMk d = e.1 := fun e ↦ by
    obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with | _ C₁ C₂ =>
      rcases (mem_edgeSet ..).mp he with ⟨hne, x, hx, y, hy, hxy⟩
      have hnΦ : ¬ Φ.Adj x y := fun h ↦
        hne (ConnectedComponent.eq_of_common_vertex hx (C₂.mem_supp_of_adj_mem_supp hy h.symm))
      refine ⟨s(x, y), ⟨hxy, hnΦ⟩, ?_⟩
      simp [(ConnectedComponent.mem_supp_iff C₁ _).mp hx,
        (ConnectedComponent.mem_supp_iff C₂ _).mp hy]
  let ι : Q.edgeSet → ↑(F.edgeSet \ Φ.edgeSet) :=
    fun e ↦ ⟨(hQ_ex e).choose, (hQ_ex e).choose_spec.1⟩
  have hι_proj : ∀ e : Q.edgeSet,
      Sym2.map Φ.connectedComponentMk (ι e).1 = e.1 := fun e ↦ (hQ_ex e).choose_spec.2
  have hι_inj : Function.Injective ι := fun e₁ e₂ heq ↦ Subtype.ext <| by
    have h := congrArg (Sym2.map Φ.connectedComponentMk) (congrArg Subtype.val heq)
    rwa [hι_proj e₁, hι_proj e₂] at h
  have hQ_edge_le : Q.edgeSet.ncard ≤ (F.edgeSet \ Φ.edgeSet).ncard := by
    rw [← Nat.card_coe_set_eq Q.edgeSet, ← Nat.card_coe_set_eq (F.edgeSet \ Φ.edgeSet)]
    exact Nat.card_le_card_of_injective ι hι_inj
  have hdiff_eq : (F.edgeSet \ Φ.edgeSet).ncard + Φ.edgeSet.ncard = F.edgeSet.ncard := by
    have hsub : Φ.edgeSet ⊆ F.edgeSet := edgeSet_mono hΦle
    rw [Set.ncard_sdiff hsub (Set.toFinite _)]
    have := Set.ncard_le_ncard hsub (Set.toFinite _); omega
  have hF_eq := hF.ncard_edgeSet_add_card_connectedComponent
  have hΦ_eq := hΦacyc.ncard_edgeSet_add_card_connectedComponent
  have hQ_lb := Q.card_verts_le_card_edgeFinset_add_card_connectedComponent
  rw [← Set.ncard_coe_finset, coe_edgeFinset, ← Nat.card_eq_fintype_card] at hQ_lb
  have hQ_cyc0 : Q.cyclomaticNumber = 0 := by
    rw [Q.cyclomaticNumber_def, ← Set.ncard_coe_finset, coe_edgeFinset]
    have := Nat.card_eq_fintype_card (α := Φ.ConnectedComponent); omega
  have hQ_acyc : Q.IsAcyclic := Q.cyclomaticNumber_eq_zero_iff_isAcyclic.mp hQ_cyc0
  have hι_bij : Function.Bijective ι := (Fintype.bijective_iff_injective_and_card ι).mpr
    ⟨hι_inj, by simp only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega⟩
  refine ⟨hQ_acyc, fun C x hx y hy hxy ↦ ?_,
      fun C₁ C₂ hCne x₁ hx₁ y₁ hy₁ h1 x₂ hx₂ y₂ hy₂ h2 ↦ ?_⟩
  · by_contra hnΦ
    obtain ⟨eQ, heQ⟩ := hι_bij.2 ⟨s(x, y), hxy, hnΦ⟩
    have hp := hι_proj eQ
    rw [congrArg Subtype.val heQ] at hp
    change Sym2.map Φ.connectedComponentMk s(x, y) = eQ.1 at hp
    simp only [Sym2.map_mk, (ConnectedComponent.mem_supp_iff C x).mp hx,
      (ConnectedComponent.mem_supp_iff C y).mp hy] at hp
    exact Q.ne_of_adj (hp ▸ eQ.2) rfl
  · have edge_preimage : ∀ {x y : V}, x ∈ C₁.supp → y ∈ C₂.supp → F.Adj x y →
        ∃ e : Q.edgeSet, e.1 = s(C₁, C₂) ∧ (ι e).1 = s(x, y) := fun {x y} hx hy hxy ↦ by
      have hnΦ : ¬ Φ.Adj x y := fun h ↦
        hCne (ConnectedComponent.eq_of_common_vertex hx (C₂.mem_supp_of_adj_mem_supp hy h.symm))
      obtain ⟨e, he⟩ := hι_bij.2 ⟨s(x, y), hxy, hnΦ⟩
      have hp := hι_proj e; rw [congrArg Subtype.val he] at hp
      refine ⟨e, ?_, congrArg Subtype.val he⟩
      simp [← hp, (ConnectedComponent.mem_supp_iff C₁ _).mp hx,
        (ConnectedComponent.mem_supp_iff C₂ _).mp hy]
    obtain ⟨e₁, he₁_eq, hval₁⟩ := edge_preimage hx₁ hy₁ h1
    obtain ⟨e₂, he₂_eq, hval₂⟩ := edge_preimage hx₂ hy₂ h2
    have hpair : s(x₁, y₁) = s(x₂, y₂) := hval₁.symm.trans
      ((congrArg (fun e ↦ (ι e).1) (Subtype.ext (he₁_eq.trans he₂_eq.symm))).trans hval₂)
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd (ConnectedComponent.eq_of_common_vertex hx₁ hy₂) hCne

private lemma exists_deg_le_one_of_isAcyclic {U : Type*} [Fintype U] [Nonempty U]
    (Q : SimpleGraph U) [DecidableRel Q.Adj] (hQ : Q.IsAcyclic) : ∃ c : U, Q.degree c ≤ 1 := by
  classical
  obtain ⟨c₀⟩ := ‹Nonempty U›
  let K := Q.connectedComponentMk c₀
  by_cases hsub : Subsingleton K
  · refine ⟨c₀, ?_⟩
    have h0 : Q.degree c₀ = 0 := by
      rw [← Q.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw; have hcw := (Q.mem_neighborFinset _ _).mp hw
      exact hcw.ne (congrArg Subtype.val (hsub.elim
        ⟨c₀, ConnectedComponent.connectedComponentMk_mem⟩
        ⟨w, K.mem_supp_of_adj_mem_supp ConnectedComponent.connectedComponentMk_mem hcw⟩))
    omega
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨cK, hcK⟩ := (hQ.isTree_connectedComponent K).exists_vert_degree_one_of_nontrivial
    refine ⟨cK.1, ?_⟩
    have hdeg_eq : Q.degree cK.1 = K.toSimpleGraph.degree cK := by
      rw [← Q.card_neighborFinset_eq_degree, ← K.toSimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_bij
        (fun w hw ↦ ⟨w, K.mem_supp_of_adj_mem_supp cK.2 ((Q.mem_neighborFinset cK.1 w).mp hw)⟩)
        (fun w hw ↦ (K.toSimpleGraph.mem_neighborFinset _ _).mpr
          ((K.toSimpleGraph_adj cK.2 _).mpr ((Q.mem_neighborFinset _ _).mp hw)))
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun w hw ↦
          ⟨w.1, (Q.mem_neighborFinset _ _).mpr ((K.toSimpleGraph_adj cK.2 w.2).mp
            ((K.toSimpleGraph.mem_neighborFinset _ _).mp hw)), Subtype.ext rfl⟩
    omega

/-- **AIM Minimum Rank Group Proposition 4.2 (forest equality)** (`\cite{work2008zero}`,
Subsection 8.5, L1558): for every finite forest `F`, $\pi(F) = Z(F)$. -/
theorem pathCoveringNumber_eq_zeroForcingNumber_of_isAcyclic {V : Type u} [Finite V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) :
    pathCoveringNumber F = F.zeroForcingNumber := by
  refine le_antisymm (pathCoveringNumber_le_zeroForcingNumber F) ?_
  suffices ∀ (n : ℕ) {W : Type u} [Finite W] {G Φ : SimpleGraph W},
      Nat.card W = n → G.IsAcyclic → IsPathCover G Φ → G.zeroForcingNumber ≤ componentCount Φ by
    obtain ⟨Φ, hΦ, hΦcard⟩ := exists_isPathCover_componentCount_eq F
    exact hΦcard ▸ this (Nat.card V) rfl hF hΦ
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro W _ G Φ hcard hnG hΦ; classical
  by_cases hemp : IsEmpty W
  · rw [G.zeroForcingNumber_eq_zero_iff.mpr hemp]; exact Nat.zero_le _
  rw [not_isEmpty_iff] at hemp
  have : Nonempty W := hemp; obtain ⟨w₀⟩ := hemp
  have : Fintype W := Fintype.ofFinite W
  rcases (isPathCover_iff G Φ).mp hΦ with ⟨hΦle, hΦlin⟩
  rcases (isLinearForest_iff Φ).mp hΦlin with ⟨hΦacyc, hΦdeg⟩
  obtain ⟨hQ_acyc, hQ_int, hQ_uniq⟩ := quotient_graph_structure hnG hΦle hΦacyc
  let Q := componentQuotient G Φ
  have : Nonempty Φ.ConnectedComponent := ⟨Φ.connectedComponentMk w₀⟩
  have : Fintype Φ.ConnectedComponent := Fintype.ofFinite Φ.ConnectedComponent
  obtain ⟨Cstar, hCstar_deg⟩ := exists_deg_le_one_of_isAcyclic Q hQ_acyc
  have hbridge_bound : ∃ x₀ ∈ Cstar.supp, ∀ x ∈ Cstar.supp, ∀ y ∉ Cstar.supp,
      G.Adj x y → x = x₀ := by
    by_cases h0 : Q.degree Cstar = 0
    · obtain ⟨x₀, hx₀⟩ := Cstar.nonempty_supp
      refine ⟨x₀, hx₀, fun x hx y hy hxy ↦ False.elim ?_⟩
      have hQadj : Q.Adj Cstar (Φ.connectedComponentMk y) :=
        ⟨fun h ↦ hy (h ▸ ConnectedComponent.connectedComponentMk_mem),
          x, hx, y, ConnectedComponent.connectedComponentMk_mem, hxy⟩
      have hpos := Q.card_neighborFinset_eq_degree Cstar ▸ Finset.card_pos.mpr
        ⟨Φ.connectedComponentMk y, (Q.mem_neighborFinset Cstar _).mpr hQadj⟩
      omega
    · obtain ⟨C', hQC', huniqC⟩ :=
        Q.degree_eq_one_iff_existsUnique_adj.mp (by omega : Q.degree Cstar = 1)
      rcases hQC' with ⟨hneC, x₀, hx₀, y₀, hy₀, hxy₀⟩
      refine ⟨x₀, hx₀, fun x hx y hy hxy ↦ ?_⟩
      let Cy := Φ.connectedComponentMk y
      have hQadj : Q.Adj Cstar Cy :=
        ⟨fun h ↦ hy (h ▸ ConnectedComponent.connectedComponentMk_mem),
          x, hx, y, ConnectedComponent.connectedComponentMk_mem, hxy⟩
      have hyC' : y ∈ C'.supp := huniqC Cy hQadj ▸ ConnectedComponent.connectedComponentMk_mem
      exact (hQ_uniq Cstar C' hneC x hx y hyC' hxy x₀ hx₀ y₀ hy₀ hxy₀).1
  obtain ⟨x₀, hx₀, hx₀_uniq⟩ := hbridge_bound
  let Pstar := Cstar.toSimpleGraph
  have hPstar_deg : ∀ z : Cstar, Pstar.degree z ≤ 2 := fun z ↦ by
    rw [← Pstar.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    have hsub : Subtype.val '' (Pstar.neighborSet z) ⊆ Φ.neighborSet z.1 :=
      fun w ⟨u, hu, huw⟩ ↦ huw ▸ (Cstar.toSimpleGraph_adj z.2 u.2).mp hu
    exact ((Set.ncard_image_of_injective _ Subtype.val_injective).symm ▸
      Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hΦdeg z.1)
  obtain ⟨m, hm, v, hv_bij, hv_adj⟩ :=
    hamiltonian_path_of_isTree_deg_le_two (hΦacyc.isTree_connectedComponent Cstar) hPstar_deg
  obtain ⟨r, hr_eq⟩ := hv_bij.2 ⟨x₀, hx₀⟩
  let S' : Set W := (Cstar.supp)ᶜ; let G' := G.induce S'; let Φ' := Φ.induce S'
  have hS'_lt : Nat.card S' < n := by
    have hsplit := Nat.card_congr (Equiv.Set.sumCompl Cstar.supp)
    have hpos : 0 < Fintype.card Cstar.supp := Fintype.card_pos_iff.mpr ⟨⟨x₀, hx₀⟩⟩
    rw [Nat.card_sum] at hsplit; rw [← Nat.card_eq_fintype_card] at hpos
    dsimp only [S']; omega
  have hΦ'_pc : IsPathCover G' Φ' := by
    rw [isPathCover_iff, isLinearForest_iff]
    refine ⟨fun _ _ h ↦ hΦle h, hΦacyc.induce S', fun z ↦ ?_⟩
    have hsub : Subtype.val '' (Φ'.neighborSet z) ⊆ Φ.neighborSet z.1 :=
      fun _ ⟨_, hu, huw⟩ ↦ huw ▸ hu
    exact ((Set.ncard_image_of_injective _ Subtype.val_injective).symm ▸
      Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hΦdeg z.1)
  have hih_step := ih (Nat.card S') hS'_lt rfl (hnG.induce S') hΦ'_pc
  have hcomp_eq : componentCount Φ' + 1 = componentCount Φ := by
    have hreach_S' : ∀ x y : S', Φ'.Reachable x y ↔ Φ.Reachable x.1 y.1 := fun x y ↦ by
      refine ⟨fun ⟨q⟩ ↦ ⟨q.map ⟨Subtype.val, fun h ↦ h⟩⟩, fun ⟨q⟩ ↦ ?_⟩
      have hsupp : ∀ z ∈ q.support, z ∈ S' := fun z hz hzC ↦ x.2 <|
        (ConnectedComponent.mem_supp_iff Cstar x.1).mpr
          ((ConnectedComponent.sound (q.takeUntil z hz).reachable).trans
            ((ConnectedComponent.mem_supp_iff Cstar z).mp hzC))
      exact ⟨(q.induce S' hsupp).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
    let compEquiv : Φ'.ConnectedComponent ⊕ Unit ≃ Φ.ConnectedComponent :=
      { toFun := fun s ↦ match s with
          | Sum.inl c => Quot.liftOn c (fun x ↦ Φ.connectedComponentMk x.1)
            fun x y h ↦ ConnectedComponent.sound ((hreach_S' x y).mp h)
          | Sum.inr () => Cstar
        invFun := fun C ↦ if hC : C = Cstar then Sum.inr ()
          else Sum.inl (Φ'.connectedComponentMk ⟨C.nonempty_supp.some, fun hs ↦
            hC (ConnectedComponent.eq_of_common_vertex C.nonempty_supp.some_mem hs)⟩)
        left_inv := fun s ↦ by
          rcases s with c | ⟨⟩
          · obtain ⟨x, rfl⟩ := c.exists_rep
            have hne : Φ.connectedComponentMk x.1 ≠ Cstar :=
              fun h ↦ x.2 ((ConnectedComponent.mem_supp_iff Cstar x.1).mpr h)
            simp only [hne, ↓reduceDIte]; congr 1; apply ConnectedComponent.sound; rw [hreach_S']
            exact ConnectedComponent.reachable_of_mem_supp _
              ((Φ.connectedComponentMk x.1).nonempty_supp.some_mem)
              ConnectedComponent.connectedComponentMk_mem
          · simp
        right_inv := fun C ↦ by
          by_cases hC : C = Cstar
          · simp [hC]
          · simp only [hC, ↓reduceDIte]
            exact (ConnectedComponent.mem_supp_iff C _).mp C.nonempty_supp.some_mem }
    rw [componentCount_def, componentCount_def, ← Nat.card_congr compEquiv, Nat.card_sum,
      Nat.card_unique (α := Unit)]
  obtain ⟨B', hB', hB'card⟩ := G'.exists_isZeroForcingSet_ncard_eq
  let B : Set W := insert (v ⟨0, hm⟩).1 (Subtype.val '' B')
  have hB_le : B.ncard ≤ componentCount Φ := by
    have h1 := Set.ncard_insert_le (v ⟨0, hm⟩).1 (Subtype.val '' B')
    rw [Set.ncard_image_of_injective B' Subtype.val_injective, hB'card] at h1
    dsimp only [G'] at h1; dsimp only [B]; omega
  refine (G.zeroForcingNumber_le_of_isZeroForcingSet ?_).trans hB_le
  let K : Set W := G.zeroForcingClosure B
  have hK_step : G.zeroForcingStep K = K := G.zeroForcingStep_zeroForcingClosure B
  have hBK : B ⊆ K := G.subset_zeroForcingClosure B
  let vW : ℕ → W := fun k ↦ if hk : k < m then (v ⟨k, hk⟩).1 else (v ⟨0, hm⟩).1
  have hvW_mem : ∀ {k : ℕ} (hk : k < m), vW k ∈ Cstar.supp := fun hk ↦ by simp [vW, hk]
  have hvW_inj : ∀ {j k : ℕ}, j < m → k < m → vW j = vW k → j = k := fun hj hk heq ↦ by
    simp only [vW, hj, hk, ↓reduceDIte] at heq
    exact congrArg Fin.val (hv_bij.1 (Subtype.ext heq))
  have hvW_adj : ∀ {j k : ℕ} (hj : j < m) (hk : k < m),
      G.Adj (vW j) (vW k) ↔ j + 1 = k ∨ k + 1 = j := fun {j k} hj hk ↦ by
    simp only [vW, hj, hk, ↓reduceDIte]
    refine ⟨fun hadj ↦ (hv_adj ⟨j, hj⟩ ⟨k, hk⟩).mp ((Cstar.toSimpleGraph_adj (v ⟨j, hj⟩).2
        (v ⟨k, hk⟩).2).mpr (hQ_int Cstar _ (v ⟨j, hj⟩).2 _ (v ⟨k, hk⟩).2 hadj)),
      fun hnext ↦ hΦle ((Cstar.toSimpleGraph_adj (v ⟨j, hj⟩).2 (v ⟨k, hk⟩).2).mp
        ((hv_adj ⟨j, hj⟩ ⟨k, hk⟩).mpr hnext))⟩
  have hforce_next : ∀ {j : ℕ} (hj : j + 1 < m), vW j ∈ K →
      (∀ k : ℕ, k < j → vW k ∈ K) → (∀ w ∉ Cstar.supp, G.Adj (vW j) w → w ∈ K) →
      vW (j + 1) ∈ K := fun {j} hj hjK hprev hout ↦ by
    by_cases hmem : vW (j + 1) ∈ K
    · exact hmem
    · rw [← hK_step, mem_zeroForcingStep]
      refine Or.inr ⟨vW j, hjK, hmem, (hvW_adj (by omega) hj).mpr (Or.inl rfl),
        fun w hadj hwK ↦ ?_⟩
      have hwC : w ∈ Cstar.supp := by by_contra hwS'; exact hwK (hout w hwS' hadj)
      obtain ⟨k, hk_eq⟩ := hv_bij.2 ⟨w, hwC⟩
      have hwk : w = vW k.1 := by simpa [vW, k.2] using congrArg Subtype.val hk_eq.symm
      rcases (hvW_adj (by omega) k.2).mp (hwk ▸ hadj) with hk | hk
      · simp [hwk, hk]
      · exact absurd (hwk ▸ hprev k.1 (by omega)) hwK
  have hK_le_r : ∀ j ≤ r.1, vW j ∈ K := by
    intro j; induction j using Nat.strong_induction_on with | _ j ih =>
    intro hjr
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hBK (Or.inl (by simp [vW]))
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
      refine hforce_next (by omega) (ih j' (by omega) (by omega))
        (fun k hk ↦ ih k (by omega) (by omega)) fun w hwS' hadj ↦ ?_
      have hvi : j' = r.1 := hvW_inj (by omega) r.2
        (by simpa [vW, r.2, hr_eq] using hx₀_uniq _ (hvW_mem (by omega)) w hwS' hadj)
      omega
  have hx₀K : x₀ ∈ K := by have := hK_le_r r.1 le_rfl; simpa [vW, r.2, hr_eq] using this
  have hK_S'_iter : ∀ (t : ℕ) (w : S'), w ∈ (G'.zeroForcingStep)^[t] B' → w.1 ∈ K := by
    intro t; induction t with
    | zero => exact fun w hw ↦ hBK (Or.inr ⟨w, hw, rfl⟩)
    | succ t ih =>
      intro w hw; rw [Function.iterate_succ_apply', G'.mem_zeroForcingStep] at hw
      rcases hw with hw_prev | ⟨u, hzf⟩
      · exact ih w hw_prev
      · by_cases hmem : w.1 ∈ K
        · exact hmem
        · rw [G'.zeroForces_iff] at hzf; rw [← hK_step, mem_zeroForcingStep]
          refine Or.inr ⟨u.1, ih u hzf.1, hmem, hzf.2.2.1, fun z hadj hzK ↦ ?_⟩
          by_cases hzC : z ∈ Cstar.supp
          · exact absurd (hx₀_uniq z hzC u.1 u.2 hadj.symm ▸ hx₀K) hzK
          · exact congrArg Subtype.val
              (hzf.2.2.2 ⟨z, hzC⟩ hadj fun hmem' ↦ hzK (ih ⟨z, hzC⟩ hmem'))
  have hK_S' : ∀ w : S', w.1 ∈ K := fun w ↦ by
    obtain ⟨t, ht⟩ := (G'.mem_zeroForcingClosure B' w).mp
      (((isZeroForcingSet_iff G' B').mp hB').symm ▸ Set.mem_univ w)
    exact hK_S'_iter t w ht
  have hK_all : ∀ j < m, vW j ∈ K := by
    intro j; induction j using Nat.strong_induction_on with | _ j ih =>
    intro hjm
    by_cases hjr : j ≤ r.1
    · exact hK_le_r j hjr
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
      exact hforce_next hjm (ih j' (by omega) (by omega))
        (fun k hk ↦ ih k (by omega) (by omega)) fun w hwS' _ ↦ hK_S' ⟨w, hwS'⟩
  rw [isZeroForcingSet_iff]; ext w; simp only [Set.mem_univ, iff_true]
  by_cases hwC : w ∈ Cstar.supp
  · obtain ⟨k, hk_eq⟩ := hv_bij.2 ⟨w, hwC⟩
    have hwk : vW k.1 = w := by simpa [vW, k.2] using congrArg Subtype.val hk_eq
    exact hwk ▸ hK_all k.1 k.2
  · exact hK_S' ⟨w, hwC⟩

/-- **Corollary `\label{zero_forc_stable}`** (Subsection 8.5, L1560–1567): the zero-forcing
number $Z(G)$ is 2-switch-stable on the forest realization subgraph $\mathcal{F}(d)$. -/
theorem zero_forc_stable {V : Type*} [Finite V] (d : V → ℕ) :
    IsStableIn d {G : DegreeRealization d | G.1.IsAcyclic}
      (fun G : SimpleGraph V ↦ (G.zeroForcingNumber : ℤ)) := by
  rw [isStableIn_iff]
  intro G hG τ hτ hG'
  have hpc := (isStable_iff_forall_twoSwitch _).mp Teo_Stability_PathCovering G.1 τ hτ
  rw [← pathCoveringNumber_eq_zeroForcingNumber_of_isAcyclic hG,
    ← pathCoveringNumber_eq_zeroForcingNumber_of_isAcyclic hG']
  exact hpc

/-- **Theorem `\label{zgrundydom_teo_citado}`** (`\cite{bresar2017grundy}`, Theorem 2.2;
Subsection 8.5, L1575–1581): $\gamma_{\mathrm{gr}}^Z(G) + Z(G) = |V(G)|$ for every finite graph
`G`. -/
theorem zgrundydom_teo_citado {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.zGrundyDominationNumber + G.zeroForcingNumber = Fintype.card V :=
  G.zGrundyDominationNumber_add_zeroForcingNumber_eq_card

/-- **Corollary `\label{zgrundy_stable}`** (Subsection 8.5, L1583–1590): the Z-Grundy domination
number $\gamma_{\mathrm{gr}}^Z(G)$ is 2-switch-stable on $\mathcal{F}(d)$. -/
theorem zgrundy_stable {V : Type*} [Finite V] (d : V → ℕ) :
    IsStableIn d {G : DegreeRealization d | G.1.IsAcyclic}
      (fun G : SimpleGraph V ↦ (G.zGrundyDominationNumber : ℤ)) := by
  have : Fintype V := Fintype.ofFinite V
  rw [isStableIn_iff]
  intro G hG τ hτ hG'
  have hz := (isStableIn_iff d {G : DegreeRealization d | G.1.IsAcyclic} _).mp
    (zero_forc_stable d) hG hτ hG'
  have h1 := zgrundydom_teo_citado G.1
  have h2 := zgrundydom_teo_citado (τ.apply G.1)
  rw [abs_le] at hz ⊢
  omega

/-- **Theorem (Subsection 8.5, L1592–1598)**: the path-covering number $\pi$ has the interval
property on every connected induced subgraph of $\mathcal{G}(d)$. -/
theorem pathCovering_hasIntervalProperty {V : Type*} [Finite V] (d : V → ℕ) :
    HasIntervalProperty d (fun G : SimpleGraph V ↦ (pathCoveringNumber G : ℤ)) :=
  stable_implies_int_prop Teo_Stability_PathCovering d

private lemma forestRealization_induce_connected {V : Type*} [Finite V] (d : V → ℕ)
    [Nonempty (ConstrainedRealization d SimpleGraph.IsAcyclic)] :
    ((realizationGraph d).induce {G : DegreeRealization d | G.1.IsAcyclic}).Connected :=
  ⟨fun G H ↦ by
    obtain ⟨w⟩ := (forestRealizationGraph_connected d).preconnected G H
    exact ⟨w.map ⟨id, fun h ↦ by simpa [constrainedRealizationGraph_adj] using h⟩⟩⟩

/-- **Theorem (Subsection 8.5, L1592–1598)**: the zero-forcing number $Z$ has the interval
property in $\mathcal{F}(d)$. -/
theorem zeroForcing_hasIntervalPropertyIn_forests {V : Type*} [Finite V] (d : V → ℕ) :
    HasIntervalPropertyIn d {G : DegreeRealization d | G.1.IsAcyclic}
      (fun G : SimpleGraph V ↦ (G.zeroForcingNumber : ℤ)) := by
  rw [hasIntervalPropertyIn_iff]; intro G₁ G₂ hG₁ hG₂ k hk₁ hk₂
  have : Nonempty (ConstrainedRealization d SimpleGraph.IsAcyclic) := ⟨⟨G₁, hG₁⟩⟩
  exact (hasIntervalPropertyIn_iff _ _ _).mp
    (printparamgeneral (forestRealization_induce_connected d) (zero_forc_stable d))
    hG₁ hG₂ k hk₁ hk₂

/-- **Theorem (Subsection 8.5, L1592–1598)**: the Z-Grundy domination number
$\gamma_{\mathrm{gr}}^Z$ has the interval property in $\mathcal{F}(d)$. -/
theorem zGrundy_hasIntervalPropertyIn_forests {V : Type*} [Finite V] (d : V → ℕ) :
    HasIntervalPropertyIn d {G : DegreeRealization d | G.1.IsAcyclic}
      (fun G : SimpleGraph V ↦ (G.zGrundyDominationNumber : ℤ)) := by
  rw [hasIntervalPropertyIn_iff]; intro G₁ G₂ hG₁ hG₂ k hk₁ hk₂
  have : Nonempty (ConstrainedRealization d SimpleGraph.IsAcyclic) := ⟨⟨G₁, hG₁⟩⟩
  exact (hasIntervalPropertyIn_iff _ _ _).mp
    (printparamgeneral (forestRealization_induce_connected d) (zgrundy_stable d))
    hG₁ hG₂ k hk₁ hk₂

end ZeroForcingAndZGrundy

end Papers.arxiv_2603_07439
