module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.ContractedTree
public import Papers.arxiv_2610_25391.LocalTID
public import Papers.arxiv_2610_25391.LocalTIDScales
public import Papers.arxiv_2610_25391.RandomGraphDefs
public import Papers.arxiv_2610_25391.TreeMessage
public import Papers.arxiv_2610_25391.TreeMessageReroot
public import Papers.arxiv_2610_25391.WassersteinRecursion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupling Independence by Local Marked Tree Messages

Formalizes `\label{lem:CI-by-local-message}` (`eq:strong-CI-by-local-message` and
`eq:bad-component-message-expansion`) from `arXiv:2610.25391v2`, proving that the single-site
conditional Wasserstein-1 influence `colorWDist G Φ v` is bounded above by the marked tree
message `treeMessage` on the cycle-contracted tree `contractedTree G J` for every feasible
list-coloring instance `Φ` and vertex `v ∈ Φ.verts ∩ J`, under standard Lean axioms.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.local_ci_by_local_message_of_badVerts`: general finite-graph version
  of `\label{lem:CI-by-local-message}` for any superset `badVerts` of high-degree vertices.
* `Papers.arxiv_2610_25391.local_ci_by_local_message`: specialization to `SimpleGraph (Fin n)`
  with `highDegVerts G (erCutoffD η d)`.

## Source correspondence

`section/coupling-independence.tex` (`arXiv:2610.25391v2`),
lines 422–574.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

/-! ### Active Subtree Components and Message Comparisons -/

section ActiveTreeComponents

variable {α : Type*} [Fintype α] {T : SimpleGraph α}

private noncomputable def treeActiveComp (hT : T.IsTree) (M : Finset α) (r : α) : Finset α := by
  classical
  exact Finset.univ.filter fun ω ↦ ∀ z ∈ (treePath hT r ω).support, z ∈ M

private lemma mem_treeActiveComp {hT : T.IsTree} {M : Finset α} {r ω : α} :
    ω ∈ treeActiveComp hT M r ↔ ∀ z ∈ (treePath hT r ω).support, z ∈ M := by
  classical simp [treeActiveComp]

private lemma self_mem_treeActiveComp {hT : T.IsTree} {M : Finset α} {r : α} (hr : r ∈ M) :
    r ∈ treeActiveComp hT M r := by
  rw [mem_treeActiveComp, treePath_self]; simp [hr]

private lemma treeActiveComp_subset {hT : T.IsTree} {M : Finset α} {r : α} :
    treeActiveComp hT M r ⊆ M := fun ω hω ↦
  mem_treeActiveComp.mp hω ω (treePath hT r ω).end_mem_support

private lemma treeActiveComp_mono {hT : T.IsTree} {M₁ M₂ : Finset α} (hM : M₁ ⊆ M₂) (r : α) :
    treeActiveComp hT M₁ r ⊆ treeActiveComp hT M₂ r := fun _ hω ↦
  mem_treeActiveComp.mpr fun z hz ↦ hM (mem_treeActiveComp.mp hω z hz)

private lemma isTree_induce_treeActiveComp (hT : T.IsTree) {M : Finset α} {r : α} (hr : r ∈ M) :
    (T.induce (treeActiveComp hT M r : Set α)).IsTree := by
  classical
  refine isTree_induce_of_path_closed hT (self_mem_treeActiveComp hr) fun u hu x hx ↦ ?_
  rw [Finset.mem_coe, mem_treeActiveComp] at hu ⊢
  intro z hz
  have htake : (treePath hT r u).takeUntil x hx = treePath hT r x :=
    treePath_unique hT ((treePath_isPath hT r u).takeUntil hx)
  exact hu z ((treePath hT r u).support_takeUntil_subset_support hx (htake ▸ hz))

private lemma treeActiveComp_eq_of_mem {hT : T.IsTree} {M : Finset α} {r₁ r₂ : α}
    (hr : r₂ ∈ treeActiveComp hT M r₁) :
    treeActiveComp hT M r₂ = treeActiveComp hT M r₁ := by
  classical
  have hsub : ∀ {a b : α}, b ∈ treeActiveComp hT M a →
      treeActiveComp hT M b ⊆ treeActiveComp hT M a := fun {a b} hba u hu ↦ by
    rw [mem_treeActiveComp] at hba hu ⊢
    intro z hz
    let w := (treePath hT a b).append (treePath hT b u)
    have hzw : z ∈ w.support :=
      w.support_toPath_subset_support ((treePath_unique hT w.toPath.2) ▸ hz)
    exact ((Walk.mem_support_append_iff _ _).mp hzw).elim (hba z) (hu z)
  have hr₁ : r₁ ∈ treeActiveComp hT M r₂ := by
    rw [mem_treeActiveComp] at hr ⊢
    intro z hz
    rw [← treePath_reverse hT r₁ r₂, Walk.support_reverse, List.mem_reverse] at hz
    exact hr z hz
  exact Finset.Subset.antisymm (hsub hr) (hsub hr₁)

omit [Fintype α] in
private def induceSubsetIso [DecidableEq α] {S₁ S₂ : Finset α} (hS : S₁ ⊆ S₂) :
    T.induce (S₁ : Set α) ≃g
      (T.induce (S₂ : Set α)).induce
        ((Finset.univ.filter fun x : (S₂ : Set α) ↦ x.1 ∈ S₁) : Set (S₂ : Set α)) :=
  { toEquiv :=
      { toFun := fun x ↦ ⟨⟨x.1, hS x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun y ↦ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    map_rel_iff' := Iff.rfl }

omit [Fintype α] in
private lemma treeMessage_induce_mono {S₁ S₂ : Finset α} (hS : S₁ ⊆ S₂)
    (hT₁ : (T.induce (S₁ : Set α)).IsTree) (hT₂ : (T.induce (S₂ : Set α)).IsTree)
    (isGood : α → Bool) (cost : α → ℝ) {r : α} (hr : r ∈ S₁)
    {α' : ℝ} (hα : 0 ≤ α') (hcost : ∀ x, 0 ≤ cost x) :
    treeMessage hT₁ (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α' ⟨r, hr⟩ ≤
      treeMessage hT₂ (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α' ⟨r, hS hr⟩ := by
  classical
  let e := induceSubsetIso (T := T) hS
  have hTU := e.symm.isTree_iff.mpr hT₁
  have hrU : (⟨r, hS hr⟩ : (S₂ : Set α)) ∈ Finset.univ.filter fun x : (S₂ : Set α) ↦ x.1 ∈ S₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
  calc treeMessage hT₁ (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α' ⟨r, hr⟩
      = treeMessage hTU (fun u ↦ isGood u.1.1) (fun u ↦ cost u.1.1) α' ⟨⟨r, hS hr⟩, hrU⟩ :=
        treeMessage_congr_iso hT₁ hTU e (fun u ↦ isGood u.1) (fun u ↦ isGood u.1.1)
          (fun _ ↦ rfl) (fun u ↦ cost u.1) (fun u ↦ cost u.1.1) (fun _ ↦ rfl) α' ⟨r, hr⟩
    _ ≤ treeMessage hT₂ (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α' ⟨r, hS hr⟩ :=
        treeMessage_mono_subtree hT₂ hrU hTU (fun u ↦ isGood u.1) (fun u ↦ cost u.1) hα
          (fun u ↦ hcost u.1)

omit [Fintype α] in
private lemma connected_induce_subset [DecidableEq α] {S₁ S₂ : Finset α} (hS : S₁ ⊆ S₂)
    (hT₁ : (T.induce (S₁ : Set α)).IsTree) :
    ((T.induce (S₂ : Set α)).induce
      ((Finset.univ.filter fun x : (S₂ : Set α) ↦ x.1 ∈ S₁) : Set (S₂ : Set α))).Connected :=
  ((induceSubsetIso (T := T) hS).symm.isTree_iff.mpr hT₁).connected

private lemma treeMessage_treeActiveComp_le_reroot (hT : T.IsTree)
    {M M' : Finset α} (hM' : M' ⊆ M) {r ω : α} (hrM : r ∈ M) (hrNot : r ∉ M')
    (hωM' : ω ∈ M') (hωC : ω ∈ treeActiveComp hT M r)
    (isGood : α → Bool) (cost : α → ℝ) {α' : ℝ} (hα₀ : 0 < α') (hα₁ : α' ≤ 1)
    (hcost : ∀ x, 0 ≤ cost x) :
    let hC := isTree_induce_treeActiveComp hT hrM
    let hC' := isTree_induce_treeActiveComp hT hωM'
    treeMessage hC' (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α' ⟨ω, self_mem_treeActiveComp hωM'⟩ ≤
      (T.dist r ω : ℝ) * α'⁻¹ ^ (T.dist r ω) *
        treeMessage hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α'
          ⟨r, self_mem_treeActiveComp hrM⟩ := by
  classical
  intro hC hC'
  have hne : (⟨ω, hωC⟩ : (treeActiveComp hT M r : Set α)) ≠ ⟨r, self_mem_treeActiveComp hrM⟩ :=
    fun h ↦ by have hωr : ω = r := congrArg Subtype.val h; exact hrNot (hωr ▸ hωM')
  let D := treeCompAfterDelete hC ⟨r, self_mem_treeActiveComp hrM⟩ ⟨ω, hωC⟩
  have hD_tree := isTree_induce_treeCompAfterDelete hC ⟨r, self_mem_treeActiveComp hrM⟩ ⟨ω, hωC⟩ hne
  let D_val : Finset α := D.map ⟨Subtype.val, Subtype.val_injective⟩
  have hC'_sub_D : treeActiveComp hT M' ω ⊆ D_val := by
    intro u hu
    have huC : u ∈ treeActiveComp hT M r :=
      treeActiveComp_eq_of_mem hωC ▸ treeActiveComp_mono hM' ω hu
    refine Finset.mem_map.mpr ⟨⟨u, huC⟩, (mem_treeCompAfterDelete_iff_notMem_path hC _ _ _).mpr
      ⟨hne, fun hr_on ↦ hrNot (mem_treeActiveComp.mp hu r ?_)⟩, rfl⟩
    have hmap := congrArg Walk.support (induce_treePath_map hT hC ⟨ω, hωC⟩ ⟨u, huC⟩)
    rw [Walk.support_map] at hmap
    exact hmap ▸ List.mem_map.mpr ⟨⟨r, self_mem_treeActiveComp hrM⟩, hr_on, rfl⟩
  have hDval_sub : D_val ⊆ treeActiveComp hT M r := fun _ hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2
  have hmemD : ∀ x : (D_val : Set α),
      (⟨x.1, hDval_sub x.2⟩ : (treeActiveComp hT M r : Set α)) ∈ D := fun x ↦ by
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp x.2
    exact (Subtype.ext hyx : y = ⟨x.1, hDval_sub x.2⟩) ▸ hy
  let eD : T.induce (D_val : Set α) ≃g (T.induce (treeActiveComp hT M r : Set α)).induce
      (D : Set (treeActiveComp hT M r : Set α)) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨⟨x.1, hDval_sub x.2⟩, hmemD x⟩
          invFun := fun y ↦ ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have hDval_tree : (T.induce (D_val : Set α)).IsTree := eD.isTree_iff.mpr hD_tree
  have hωD : ω ∈ D_val :=
    Finset.mem_map.mpr ⟨⟨ω, hωC⟩, mem_treeCompAfterDelete_self hC _ _ hne, rfl⟩
  calc treeMessage hC' (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α' ⟨ω, self_mem_treeActiveComp hωM'⟩
      ≤ treeMessage hDval_tree (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α' ⟨ω, hωD⟩ :=
        treeMessage_induce_mono hC'_sub_D hC' hDval_tree isGood cost
          (self_mem_treeActiveComp hωM') hα₀.le hcost
    _ = treeMessage hD_tree (fun u ↦ isGood u.1.1) (fun u ↦ cost u.1.1) α'
          ⟨⟨ω, hωC⟩, mem_treeCompAfterDelete_self hC _ _ hne⟩ :=
        treeMessage_congr_iso hDval_tree hD_tree eD
          (fun u ↦ isGood u.1) (fun u ↦ isGood u.1.1) (fun _ ↦ rfl)
          (fun u ↦ cost u.1) (fun u ↦ cost u.1.1) (fun _ ↦ rfl) α' ⟨ω, hωD⟩
    _ ≤ (T.dist r ω : ℝ) * α'⁻¹ ^ (T.dist r ω) *
          treeMessage hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α'
            ⟨r, self_mem_treeActiveComp hrM⟩ := by
        have hrr := treeMessage_reroot_le hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1)
          hα₀ hα₁ (fun u ↦ hcost u.1) hne
        rwa [induce_dist_eq hT hC] at hrr

private lemma treeMessage_treeActiveComp_sdiff_eq_sub [DecidableEq α] (hT : T.IsTree)
    {M : Finset α} (isGood : α → Bool) (cost : α → ℝ) (α' : ℝ)
    {r : α} (hrM : r ∈ M) (hrBad : isGood r = false) :
    let C := treeActiveComp hT M r
    let hC := isTree_induce_treeActiveComp hT hrM
    let B := treeActiveComp hT (M.filter fun ω ↦ isGood ω = false) r
    let B_C : Finset (C : Set α) := Finset.univ.filter fun x ↦ x.1 ∈ B
    ∀ w ∈ treeBoundaryChildren hC ⟨r, self_mem_treeActiveComp hrM⟩ B_C,
      ∃ hwM : w.1 ∈ M \ B,
        treeMessage (isTree_induce_treeActiveComp hT hwM)
          (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α' ⟨w.1, self_mem_treeActiveComp hwM⟩ =
        treeMessageSub hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α'
          ⟨r, self_mem_treeActiveComp hrM⟩ w := by
  intro C hC B B_C w hw
  rw [mem_treeBoundaryChildren] at hw
  obtain ⟨b, hbB, hwChild, hwNotB⟩ := hw
  have hbB' : b.1 ∈ B := (Finset.mem_filter.mp hbB).2
  have hwNotB' : w.1 ∉ B := fun h ↦ hwNotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hwM : w.1 ∈ M \ B := Finset.mem_sdiff.mpr ⟨treeActiveComp_subset w.2, hwNotB'⟩
  refine ⟨hwM, ?_⟩
  have hrBadM : r ∈ M.filter (fun ω ↦ isGood ω = false) := Finset.mem_filter.mpr ⟨hrM, hrBad⟩
  have hdesc_eq : ∀ u : (C : Set α),
      u ∈ treeDescendants hC ⟨r, self_mem_treeActiveComp hrM⟩ w ↔
        u.1 ∈ treeActiveComp hT (M \ B) w.1 := by
    intro u
    rw [mem_treeDescendants_iff_mem_path hC, mem_treeActiveComp]
    have hw_iff : w ∈ (treePath hC ⟨r, self_mem_treeActiveComp hrM⟩ u).support ↔
        w.1 ∈ (treePath hT r u.1).support := by
      have hsupp : (treePath hT r u.1).support =
          (treePath hC ⟨r, self_mem_treeActiveComp hrM⟩ u).support.map Subtype.val := by
        have hmap := congrArg Walk.support
          (induce_treePath_map hT hC ⟨r, self_mem_treeActiveComp hrM⟩ u)
        rw [Walk.support_map] at hmap; exact hmap.symm
      rw [hsupp, List.mem_map]
      exact ⟨fun h ↦ ⟨w, h, rfl⟩, fun ⟨z, hz, hzw⟩ ↦ Subtype.ext hzw ▸ hz⟩
    rw [hw_iff]
    rw [mem_treeChildren hC, induce_dist_eq hT hC, induce_dist_eq hT hC] at hwChild
    constructor
    · intro hw_on z hz
      obtain ⟨p₁, p₂, hp₁, hp₂, happ⟩ :=
        (treePath_isPath hT r u.1).mem_support_iff_exists_append.mp hw_on
      rw [treePath_unique hT hp₁, treePath_unique hT hp₂] at happ
      have hz_ru : z ∈ (treePath hT r u.1).support :=
        happ ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
      refine Finset.mem_sdiff.mpr ⟨mem_treeActiveComp.mp u.2 z hz_ru, fun hzB ↦ hwNotB' ?_⟩
      have hB_tree := isTree_induce_treeActiveComp hT hrBadM
      have hw_on_rz : w.1 ∈ (treePath hT r z).support := by
        let hsub_p := (treePath hT w.1 u.1).takeUntil z hz
        let hcat := (treePath hT r w.1).append hsub_p
        have hnd : hcat.IsPath := by
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
          have hnd_all := (happ ▸ treePath_isPath hT r u.1).support_nodup
          rw [Walk.support_append, List.nodup_append] at hnd_all
          refine ⟨hnd_all.1,
            ((treePath_isPath hT w.1 u.1).takeUntil hz).support_nodup.sublist (List.tail_sublist _),
            fun x hx y hy hxy ↦ hnd_all.2.2 x hx y ?_ hxy⟩
          have hpre := (treePath hT w.1 u.1).support_takeUntil_prefix_support hz
          cases h1 : hsub_p.support with
          | nil => simp [h1] at hy
          | cons a1 l1 =>
            cases h2 : (treePath hT w.1 u.1).support with
            | nil => simp [h2] at hpre
            | cons a2 l2 =>
              rw [h1, h2] at hpre; rw [h1] at hy
              exact (List.cons_prefix_cons.mp hpre).2.subset hy
        rw [← treePath_unique hT hnd]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (treePath hT r w.1).end_mem_support)
      exact mem_of_mem_treePath_of_isTree_induce hT hB_tree
        (self_mem_treeActiveComp hrBadM) hzB hw_on_rz
    · intro hwu
      exact (mem_treePath_iff_notMem_path_of_adj hT hwChild.1 hwChild.2 u.1).mpr
        fun hb_on ↦ (Finset.mem_sdiff.mp (hwu b.1 hb_on)).2 hbB'
  have hsub_C : treeActiveComp hT (M \ B) w.1 ⊆ C := by
    intro u hu; rw [mem_treeActiveComp] at hu ⊢; intro z hz
    let q := (treePath hT r w.1).append (treePath hT w.1 u)
    have hzq : z ∈ q.support :=
      q.support_toPath_subset_support ((treePath_unique hT q.toPath.2) ▸ hz)
    exact ((Walk.mem_support_append_iff _ _).mp hzq).elim
      (mem_treeActiveComp.mp w.2 z) fun h ↦ (Finset.mem_sdiff.mp (hu z h)).1
  let e : T.induce (treeActiveComp hT (M \ B) w.1 : Set α) ≃g
      (T.induce (C : Set α)).induce
        (treeDescendants hC ⟨r, self_mem_treeActiveComp hrM⟩ w : Set _) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨⟨x.1, hsub_C x.2⟩, (hdesc_eq ⟨x.1, hsub_C x.2⟩).mpr x.2⟩
          invFun := fun y ↦ ⟨y.1.1, (hdesc_eq y.1).mp y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  rw [← treeMessage_induce_descendants hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α'
    ⟨r, self_mem_treeActiveComp hrM⟩ w]
  exact treeMessage_congr_iso (isTree_induce_treeActiveComp hT hwM)
    (isTree_induce_treeDescendants hC ⟨r, self_mem_treeActiveComp hrM⟩ w) e
    (fun u ↦ isGood u.1) (fun u ↦ isGood u.1.1) (fun _ ↦ rfl)
    (fun u ↦ cost u.1) (fun u ↦ cost u.1.1) (fun _ ↦ rfl) α' ⟨w.1, self_mem_treeActiveComp hwM⟩

end ActiveTreeComponents

/-! ### Wasserstein-1 Block Conditioning and Single-Color Removal Helpers -/

section BlockCouplingHelpers

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

private lemma condSpinDist_decomp_block {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (U : Finset V) (x : V → Fin q) :
    μ x = ∑ σ : U → Fin q, marginalSpinDist μ U σ * condSpinDist μ U σ x := by
  let σ₀ : U → Fin q := fun u ↦ x u.1
  rw [Finset.sum_eq_single σ₀]
  · rw [marginalSpinDist_def, condSpinDist_def]; dsimp only
    have hmatch : ∀ u : U, x u.1 = σ₀ u := fun _ ↦ rfl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmatch h]
    by_cases h0 : pinMass μ U σ₀ = 0
    · rw [h0, zero_mul]; exact eq_zero_of_pinMass_eq_zero hμ.nonneg h0 hmatch
    · exact (mul_div_cancel₀ _ h0).symm
  · intro σ _ hne
    rw [condSpinDist_def]; dsimp only
    have hnot : ¬ ∀ u : U, x u.1 = σ u := fun h ↦ hne (funext fun u ↦ (h u).symm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
  · intro h; exact absurd (Finset.mem_univ σ₀) h

private lemma condSpinDist_condSpinDist_of_mem {μ : (V → Fin q) → ℝ}
    {U : Finset V} {v : V} (hvU : v ∈ U) {a : Fin q}
    (ha : 0 < pinMass μ {v} (fun _ ↦ a)) {σ : U → Fin q}
    (hσ : 0 < marginalSpinDist (condSpinDist μ {v} (fun _ ↦ a)) U σ) :
    0 < pinMass μ U σ ∧
      condSpinDist (condSpinDist μ {v} (fun _ ↦ a)) U σ = condSpinDist μ U σ := by
  let μa := condSpinDist μ {v} (fun _ ↦ a)
  have hσ_v : σ ⟨v, hvU⟩ = a := by
    by_contra hne
    have h0 : marginalSpinDist μa U σ = 0 := by
      rw [marginalSpinDist_def, pinMass_def]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxσ := (Finset.mem_filter.mp hx).2
      dsimp only [μa]; rw [condSpinDist_def]; dsimp only
      split_ifs with h
      · exact absurd ((hxσ ⟨v, hvU⟩).symm.trans (h ⟨v, Finset.mem_singleton_self v⟩)) hne
      · rfl
    linarith
  have hmass_eq : pinMass μa U σ = pinMass μ U σ / pinMass μ {v} (fun _ ↦ a) := by
    rw [pinMass_def, pinMass_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxσ := (Finset.mem_filter.mp hx).2
    have hxv : ∀ u : ({v} : Finset V), x u.1 = a := fun u ↦ by
      rw [Finset.mem_singleton.mp u.2, hxσ ⟨v, hvU⟩, hσ_v]
    dsimp only [μa]; rw [condSpinDist_def]; dsimp only
    simp only [hxv, implies_true, ↓reduceIte]
  have hpos : 0 < pinMass μ U σ := by
    rw [marginalSpinDist_def, hmass_eq, div_pos_iff_of_pos_right ha] at hσ; exact hσ
  refine ⟨hpos, funext fun x ↦ ?_⟩
  change condSpinDist μa U σ x = condSpinDist μ U σ x
  rw [condSpinDist_def, condSpinDist_def, hmass_eq]; dsimp only
  split_ifs with hxσ
  · have hxv : ∀ u : ({v} : Finset V), x u.1 = a := fun u ↦ by
      rw [Finset.mem_singleton.mp u.2, hxσ ⟨v, hvU⟩, hσ_v]
    dsimp only [μa]; rw [condSpinDist_def]; dsimp only
    simp only [hxv, implies_true, ↓reduceIte]
    exact div_div_div_cancel_right₀ ha.ne' (μ x) (pinMass μ U σ)
  · rfl

private lemma wassersteinOne_le_add_of_embed_pair {W' W : Type*} [Fintype W'] [Fintype W]
    [DecidableEq W'] [DecidableEq W]
    (ι₁ ι₂ : (W' → Fin q) → (W → Fin q)) (hι₁ : Function.Injective ι₁)
    (hι₂ : Function.Injective ι₂) (K : ℕ)
    (hdist : ∀ g₁ g₂ : W' → Fin q, hammingDist (ι₁ g₁) (ι₂ g₂) ≤ K + hammingDist g₁ g₂)
    {μ' ν' : (W' → Fin q) → ℝ} (hμ' : IsProbDist μ') (hν' : IsProbDist ν')
    {μ ν : (W → Fin q) → ℝ}
    (hμ_eq : ∀ g, μ (ι₁ g) = μ' g) (hμ_zero : ∀ y, y ∉ Set.range ι₁ → μ y = 0)
    (hν_eq : ∀ g, ν (ι₂ g) = ν' g) (hν_zero : ∀ y, y ∉ Set.range ι₂ → ν y = 0) :
    wassersteinOne μ ν ≤ (K : ℝ) + wassersteinOne μ' ν' := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨γ', hγ', hcost'⟩ := exists_isCoupling_lt_add hμ' hν' hε
  rw [isCoupling_def] at hγ'
  let γ : (W → Fin q) × (W → Fin q) → ℝ := fun p ↦
    if h₁ : ∃ g₁, ι₁ g₁ = p.1 then
      if h₂ : ∃ g₂, ι₂ g₂ = p.2 then γ' (h₁.choose, h₂.choose) else 0
    else 0
  have hγ_apply (g₁ g₂ : W' → Fin q) : γ (ι₁ g₁, ι₂ g₂) = γ' (g₁, g₂) := by
    have h₁ : ∃ g, ι₁ g = ι₁ g₁ := ⟨g₁, rfl⟩
    have h₂ : ∃ g, ι₂ g = ι₂ g₂ := ⟨g₂, rfl⟩
    dsimp only [γ]
    simp only [h₁, h₂, ↓reduceDIte, hι₁ h₁.choose_spec, hι₂ h₂.choose_spec]
  have hz₁ : ∀ y₁ y₂, y₁ ∉ Set.range ι₁ → γ (y₁, y₂) = 0 := fun y₁ _ hy₁ ↦ by
    dsimp only [γ]; split_ifs with h₁ h₂; exacts [absurd h₁ hy₁, absurd h₁ hy₁, rfl]
  have hz₂ : ∀ y₁ y₂, y₂ ∉ Set.range ι₂ → γ (y₁, y₂) = 0 := fun _ y₂ hy₂ ↦ by
    dsimp only [γ]; split_ifs with h₁ h₂; exacts [absurd h₂ hy₂, rfl, rfl]
  have hsum_emb : ∀ (ι : (W' → Fin q) → (W → Fin q)), Function.Injective ι →
      ∀ (f : (W → Fin q) → ℝ), (∀ y ∉ Set.range ι, f y = 0) →
        ∑ y : W → Fin q, f y = ∑ g : W' → Fin q, f (ι g) := fun ι hι f hf ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) fun y _ hy ↦
        hf y fun ⟨g, hg⟩ ↦ hy (Finset.mem_image.mpr ⟨g, Finset.mem_univ g, hg⟩),
      Finset.sum_image fun _ _ _ _ h ↦ hι h]
  have hγ : IsCoupling μ ν γ := (isCoupling_def _ _ _).mpr
    ⟨fun p ↦ by dsimp only [γ]; split_ifs; exacts [hγ'.1 _, le_rfl, le_rfl],
     fun y₁ ↦ by
       by_cases hy₁ : y₁ ∈ Set.range ι₁
       · obtain ⟨g₁, rfl⟩ := hy₁
         rw [hsum_emb ι₂ hι₂ _ fun y₂ hy₂ ↦ hz₂ (ι₁ g₁) y₂ hy₂]
         simp_rw [hγ_apply]; rw [hγ'.2.1 g₁, hμ_eq g₁]
       · rw [hμ_zero y₁ hy₁]; exact Finset.sum_eq_zero fun y₂ _ ↦ hz₁ y₁ y₂ hy₁,
     fun y₂ ↦ by
       by_cases hy₂ : y₂ ∈ Set.range ι₂
       · obtain ⟨g₂, rfl⟩ := hy₂
         rw [hsum_emb ι₁ hι₁ _ fun y₁ hy₁ ↦ hz₁ y₁ (ι₂ g₂) hy₁]
         simp_rw [hγ_apply]; rw [hγ'.2.2 g₂, hν_eq g₂]
       · rw [hν_zero y₂ hy₂]; exact Finset.sum_eq_zero fun y₁ _ ↦ hz₂ y₁ y₂ hy₂⟩
  have hsum_γ' : ∑ p : (W' → Fin q) × (W' → Fin q), γ' p = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [hγ'.2.1]; exact hμ'.sum_eq_one
  have hcost : ∑ p : (W → Fin q) × (W → Fin q), γ p * (hammingDist p.1 p.2 : ℝ) ≤
      (K : ℝ) + ∑ p : (W' → Fin q) × (W' → Fin q), γ' p * (hammingDist p.1 p.2 : ℝ) := by
    rw [Fintype.sum_prod_type, hsum_emb ι₁ hι₁ _ fun y₁ hy₁ ↦
      Finset.sum_eq_zero fun y₂ _ ↦ by rw [hz₁ y₁ y₂ hy₁, zero_mul]]
    calc ∑ g₁ : W' → Fin q, ∑ y₂ : W → Fin q, γ (ι₁ g₁, y₂) * (hammingDist (ι₁ g₁) y₂ : ℝ)
        = ∑ g₁ : W' → Fin q, ∑ g₂ : W' → Fin q,
            γ' (g₁, g₂) * (hammingDist (ι₁ g₁) (ι₂ g₂) : ℝ) :=
          Finset.sum_congr rfl fun g₁ _ ↦ by
            rw [hsum_emb ι₂ hι₂ _ fun y₂ hy₂ ↦ by rw [hz₂ (ι₁ g₁) y₂ hy₂, zero_mul]]
            exact Finset.sum_congr rfl fun g₂ _ ↦ by rw [hγ_apply]
      _ = ∑ p : (W' → Fin q) × (W' → Fin q), γ' p * (hammingDist (ι₁ p.1) (ι₂ p.2) : ℝ) := by
          rw [Fintype.sum_prod_type]
      _ ≤ ∑ p : (W' → Fin q) × (W' → Fin q), γ' p * ((K : ℝ) + (hammingDist p.1 p.2 : ℝ)) :=
          Finset.sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_left (by exact_mod_cast hdist p.1 p.2) (hγ'.1 p)
      _ = (K : ℝ) + ∑ p : (W' → Fin q) × (W' → Fin q), γ' p * (hammingDist p.1 p.2 : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_γ', one_mul]
  exact (wassersteinOne_le_of_isCoupling hγ).trans (by linarith)

private lemma wassersteinOne_cond_block_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (Φ : FeasibleListInstance G q) (U : Finset V) (hU : U ⊆ Φ.verts)
    (σ τ : (Finset.univ.filter fun x : Φ.verts ↦ x.1 ∈ U) → Fin q)
    (hσ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists
      (Finset.univ.filter fun x : Φ.verts ↦ x.1 ∈ U) σ)
    (hτ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists
      (Finset.univ.filter fun x : Φ.verts ↦ x.1 ∈ U) τ) :
    let GΦ := G.induce (Φ.verts : Set V)
    let UΦ : Finset Φ.verts := Finset.univ.filter fun x : Φ.verts ↦ x.1 ∈ U
    let W := Φ.verts \ U
    let GW := G.induce (W : Set V)
    let L_of : (UΦ → Fin q) → W → Finset (Fin q) := fun π x ↦
      Φ.lists ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ \
        (Finset.univ.filter fun u : UΦ ↦ G.Adj x.1 u.1.1).image π
    (properListColorings GW (L_of σ)).Nonempty ∧ (properListColorings GW (L_of τ)).Nonempty ∧
    wassersteinOne
      (condSpinDist (uniformListColoringDist GΦ Φ.lists) UΦ σ)
      (condSpinDist (uniformListColoringDist GΦ Φ.lists) UΦ τ) ≤
      (U.card : ℝ) +
        wassersteinOne (uniformListColoringDist GW (L_of σ))
          (uniformListColoringDist GW (L_of τ)) := by
  intro GΦ UΦ W GW L_of
  let lift : (UΦ → Fin q) → (W → Fin q) → (Φ.verts → Fin q) := fun π g x ↦
    if hx : x ∈ UΦ then π ⟨x, hx⟩
    else g ⟨x.1, Finset.mem_sdiff.mpr
      ⟨x.2, fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
  have hlift_inj : ∀ π, Function.Injective (lift π) := fun π g₁ g₂ heq ↦ funext fun y ↦ by
    have hyU : (⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ : Φ.verts) ∉ UΦ := fun h ↦
      (Finset.mem_sdiff.mp y.2).2 (Finset.mem_filter.mp h).2
    simpa only [lift, hyU, ↓reduceDIte] using congr_fun heq ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
  have hlift_bridge : ∀ (π : UΦ → Fin q) (hπ : IsFeasiblePinning GΦ Φ.lists UΦ π),
      (properListColorings GW (L_of π)).Nonempty ∧
      (∀ g, condSpinDist (uniformListColoringDist GΦ Φ.lists) UΦ π (lift π g) =
        uniformListColoringDist GW (L_of π) g) ∧
      (∀ f, f ∉ Set.range (lift π) →
        condSpinDist (uniformListColoringDist GΦ Φ.lists) UΦ π f = 0) := by
    intro π hπ
    obtain ⟨f₀, hf₀, hf₀π⟩ := hπ
    have hiff : ∀ g : W → Fin q,
        g ∈ properListColorings GW (L_of π) ↔ lift π g ∈ pinExtensions GΦ Φ.lists UΦ π := by
      intro g
      rw [mem_properListColorings, isProperListColoring_iff, pinExtensions_eq_filter,
        Finset.mem_filter, mem_properListColorings, isProperListColoring_iff]
      constructor
      · rintro ⟨hgL, hgAdj⟩
        refine ⟨⟨fun x ↦ ?_, fun x₁ x₂ hadj ↦ ?_⟩, fun u ↦ by simp [lift, u.2]⟩
        · by_cases hx : x ∈ UΦ
          · simp only [lift, hx, ↓reduceDIte, ← hf₀π ⟨x, hx⟩]; exact hf₀.1 x
          · simp only [lift, hx, ↓reduceDIte]
            exact (Finset.mem_sdiff.mp (hgL _)).1
        · by_cases h₁ : x₁ ∈ UΦ <;> by_cases h₂ : x₂ ∈ UΦ
          · simp only [lift, h₁, h₂, ↓reduceDIte, ← hf₀π ⟨x₁, h₁⟩, ← hf₀π ⟨x₂, h₂⟩]
            exact hf₀.2 x₁ x₂ hadj
          · simp only [lift, h₁, h₂, ↓reduceDIte]
            intro heq
            have hmem := (Finset.mem_sdiff.mp (hgL ⟨x₂.1, Finset.mem_sdiff.mpr
              ⟨x₂.2, fun h ↦ h₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩)).2
            exact hmem (Finset.mem_image.mpr
              ⟨⟨x₁, h₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, heq⟩)
          · simp only [lift, h₁, h₂, ↓reduceDIte]
            intro heq
            have hmem := (Finset.mem_sdiff.mp (hgL ⟨x₁.1, Finset.mem_sdiff.mpr
              ⟨x₁.2, fun h ↦ h₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩)).2
            exact hmem (Finset.mem_image.mpr
              ⟨⟨x₂, h₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, heq.symm⟩)
          · simp only [lift, h₁, h₂, ↓reduceDIte]; exact hgAdj _ _ hadj
      · rintro ⟨⟨hlL, hlAdj⟩, _⟩
        refine ⟨fun y ↦ ?_, fun y₁ y₂ hadj ↦ ?_⟩
        · have hyU : (⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ : Φ.verts) ∉ UΦ := fun h ↦
            (Finset.mem_sdiff.mp y.2).2 (Finset.mem_filter.mp h).2
          refine Finset.mem_sdiff.mpr ⟨?_, fun hmem ↦ ?_⟩
          · simpa only [lift, hyU, ↓reduceDIte, Subtype.eta] using
              hlL ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
          · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
            have hne := hlAdj ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ u.1 (Finset.mem_filter.mp hu).2
            simp only [lift, hyU, u.2, ↓reduceDIte, Subtype.eta] at hne
            exact hne heq.symm
        · have h₁ : (⟨y₁.1, (Finset.mem_sdiff.mp y₁.2).1⟩ : Φ.verts) ∉ UΦ := fun h ↦
            (Finset.mem_sdiff.mp y₁.2).2 (Finset.mem_filter.mp h).2
          have h₂ : (⟨y₂.1, (Finset.mem_sdiff.mp y₂.2).1⟩ : Φ.verts) ∉ UΦ := fun h ↦
            (Finset.mem_sdiff.mp y₂.2).2 (Finset.mem_filter.mp h).2
          simpa only [lift, h₁, h₂, ↓reduceDIte, Subtype.eta] using
            hlAdj ⟨y₁.1, (Finset.mem_sdiff.mp y₁.2).1⟩ ⟨y₂.1, (Finset.mem_sdiff.mp y₂.2).1⟩ hadj
    have hcard : (properListColorings GW (L_of π)).card = (pinExtensions GΦ Φ.lists UΦ π).card := by
      refine Finset.card_bij (fun g _ ↦ lift π g) (fun g hg ↦ (hiff g).mp hg)
        (fun _ _ _ _ h ↦ hlift_inj π h) fun f hf ↦ ?_
      let g : W → Fin q := fun y ↦ f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
      have hfg : lift π g = f := funext fun x ↦ by
        rw [pinExtensions_eq_filter, Finset.mem_filter] at hf
        by_cases hx : x ∈ UΦ
        · simp only [lift, hx, ↓reduceDIte]; exact (hf.2 ⟨x, hx⟩).symm
        · simp only [lift, hx, ↓reduceDIte, g, Subtype.eta]
      exact ⟨g, (hiff g).mpr (hfg.symm ▸ hf), hfg⟩
    have hne : (properListColorings GW (L_of π)).Nonempty := by
      rw [← Finset.card_pos, hcard, Finset.card_pos]
      exact (isFeasiblePinning_iff_nonempty_pinExtensions GΦ Φ.lists UΦ π).mp ⟨f₀, hf₀, hf₀π⟩
    refine ⟨hne, fun g ↦ ?_, fun f hf ↦ ?_⟩
    · rw [condSpinDist_uniformListColoringDist_eq GΦ Φ.lists Φ.nonempty ⟨f₀, hf₀, hf₀π⟩, ← hcard]
      by_cases hg : g ∈ properListColorings GW (L_of π)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hiff g).mp hg) h,
          uniformListColoringDist_of_mem hg]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hiff g).mpr h) hg,
          uniformListColoringDist_of_notMem hg]
    · rw [condSpinDist_uniformListColoringDist_eq GΦ Φ.lists Φ.nonempty ⟨f₀, hf₀, hf₀π⟩]
      refine ite_eq_right_iff.mpr fun hmem ↦ (hf ?_).elim
      refine ⟨fun y ↦ f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, funext fun x ↦ ?_⟩
      rw [pinExtensions_eq_filter, Finset.mem_filter] at hmem
      by_cases hx : x ∈ UΦ
      · simp only [lift, hx, ↓reduceDIte]; exact (hmem.2 ⟨x, hx⟩).symm
      · simp only [lift, hx, ↓reduceDIte, Subtype.eta]
  obtain ⟨hneσ, hσ_eq, hσ_z⟩ := hlift_bridge σ hσ
  obtain ⟨hneτ, hτ_eq, hτ_z⟩ := hlift_bridge τ hτ
  have hUΦ_card : UΦ.card = U.card :=
    Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun u hu ↦
        ⟨⟨u, hU hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
  have hdist : ∀ g₁ g₂ : W → Fin q,
      hammingDist (lift σ g₁) (lift τ g₂) ≤ U.card + hammingDist g₁ g₂ := by
    intro g₁ g₂
    rw [hammingDist_def, hammingDist_def, ← hUΦ_card]
    let S_diff := Finset.univ.filter fun x : Φ.verts ↦ lift σ g₁ x ≠ lift τ g₂ x
    let embW : W ↪ Φ.verts :=
      ⟨fun y ↦ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Φ.verts → V) h)⟩
    let S_W := (Finset.univ.filter fun y : W ↦ g₁ y ≠ g₂ y).map embW
    have hsub : S_diff ⊆ UΦ ∪ S_W := by
      intro x hx
      by_cases hxU : x ∈ UΦ
      · exact Finset.mem_union_left _ hxU
      · refine Finset.mem_union_right _ (Finset.mem_map.mpr ?_)
        have hxW : x.1 ∈ W := Finset.mem_sdiff.mpr
          ⟨x.2, fun h ↦ hxU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
        refine ⟨⟨x.1, hxW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
        have hne := (Finset.mem_filter.mp hx).2
        simpa only [lift, hxU, ↓reduceDIte] using hne
    calc S_diff.card ≤ (UΦ ∪ S_W).card := Finset.card_le_card hsub
      _ ≤ UΦ.card + S_W.card := Finset.card_union_le _ _
      _ = UΦ.card + (Finset.univ.filter fun y : W ↦ g₁ y ≠ g₂ y).card := by simp [S_W]
  exact ⟨hneσ, hneτ, wassersteinOne_le_add_of_embed_pair (lift σ) (lift τ) (hlift_inj σ)
    (hlift_inj τ) U.card hdist
    (isProbDist_uniformListColoringDist GW (L_of σ) hneσ)
    (isProbDist_uniformListColoringDist GW (L_of τ) hneτ) hσ_eq hσ_z hτ_eq hτ_z⟩

private lemma wassersteinOne_remove_single_color_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (Φ : FeasibleListInstance G q) (w : Φ.verts) (c₁ c₂ : Fin q)
    {L₁ L₂ : Φ.verts → Finset (Fin q)}
    (hL₁ : ∀ x, L₁ x = if x = w then Φ.lists w \ {c₁} else Φ.lists x)
    (hL₂ : ∀ x, L₂ x = if x = w then Φ.lists w \ {c₂} else Φ.lists x)
    (hne₁ : (properListColorings (G.induce (Φ.verts : Set V)) L₁).Nonempty)
    (hne₂ : (properListColorings (G.induce (Φ.verts : Set V)) L₂).Nonempty) :
    wassersteinOne (uniformListColoringDist (G.induce (Φ.verts : Set V)) L₁)
      (uniformListColoringDist (G.induce (Φ.verts : Set V)) L₂) ≤ colorWDist G Φ w := by
  let GΦ := G.induce (Φ.verts : Set V)
  let μ₁ := uniformListColoringDist GΦ L₁
  let μ₂ := uniformListColoringDist GΦ L₂
  let μΦ := uniformListColoringDist GΦ Φ.lists
  have hμ₁ : IsProbDist μ₁ := isProbDist_uniformListColoringDist GΦ L₁ hne₁
  have hμ₂ : IsProbDist μ₂ := isProbDist_uniformListColoringDist GΦ L₂ hne₂
  let p₁ := singleSiteMarginal μ₁ w
  let p₂ := singleSiteMarginal μ₂ w
  have hp₁ : IsProbDist p₁ := isProbDist_singleSiteMarginal hμ₁ w
  have hp₂ : IsProbDist p₂ := isProbDist_singleSiteMarginal hμ₂ w
  have hdecomp : ∀ (L : Φ.verts → Finset (Fin q)) (hne : (properListColorings GΦ L).Nonempty)
      (x : Φ.verts → Fin q),
      uniformListColoringDist GΦ L x =
        ∑ c : Fin q, singleSiteMarginal (uniformListColoringDist GΦ L) w c *
          condSpinDist (uniformListColoringDist GΦ L) {w} (fun _ ↦ c) x := fun L hne x ↦ by
    have hμL := isProbDist_uniformListColoringDist GΦ L hne
    rw [Finset.sum_eq_single (x w)]
    · rw [condSpinDist_def, pinMass_singleton]; dsimp only
      have hmatch : ∀ u : ({w} : Finset Φ.verts), x u.1 = x w := fun u ↦ by
        rw [Finset.mem_singleton.mp u.2]
      split_ifs with h
      · by_cases h0 : singleSiteMarginal (uniformListColoringDist GΦ L) w (x w) = 0
        · rw [h0, zero_mul]
          exact eq_zero_of_pinMass_eq_zero hμL.nonneg (by rwa [pinMass_singleton]) hmatch
        · exact (mul_div_cancel₀ _ h0).symm
      · exact absurd hmatch h
    · intro c _ hne_c
      rw [condSpinDist_def]; dsimp only
      have hnot : ¬ ∀ u : ({w} : Finset Φ.verts), x u.1 = c := fun h ↦
        hne_c (h ⟨w, Finset.mem_singleton_self w⟩).symm
      split_ifs with h; exacts [absurd h hnot, mul_zero _]
    · intro h; exact absurd (Finset.mem_univ (x w)) h
  have hcond_eq : ∀ (c₀ : Fin q) (L : Φ.verts → Finset (Fin q))
      (hL : ∀ x, L x = if x = w then Φ.lists w \ {c₀} else Φ.lists x)
      (hne : (properListColorings GΦ L).Nonempty) (c : Fin q)
      (hc : 0 < singleSiteMarginal (uniformListColoringDist GΦ L) w c),
      IsFeasiblePinning GΦ Φ.lists {w} (fun _ ↦ c) ∧
        condSpinDist (uniformListColoringDist GΦ L) {w} (fun _ ↦ c) =
          condSpinDist μΦ {w} (fun _ ↦ c) := by
    intro c₀ L hL hne c hc
    obtain ⟨f, hf, hfw⟩ := (singleSiteMarginal_uniformListColoringDist_pos_iff GΦ L hne w c).mp hc
    have hsub : ∀ x, L x ⊆ Φ.lists x := fun x ↦ by
      rw [hL x]; split_ifs with hxw
      · exact hxw ▸ Finset.sdiff_subset
      · exact Finset.Subset.rfl
    have hcc₀ : c ≠ c₀ := by
      have hfL := (mem_properListColorings.mp hf).1 w
      rw [hL w] at hfL
      simp only [↓reduceIte, hfw, Finset.mem_sdiff, Finset.mem_singleton] at hfL
      exact hfL.2
    have hfeasL : IsFeasiblePinning GΦ L {w} (fun _ ↦ c) :=
      ⟨f, mem_properListColorings.mp hf, fun u ↦ by rw [Finset.mem_singleton.mp u.2, hfw]⟩
    have hfeasΦ : IsFeasiblePinning GΦ Φ.lists {w} (fun _ ↦ c) :=
      ⟨f, ⟨fun x ↦ hsub x ((mem_properListColorings.mp hf).1 x),
        (mem_properListColorings.mp hf).2⟩, fun u ↦ by rw [Finset.mem_singleton.mp u.2, hfw]⟩
    have hpin_eq :
        pinExtensions GΦ L {w} (fun _ ↦ c) = pinExtensions GΦ Φ.lists {w} (fun _ ↦ c) := by
      ext g
      rw [pinExtensions_eq_filter, pinExtensions_eq_filter, Finset.mem_filter, Finset.mem_filter,
        mem_properListColorings, mem_properListColorings, isProperListColoring_iff,
        isProperListColoring_iff]
      refine ⟨fun ⟨⟨hg1, hg2⟩, hgw⟩ ↦ ⟨⟨fun x ↦ hsub x (hg1 x), hg2⟩, hgw⟩,
        fun ⟨⟨hg1, hg2⟩, hgw⟩ ↦ ⟨⟨fun x ↦ ?_, hg2⟩, hgw⟩⟩
      rw [hL x]; split_ifs with hxw
      · subst hxw
        exact Finset.mem_sdiff.mpr
          ⟨hg1 x, Finset.notMem_singleton.mpr ((hgw ⟨x, Finset.mem_singleton_self x⟩).symm ▸ hcc₀)⟩
      · exact hg1 x
    refine ⟨hfeasΦ, funext fun g ↦ ?_⟩
    rw [condSpinDist_uniformListColoringDist_eq GΦ L hne hfeasL,
      condSpinDist_uniformListColoringDist_eq GΦ Φ.lists Φ.nonempty hfeasΦ, hpin_eq]
  let ω : Fin q × Fin q → ℝ := fun z ↦ p₁ z.1 * p₂ z.2
  have hmix := wassersteinOne_mixture_le (ω := ω)
    (fun z ↦ mul_nonneg (hp₁.nonneg z.1) (hp₂.nonneg z.2))
    (fun c ↦ by dsimp only [ω]; rw [← Finset.mul_sum, hp₂.sum_eq_one, mul_one])
    (fun d ↦ by dsimp only [ω]; rw [← Finset.sum_mul, hp₁.sum_eq_one, one_mul])
    (fun c hc ↦ isProbDist_condSpinDist hμ₁ (by rw [pinMass_singleton]; exact hc))
    (fun d hd ↦ isProbDist_condSpinDist hμ₂ (by rw [pinMass_singleton]; exact hd))
    (hdecomp L₁ hne₁) (hdecomp L₂ hne₂) (M := fun _ ↦ colorWDist G Φ w)
    fun c d hcd ↦ by
      have hc : 0 < p₁ c := lt_of_le_of_ne (hp₁.nonneg c) fun h ↦ by
        dsimp only [ω] at hcd; rw [← h, zero_mul] at hcd; exact lt_irrefl _ hcd
      have hd : 0 < p₂ d := lt_of_le_of_ne (hp₂.nonneg d) fun h ↦ by
        dsimp only [ω] at hcd; rw [← h, mul_zero] at hcd; exact lt_irrefl _ hcd
      obtain ⟨hfc, heqc⟩ := hcond_eq c₁ L₁ hL₁ hne₁ c hc
      obtain ⟨hfd, heqd⟩ := hcond_eq c₂ L₂ hL₂ hne₂ d hd
      rw [heqc, heqd]
      exact wassersteinOne_cond_singleton_le_colorWDist G Φ w hfc hfd
  refine hmix.trans_eq ?_
  rw [← Finset.sum_mul, Fintype.sum_prod_type]
  dsimp only [ω]
  simp_rw [← Finset.mul_sum, hp₂.sum_eq_one, mul_one]
  rw [hp₁.sum_eq_one, one_mul]

end BlockCouplingHelpers

/-! ### Strong Induction and `lem:CI-by-local-message` -/

section LocalCIMain

attribute [local instance] fintypeContractedNode decidableEqContractedNode

variable {V : Type*} [DecidableEq V]

private noncomputable def activeNodes (G : SimpleGraph V) (J S : Finset V) :
    Finset (ContractedNode G J) := by
  classical
  exact Finset.univ.filter fun ω ↦ ∃ x : J, x.1 ∈ S ∧ contractNode G J x = ω

private lemma mem_activeNodes {G : SimpleGraph V} {J S : Finset V} {ω : ContractedNode G J} :
    ω ∈ activeNodes G J S ↔ ∃ x : J, x.1 ∈ S ∧ contractNode G J x = ω := by
  classical simp [activeNodes]

private lemma walk_contractedTree_active {G : SimpleGraph V} {J S : Finset V}
    {a b : (S : Set V)} (p : (G.induce (S : Set V)).Walk a b)
    (hp : ∀ z ∈ p.support, z.1 ∈ J) :
    ∃ q : (contractedTree G J).Walk
        (contractNode G J ⟨a.1, hp a p.start_mem_support⟩)
        (contractNode G J ⟨b.1, hp b p.end_mem_support⟩),
      q.length ≤ p.length ∧ ∀ ω ∈ q.support, ω ∈ activeNodes G J S := by
  induction p with
  | @nil u =>
    exact ⟨.nil, le_rfl, fun ω hω ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hω
      exact mem_activeNodes.mpr ⟨⟨u.1, hp u (List.mem_singleton.mpr rfl)⟩, u.2, hω.symm⟩⟩
  | @cons x y z hadj p' ih =>
    have hp' : ∀ u ∈ p'.support, u.1 ∈ J := fun u hu ↦ hp u (List.mem_cons_of_mem _ hu)
    obtain ⟨q, hlen, hsupp⟩ := ih hp'
    let hxJ : x.1 ∈ J := hp x (List.mem_cons_self)
    let hyJ : y.1 ∈ J := hp' y p'.start_mem_support
    by_cases heq : contractNode G J ⟨x.1, hxJ⟩ = contractNode G J ⟨y.1, hyJ⟩
    · refine ⟨q.copy heq.symm rfl, by rw [Walk.length_copy, Walk.length_cons]; omega, fun ω hω ↦ ?_⟩
      rw [Walk.support_copy] at hω; exact hsupp ω hω
    · refine ⟨.cons ((contractedTree_adj_iff G J _ _).mpr ⟨heq, ⟨x.1, hxJ⟩, ⟨y.1, hyJ⟩,
        rfl, rfl, hadj⟩) q, by rw [Walk.length_cons, Walk.length_cons]; omega, fun ω hω ↦ ?_⟩
      rcases List.mem_cons.mp hω with rfl | hq
      · exact mem_activeNodes.mpr ⟨⟨x.1, hxJ⟩, x.2, rfl⟩
      · exact hsupp ω hq

variable [Fintype V]

private lemma local_ci_strong_of_badVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {η d : ℝ} {q : ℕ} (hη₀ : 0 < η) (hη₁ : η < 1) (hd : localThresholdD η ≤ d)
    (hq : (1 + η) * d ≤ (q : ℝ))
    (badVerts : Finset V) (hbad : ∀ x : V, erCutoffD η d < G.degree x → x ∈ badVerts)
    {J : Finset V} (hJ : IsTreeOrUnicyclic (G.induce (J : Set V))) :
    let hT := isTree_contractedTree G J hJ
    let D := erCutoffD η d
    let R := localScaleR η d
    let r := localScaler η d
    let ρ := localRho η
    let A := 2 * ((D : ℝ) ^ R + 1)
    let W := graphWDist G q
    let isGood := contractIsGood G J badVerts r
    let cost := contractCost G J r R A W
    ∀ (n : ℕ) (Φ : FeasibleListInstance G q), Φ.verts.card = n →
      ∀ (v : Φ.verts) (hvJ : v.1 ∈ J),
        let ωv := contractNode G J ⟨v.1, hvJ⟩
        let hωvM : ωv ∈ activeNodes G J Φ.verts := mem_activeNodes.mpr ⟨⟨v.1, hvJ⟩, v.2, rfl⟩
        colorWDist G Φ v ≤
          treeMessage (isTree_induce_treeActiveComp hT hωvM)
            (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ ⟨ωv, self_mem_treeActiveComp hωvM⟩ := by
  intro hT D R r ρ A W isGood cost
  obtain ⟨hD_lb, hD_ub, hD2, _, _⟩ := erCutoffD_bounds_of_threshold hη₀ hη₁ hd
  obtain ⟨hR4, hRr, _, _, _⟩ := localScaleR_bounds hη₀ hη₁ hd
  obtain ⟨_, _, _, _, _, _, hqD8, _, _⟩ := weak_param_delta_bounds hη₀ hη₁ hD_lb hD_ub hq
  have hρ₀ : 0 < ρ := localRho_pos η
  have hρ₁ : ρ < 1 := localRho_lt_one hη₀
  have hA_ge2 : (2 : ℝ) ≤ A := by
    dsimp only [A]
    have hpow : (0 : ℝ) ≤ (D : ℝ) ^ R := by positivity
    linarith
  have hW_nn : 0 ≤ W := graphWDist_nonneg G q
  have hcost_nn : ∀ ω, 0 ≤ cost ω := contractCost_nonneg (by linarith) hW_nn
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Φ hcard v hvJ
    let vJ : J := ⟨v.1, hvJ⟩
    let M := activeNodes G J Φ.verts
    let ωv := contractNode G J vJ
    have hωvM : ωv ∈ M := mem_activeNodes.mpr ⟨vJ, v.2, rfl⟩
    let C := treeActiveComp hT M ωv
    let hC := isTree_induce_treeActiveComp hT hωvM
    let rC : (C : Set (ContractedNode G J)) := ⟨ωv, self_mem_treeActiveComp hωvM⟩
    let msg := treeMessage hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ rC
    have hmsg_nn : 0 ≤ msg := treeMessage_nonneg hC _ _ hρ₀.le (fun u ↦ hcost_nn u.1) rC
    by_cases hvBnd : vJ ∈ contractBoundary G J r R
    · -- Boundary case: `v ∈ Σ`
      exact (colorWDist_le_graphWDist G Φ v).trans
        ((le_contractCost_of_mem_contractBoundary (by linarith) hW_nn hvBnd).trans
          (cost_le_treeMessage hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) hρ₀.le
            (fun u ↦ hcost_nn u.1) rC))
    · cases hgv : isGood ωv
      · -- First interior case: `v ∉ Σ` and `node(v)` is bad
        let B := treeActiveComp hT (M.filter fun ω ↦ isGood ω = false) ωv
        have hωvB : ωv ∈ B := self_mem_treeActiveComp (Finset.mem_filter.mpr ⟨hωvM, hgv⟩)
        have hB_sub_C : B ⊆ C := treeActiveComp_mono (Finset.filter_subset _ _) ωv
        let B_C : Finset (C : Set (ContractedNode G J)) := Finset.univ.filter fun x ↦ x.1 ∈ B
        have hrC_B : rC ∈ B_C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωvB⟩
        have hB_tree : ((contractedTree G J).induce (B : Set (ContractedNode G J))).IsTree :=
          isTree_induce_treeActiveComp hT (Finset.mem_filter.mpr ⟨hωvM, hgv⟩)
        have hB_C_conn :
            (((contractedTree G J).induce (C : Set _)).induce (B_C : Set _)).Connected :=
          connected_induce_subset hB_sub_C hB_tree
        have hB_C_bad : ∀ x ∈ B_C, isGood x.1 = false := fun x hx ↦
          (Finset.mem_filter.mp (treeActiveComp_subset (Finset.mem_filter.mp hx).2)).2
        have hexp := treeMessage_bad_component_expansion hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1)
          ρ hrC_B hB_C_conn hB_C_bad
        let U : Finset V := (Φ.verts ∩ J).filter fun x ↦ ∃ hx : x ∈ J, contractNode G J ⟨x, hx⟩ ∈ B
        have hU_sub : U ⊆ Φ.verts := fun _ hx ↦ (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1
        have hU_subJ : U ⊆ J := fun _ hx ↦ (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
        have hvU : v.1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨v.2, hvJ⟩, hvJ, hωvB⟩
        by_cases hU_bnd : ∃ x ∈ U, ∃ hxJ : x ∈ J, (⟨x, hxJ⟩ : J) ∈ contractBoundary G J r R
        · obtain ⟨x, hxU, hxJ, hxBnd⟩ := hU_bnd
          have hxB : contractNode G J ⟨x, hxJ⟩ ∈ B := (Finset.mem_filter.mp hxU).2.2
          have hx_le : W ≤ cost (contractNode G J ⟨x, hxJ⟩) :=
            le_contractCost_of_mem_contractBoundary (by linarith) hW_nn hxBnd
          have hcost_le : cost (contractNode G J ⟨x, hxJ⟩) ≤ ∑ y ∈ B_C, cost y.1 :=
            Finset.single_le_sum (fun y _ ↦ hcost_nn y.1)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩ :
                (⟨contractNode G J ⟨x, hxJ⟩, hB_sub_C hxB⟩ : (C : Set _)) ∈ B_C)
          have hsum_nn : 0 ≤ ∑ w ∈ treeBoundaryChildren hC rC B_C,
              treeMessageSub hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ rC w :=
            Finset.sum_nonneg fun w _ ↦
              treeMessageSub_nonneg hC _ _ hρ₀.le (fun u ↦ hcost_nn u.1) rC w
          exact (colorWDist_le_graphWDist G Φ v).trans (by linarith)
        · push Not at hU_bnd
          -- Subcase 2b: `U ∩ Σ = ∅`
          have hU_card_le : (U.card : ℝ) ≤ ∑ x ∈ B_C, cost x.1 := by
            have hsum_B : ∑ x ∈ B_C, cost x.1 = ∑ ω ∈ B, cost ω :=
              Finset.sum_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun ω hω ↦ ⟨⟨ω, hB_sub_C hω⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩, rfl⟩)
                fun _ _ ↦ rfl
            rw [hsum_B]
            have hfib : U.card = ∑ ω ∈ B,
                (U.filter fun x ↦ ∃ hx : x ∈ J, contractNode G J ⟨x, hx⟩ = ω).card := by
              calc U.card
                  = ∑ ω ∈ B, (U.filter fun x ↦
                      (if hx : x ∈ J then contractNode G J ⟨x, hx⟩ else ωv) = ω).card := by
                    rw [Finset.card_eq_sum_card_fiberwise (f := fun x ↦
                      if hx : x ∈ J then contractNode G J ⟨x, hx⟩ else ωv)
                      fun x hx ↦ by
                        simp only [hU_subJ hx, ↓reduceDIte]
                        exact (Finset.mem_filter.mp hx).2.2]
                _ = ∑ ω ∈ B,
                      (U.filter fun x ↦ ∃ hx : x ∈ J, contractNode G J ⟨x, hx⟩ = ω).card := by
                    refine Finset.sum_congr rfl fun ω _ ↦
                      congrArg Finset.card (Finset.filter_congr fun x hx ↦ ?_)
                    simp [hU_subJ hx]
            rw [hfib, Nat.cast_sum]
            refine Finset.sum_le_sum fun ω hωB ↦ ?_
            cases hcyc : isCycleNode G J ω
            · obtain ⟨x₀, hx₀Φ, hx₀ω⟩ := mem_activeNodes.mp (treeActiveComp_subset (hB_sub_C hωB))
              have hx₀U : x₀.1 ∈ U :=
                Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hx₀Φ, x₀.2⟩, x₀.2, hx₀ω.symm ▸ hωB⟩
              have hx₀Bnd := hU_bnd x₀.1 hx₀U x₀.2
              have hcost_ω : cost ω = A :=
                hx₀ω ▸ contractCost_of_not_isCycleNode_notMem_boundary (hx₀ω.symm ▸ hcyc) hx₀Bnd
              have hcard_le1 :
                  (U.filter fun x ↦ ∃ hx : x ∈ J, contractNode G J ⟨x, hx⟩ = ω).card ≤ 1 := by
                refine (Finset.card_le_card (t := {x₀.1}) fun x hx ↦ ?_).trans (by simp)
                obtain ⟨_, hxJ, hxω⟩ := Finset.mem_filter.mp hx
                have heq : (⟨x, hxJ⟩ : J) = x₀ := contractNode_injOn_notMem (hxω.trans hx₀ω.symm)
                  ((isCycleNode_eq_false_iff G J ω).mp hcyc _ hxω)
                exact Finset.mem_singleton.mpr (congrArg Subtype.val heq)
              rw [hcost_ω]
              have h1 :
                  ((U.filter fun x ↦ ∃ hx : x ∈ J, contractNode G J ⟨x, hx⟩ = ω).card : ℝ) ≤ 1 := by
                exact_mod_cast hcard_le1
              linarith
            · dsimp only [cost]
              rw [contractCost_of_isCycleNode hcyc]
              have hcard_le :
                  (U.filter fun x ↦ ∃ hx : x ∈ J, contractNode G J ⟨x, hx⟩ = ω).card ≤
                  ((cycleVerts G J).filter fun x ↦ x ∉ contractBoundary G J r R).card := by
                refine Finset.card_le_card_of_injOn
                  (fun x ↦ if hx : x ∈ J then (⟨x, hx⟩ : J) else vJ)
                  (fun x hx ↦ ?_) (fun x hx y hy h ↦ ?_)
                · obtain ⟨hxU, hxJ, hxω⟩ := Finset.mem_filter.mp hx
                  simp only [Finset.mem_coe, Finset.mem_filter, hxJ, ↓reduceDIte]
                  exact ⟨(isCycleNode_contractNode G J ⟨x, hxJ⟩).mp (hxω.symm ▸ hcyc),
                    hU_bnd x hxU hxJ⟩
                · obtain ⟨_, hxJ, _⟩ := Finset.mem_filter.mp hx
                  obtain ⟨_, hyJ, _⟩ := Finset.mem_filter.mp hy
                  simp only [hxJ, hyJ, ↓reduceDIte] at h
                  exact congrArg Subtype.val h
              let k_int : ℝ := ((cycleVerts G J).filter fun x ↦ x ∉ contractBoundary G J r R).card
              have hreal :
                  ((U.filter fun x ↦ ∃ hx : x ∈ J, contractNode G J ⟨x, hx⟩ = ω).card : ℝ) ≤
                    k_int := Nat.cast_le.mpr hcard_le
              have hA_mul : k_int ≤ A * k_int :=
                le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
              have hterm_nn : (0 : ℝ) ≤
                  W * ((cycleVerts G J).filter fun x ↦ x ∈ contractBoundary G J r R).card :=
                mul_nonneg hW_nn (Nat.cast_nonneg _)
              linarith
          let W_verts := Φ.verts \ U
          let V_bnd : Finset V := W_verts.filter fun w ↦ ∃ u ∈ U, G.Adj u w
          -- Structural properties of every boundary neighbor `w ∈ V_bnd`
          have hVbnd_props : ∀ w ∈ V_bnd,
              ∃ (hwJ : w ∈ J) (hwC : contractNode G J ⟨w, hwJ⟩ ∈ C),
                (⟨contractNode G J ⟨w, hwJ⟩, hwC⟩ : (C : Set _)) ∈ treeBoundaryChildren hC rC B_C ∧
                isGood (contractNode G J ⟨w, hwJ⟩) = true ∧
                isCycleNode G J (contractNode G J ⟨w, hwJ⟩) = false ∧
                G.degree w ≤ D ∧
                ∃! u : V, u ∈ U ∧ G.Adj u w := by
            intro w hw
            obtain ⟨hwW, u₀, hu₀U, hu₀w⟩ := Finset.mem_filter.mp hw
            obtain ⟨hwΦ, hwNotU⟩ := Finset.mem_sdiff.mp hwW
            have hu₀J := hU_subJ hu₀U
            have hwJ : w ∈ J :=
              mem_J_of_notMem_contractBoundary_adj G J (hU_bnd u₀ hu₀U hu₀J) hu₀w
            let ωw := contractNode G J ⟨w, hwJ⟩
            have hωwNotB : ωw ∉ B := fun h ↦
              hwNotU (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hwΦ, hwJ⟩, hwJ, h⟩)
            have hωwM : ωw ∈ M := mem_activeNodes.mpr ⟨⟨w, hwJ⟩, hwΦ, rfl⟩
            have hstep_from_U : ∀ u (huU : u ∈ U), G.Adj u w →
                let huJ := hU_subJ huU
                let ωu := contractNode G J ⟨u, huJ⟩
                (contractedTree G J).Adj ωu ωw ∧
                  (contractedTree G J).dist ωv ωw = (contractedTree G J).dist ωv ωu + 1 ∧
                  ωw ∈ C := by
              intro u huU huw
              have huJ := hU_subJ huU
              have hωuB : contractNode G J ⟨u, huJ⟩ ∈ B := (Finset.mem_filter.mp huU).2.2
              have hne : contractNode G J ⟨u, huJ⟩ ≠ ωw := fun h ↦ hωwNotB (h ▸ hωuB)
              have hadj : (contractedTree G J).Adj (contractNode G J ⟨u, huJ⟩) ωw :=
                (contractedTree_adj_iff G J _ _).mpr ⟨hne, ⟨u, huJ⟩, ⟨w, hwJ⟩, rfl, rfl, huw⟩
              have hnot_on : ωw ∉ (treePath hT ωv (contractNode G J ⟨u, huJ⟩)).support := fun h ↦
                hωwNotB (mem_of_mem_treePath_of_isTree_induce hT hB_tree hωvB hωuB h)
              have hcat_eq : (treePath hT ωv (contractNode G J ⟨u, huJ⟩)).concat hadj =
                  treePath hT ωv ωw :=
                treePath_unique hT ((treePath_isPath hT _ _).concat hnot_on hadj)
              have hdist : (contractedTree G J).dist ωv ωw =
                  (contractedTree G J).dist ωv (contractNode G J ⟨u, huJ⟩) + 1 := by
                rw [← length_treePath hT, ← length_treePath hT, ← hcat_eq, Walk.length_concat]
              have hωwC : ωw ∈ C := mem_treeActiveComp.mpr fun z hz ↦ by
                rw [← hcat_eq, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
                rcases hz with hz' | rfl
                · exact mem_treeActiveComp.mp (hB_sub_C hωuB) z hz'
                · exact hωwM
              exact ⟨hadj, hdist, hωwC⟩
            obtain ⟨hadj₀, hdist₀, hωwC⟩ := hstep_from_U u₀ hu₀U hu₀w
            have hωu₀B : contractNode G J ⟨u₀, hu₀J⟩ ∈ B := (Finset.mem_filter.mp hu₀U).2.2
            have hgood_w : isGood ωw = true := by
              cases hg : isGood ωw
              · exfalso; apply hωwNotB
                have hnot_on : ωw ∉ (treePath hT ωv (contractNode G J ⟨u₀, hu₀J⟩)).support :=
                  fun h ↦ hωwNotB (mem_of_mem_treePath_of_isTree_induce hT hB_tree hωvB hωu₀B h)
                have hcat_eq : (treePath hT ωv (contractNode G J ⟨u₀, hu₀J⟩)).concat hadj₀ =
                    treePath hT ωv ωw :=
                  treePath_unique hT ((treePath_isPath hT _ _).concat hnot_on hadj₀)
                refine mem_treeActiveComp.mpr fun z hz ↦ ?_
                rw [← hcat_eq, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
                rcases hz with hz' | rfl
                · exact mem_treeActiveComp.mp hωu₀B z hz'
                · exact Finset.mem_filter.mpr ⟨hωwM, hg⟩
              · rfl
            have hcyc_w : isCycleNode G J ωw = false :=
              isCycleNode_eq_false_of_contractIsGood hgood_w
            have hdeg_w : G.degree w ≤ D := by
              by_contra hlt; push Not at hlt
              have hwBad := hbad w hlt
              have hinit : contractIsBadInit G J badVerts ωw = true :=
                (contractIsBadInit_eq_true_iff G J badVerts ωw).mpr (Or.inr ⟨⟨w, hwJ⟩, rfl, hwBad⟩)
              have hlt' := (contractIsGood_eq_true_iff G J badVerts r ωw).mp hgood_w ωw hinit
              simp at hlt'
            have hmem_bnd : (⟨ωw, hωwC⟩ : (C : Set _)) ∈ treeBoundaryChildren hC rC B_C := by
              rw [mem_treeBoundaryChildren]
              refine ⟨⟨contractNode G J ⟨u₀, hu₀J⟩, hB_sub_C hωu₀B⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωu₀B⟩, ?_,
                fun h ↦ hωwNotB (Finset.mem_filter.mp h).2⟩
              rw [mem_treeChildren hC, induce_dist_eq hT hC, induce_dist_eq hT hC]
              exact ⟨hadj₀, hdist₀⟩
            refine ⟨hwJ, hωwC, hmem_bnd, hgood_w, hcyc_w, hdeg_w, u₀, ⟨hu₀U, hu₀w⟩, ?_⟩
            intro u ⟨huU, huw⟩
            obtain ⟨hadju, hdistu, _⟩ := hstep_from_U u huU huw
            have huJ := hU_subJ huU
            have hpenu : contractNode G J ⟨u, huJ⟩ ∈ (treePath hT ωv ωw).support := by
              rw [mem_treePath_iff_dist hT, dist_eq_one_iff_adj.mpr hadju]; exact hdistu
            have hpen₀ : contractNode G J ⟨u₀, hu₀J⟩ ∈ (treePath hT ωv ωw).support := by
              rw [mem_treePath_iff_dist hT, dist_eq_one_iff_adj.mpr hadj₀]; exact hdist₀
            have hω_eq : contractNode G J ⟨u, huJ⟩ = contractNode G J ⟨u₀, hu₀J⟩ :=
              (hT.isAcyclic.eq_penultimate_of_adj_end (treePath_isPath hT ωv ωw) hadju.symm
                hpenu).trans (hT.isAcyclic.eq_penultimate_of_adj_end (treePath_isPath hT ωv ωw)
                hadj₀.symm hpen₀).symm
            cases hcu : isCycleNode G J (contractNode G J ⟨u₀, hu₀J⟩)
            · exact congrArg Subtype.val (contractNode_injOn_notMem hω_eq
                ((isCycleNode_eq_false_iff G J _).mp hcu _ hω_eq))
            · have huniq := adj_cycleVerts_unique_of_contractedTree G J hJ hcyc_w hcu hadj₀.symm rfl
              exact congrArg Subtype.val (huniq.unique ⟨hω_eq, huw.symm⟩ ⟨rfl, hu₀w.symm⟩)
          let ω_of : ∀ w ∈ V_bnd, (C : Set (ContractedNode G J)) := fun w hw ↦
            ⟨contractNode G J ⟨w, (hVbnd_props w hw).choose⟩, (hVbnd_props w hw).choose_spec.choose⟩
          have hω_mem_bnd : ∀ w (hw : w ∈ V_bnd), ω_of w hw ∈ treeBoundaryChildren hC rC B_C :=
            fun w hw ↦ (hVbnd_props w hw).choose_spec.choose_spec.1
          have hω_inj : ∀ w₁ (hw₁ : w₁ ∈ V_bnd) w₂ (hw₂ : w₂ ∈ V_bnd),
              ω_of w₁ hw₁ = ω_of w₂ hw₂ → w₁ = w₂ := fun w₁ hw₁ w₂ hw₂ heq ↦ by
            have hval : contractNode G J ⟨w₁, (hVbnd_props w₁ hw₁).choose⟩ =
                contractNode G J ⟨w₂, (hVbnd_props w₂ hw₂).choose⟩ := congrArg Subtype.val heq
            have hcyc₁ := (hVbnd_props w₁ hw₁).choose_spec.choose_spec.2.2.1
            exact congrArg Subtype.val (contractNode_injOn_notMem hval
              ((isCycleNode_eq_false_iff G J _).mp hcyc₁ _ rfl))
          -- Sum over `V_bnd` is bounded by sum over `treeBoundaryChildren`
          let bound_W : ℝ := ∑ w ∈ V_bnd.attach,
            treeMessageSub hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ rC (ω_of w.1 w.2)
          have hsum_Vbnd_le :
              bound_W ≤ ∑ ω ∈ treeBoundaryChildren hC rC B_C,
                treeMessageSub hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ rC ω := by
            let img := V_bnd.attach.image fun w ↦ ω_of w.1 w.2
            calc bound_W
                = ∑ ω ∈ img,
                    treeMessageSub hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ rC ω := by
                  dsimp only [bound_W]
                  rw [Finset.sum_image fun w₁ _ w₂ _ h ↦
                    Subtype.ext (hω_inj w₁.1 w₁.2 w₂.1 w₂.2 h)]
              _ ≤ ∑ ω ∈ treeBoundaryChildren hC rC B_C,
                    treeMessageSub hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ rC ω :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun ω hω ↦ by
                      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hω; exact hω_mem_bnd w.1 w.2)
                    fun ω _ _ ↦ treeMessageSub_nonneg hC _ _ hρ₀.le (fun u ↦ hcost_nn u.1) rC ω
          -- Active nodes of `W_verts` equal `M \ B`
          have hM_W : activeNodes G J W_verts = M \ B := by
            ext ω; simp only [Finset.mem_sdiff, mem_activeNodes, W_verts]
            constructor
            · rintro ⟨x, ⟨hxΦ, hxNotU⟩, rfl⟩
              exact ⟨mem_activeNodes.mpr ⟨x, hxΦ, rfl⟩, fun hB ↦ hxNotU
                (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxΦ, x.2⟩, x.2, hB⟩)⟩
            · rintro ⟨hxM, hxNotB⟩
              obtain ⟨x, hxΦ, rfl⟩ := mem_activeNodes.mp hxM
              exact ⟨x, ⟨hxΦ, fun hxU ↦ hxNotB (Finset.mem_filter.mp hxU).2.2⟩, rfl⟩
          -- Now bound `colorWDist G Φ v` via `colorWDist_le`
          refine (colorWDist_le (M := (U.card : ℝ) + bound_W)
            fun a b ha hb ↦ ?_).trans (by linarith)
          let GΦ := G.induce (Φ.verts : Set V)
          let μΦ : (Φ.verts → Fin q) → ℝ := uniformListColoringDist GΦ Φ.lists
          have hμΦ : IsProbDist μΦ := isProbDist_uniformListColoringDist GΦ Φ.lists Φ.nonempty
          let μa := condSpinDist μΦ {v} (fun _ ↦ a)
          let μb := condSpinDist μΦ {v} (fun _ ↦ b)
          have ha_pos : 0 < pinMass μΦ {v} (fun _ ↦ a) :=
            (pinMass_uniformListColoringDist_pos_iff GΦ Φ.lists Φ.nonempty {v} _).mpr ha
          have hb_pos : 0 < pinMass μΦ {v} (fun _ ↦ b) :=
            (pinMass_uniformListColoringDist_pos_iff GΦ Φ.lists Φ.nonempty {v} _).mpr hb
          have hμa : IsProbDist μa := isProbDist_condSpinDist hμΦ ha_pos
          have hμb : IsProbDist μb := isProbDist_condSpinDist hμΦ hb_pos
          let UΦ : Finset Φ.verts := Finset.univ.filter fun x ↦ x.1 ∈ U
          have hvUΦ : v ∈ UΦ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU⟩
          let p₁ := marginalSpinDist μa UΦ
          let p₂ := marginalSpinDist μb UΦ
          have hp₁ : IsProbDist p₁ := isProbDist_marginalSpinDist hμa UΦ
          have hp₂ : IsProbDist p₂ := isProbDist_marginalSpinDist hμb UΦ
          -- Couple marginals on `UΦ` independently and apply hybrid coupling on `W_verts`
          have hmix := wassersteinOne_mixture_le (p₁ := p₁) (p₂ := p₂)
            (ω := fun z : (UΦ → Fin q) × (UΦ → Fin q) ↦ p₁ z.1 * p₂ z.2)
            (fun z ↦ mul_nonneg (hp₁.nonneg z.1) (hp₂.nonneg z.2))
            (fun σ ↦ by dsimp only; rw [← Finset.mul_sum, hp₂.sum_eq_one, mul_one])
            (fun τ ↦ by dsimp only; rw [← Finset.sum_mul, hp₁.sum_eq_one, one_mul])
            (fun σ hσ ↦ isProbDist_condSpinDist hμa (by rwa [← marginalSpinDist_def]))
            (fun τ hτ ↦ isProbDist_condSpinDist hμb (by rwa [← marginalSpinDist_def]))
            (condSpinDist_decomp_block hμa UΦ) (condSpinDist_decomp_block hμb UΦ)
            (M := fun _ ↦ (U.card : ℝ) + bound_W)
            fun σ τ hστ ↦ by
              have hσp : 0 < p₁ σ := lt_of_le_of_ne (hp₁.nonneg σ) fun h ↦ by
                rw [← h, zero_mul] at hστ; exact lt_irrefl _ hστ
              have hτp : 0 < p₂ τ := lt_of_le_of_ne (hp₂.nonneg τ) fun h ↦ by
                rw [← h, mul_zero] at hστ; exact lt_irrefl _ hστ
              obtain ⟨hσ_pos, hσ_eq⟩ := condSpinDist_condSpinDist_of_mem hvUΦ ha_pos hσp
              obtain ⟨hτ_pos, hτ_eq⟩ := condSpinDist_condSpinDist_of_mem hvUΦ hb_pos hτp
              have hσ_feas : IsFeasiblePinning GΦ Φ.lists UΦ σ :=
                (pinMass_uniformListColoringDist_pos_iff GΦ Φ.lists Φ.nonempty UΦ σ).mp hσ_pos
              have hτ_feas : IsFeasiblePinning GΦ Φ.lists UΦ τ :=
                (pinMass_uniformListColoringDist_pos_iff GΦ Φ.lists Φ.nonempty UΦ τ).mp hτ_pos
              rw [show condSpinDist μa UΦ σ = condSpinDist μΦ UΦ σ from hσ_eq,
                show condSpinDist μb UΦ τ = condSpinDist μΦ UΦ τ from hτ_eq]
              obtain ⟨hneσ, hneτ, hblk⟩ :=
                wassersteinOne_cond_block_le Φ U hU_sub σ τ hσ_feas hτ_feas
              refine hblk.trans (add_le_add_right ?_ (U.card : ℝ))
              -- Hybrid path on `GW = G.induce W_verts` indexed by subsets `S ⊆ V_bnd`
              let GW := G.induce (W_verts : Set V)
              let u_of : ∀ w ∈ V_bnd, UΦ := fun w hw ↦
                let hu := (hVbnd_props w hw).choose_spec.choose_spec.2.2.2.2.choose_spec.1.1
                ⟨⟨(hVbnd_props w hw).choose_spec.choose_spec.2.2.2.2.choose, hU_sub hu⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
              have hu_of_adj : ∀ w (hw : w ∈ V_bnd), G.Adj (u_of w hw).1.1 w := fun w hw ↦
                (hVbnd_props w hw).choose_spec.choose_spec.2.2.2.2.choose_spec.1.2
              have hu_of_uniq : ∀ w (hw : w ∈ V_bnd) (u : UΦ), G.Adj w u.1.1 → u = u_of w hw :=
                fun w hw u hadj ↦ Subtype.ext (Subtype.ext
                  ((hVbnd_props w hw).choose_spec.choose_spec.2.2.2.2.choose_spec.2 u.1.1
                    ⟨(Finset.mem_filter.mp u.2).2, hadj.symm⟩))
              let L_hyb : Finset V → W_verts → Finset (Fin q) := fun S x ↦
                if hx : x.1 ∈ V_bnd then
                  if x.1 ∈ S then Φ.lists ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ \ {τ (u_of x.1 hx)}
                  else Φ.lists ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ \ {σ (u_of x.1 hx)}
                else Φ.lists ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
              have hfilt_eq : ∀ (x : W_verts) (hx : x.1 ∈ V_bnd) (π : UΦ → Fin q),
                  (Finset.univ.filter fun u : UΦ ↦ G.Adj x.1 u.1.1).image π = {π (u_of x.1 hx)} :=
                fun x hx π ↦ by
                  ext c
                  simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  exact ⟨fun ⟨u, hadj, hc⟩ ↦ hc.symm.trans (congrArg π (hu_of_uniq x.1 hx u hadj)),
                    fun hc ↦ ⟨u_of x.1 hx, (hu_of_adj x.1 hx).symm, hc.symm⟩⟩
              have hfilt_emp : ∀ (x : W_verts), x.1 ∉ V_bnd →
                  Finset.univ.filter (fun u : UΦ ↦ G.Adj x.1 u.1.1) = ∅ := fun x hx ↦ by
                rw [Finset.filter_eq_empty_iff]; intro u _ hadj
                exact hx (Finset.mem_filter.mpr
                  ⟨x.2, u.1.1, (Finset.mem_filter.mp u.2).2, hadj.symm⟩)
              have hL_empty : L_hyb ∅ = fun x : W_verts ↦
                  Φ.lists ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ \
                    (Finset.univ.filter fun u : UΦ ↦ G.Adj x.1 u.1.1).image σ := by
                funext x; dsimp only [L_hyb]; by_cases hx : x.1 ∈ V_bnd
                · simp only [hx, ↓reduceDIte, Finset.notMem_empty, ↓reduceIte, hfilt_eq x hx σ]
                · simp only [hx, ↓reduceDIte, hfilt_emp x hx,
                    Finset.image_empty, Finset.sdiff_empty]
              have hL_full : L_hyb V_bnd = fun x : W_verts ↦
                  Φ.lists ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ \
                    (Finset.univ.filter fun u : UΦ ↦ G.Adj x.1 u.1.1).image τ := by
                funext x; dsimp only [L_hyb]; by_cases hx : x.1 ∈ V_bnd
                · simp only [hx, ↓reduceDIte, ↓reduceIte, hfilt_eq x hx τ]
                · simp only [hx, ↓reduceDIte, hfilt_emp x hx,
                    Finset.image_empty, Finset.sdiff_empty]
              have hslack_hyb : ∀ (S : Finset V) (x : W_verts),
                  (L_hyb S x).card + G.degree x.1 ≥ q + GW.degree x := by
                intro S x
                have hdeg_split : (G.induce (Φ.verts : Set V)).degree
                    ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ =
                    GW.degree x + (G.neighborFinset x.1 ∩ U).card := by
                  rw [degree_induce_eq_card_neighborFinset_inter G Φ.verts
                      ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩,
                    degree_induce_eq_card_neighborFinset_inter G W_verts x,
                    ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
                      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
                        (Finset.mem_inter.mp h2).2)]
                  congr 1; ext y; simp only [W_verts, Finset.mem_inter, Finset.mem_union,
                    Finset.mem_sdiff]
                  exact ⟨fun ⟨h1, h2⟩ ↦ if h : y ∈ U then Or.inr ⟨h1, h⟩ else Or.inl ⟨h1, h2, h⟩,
                    fun h ↦ h.elim (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, hU_sub h2⟩)⟩
                have hslack := Φ.slack ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
                dsimp only at hslack
                dsimp only [L_hyb]
                by_cases hx : x.1 ∈ V_bnd
                · have hcard1 : 1 ≤ (G.neighborFinset x.1 ∩ U).card := Finset.card_pos.mpr
                    ⟨(u_of x.1 hx).1.1, Finset.mem_inter.mpr
                      ⟨(G.mem_neighborFinset _ _).mpr (hu_of_adj x.1 hx).symm,
                        (Finset.mem_filter.mp (u_of x.1 hx).2).2⟩⟩
                  have hrem : ∀ c : Fin q,
                      (Φ.lists ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩).card ≤
                        (Φ.lists ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ \ {c}).card + 1 := fun c ↦ by
                    have hs1 := Finset.card_sdiff_add_card_inter
                      (Φ.lists ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) {c}
                    have hs2 :
                        (Φ.lists ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ ∩ {c}).card ≤ 1 :=
                      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
                    omega
                  by_cases hxS : x.1 ∈ S
                  · simp only [hx, hxS, ↓reduceDIte, ↓reduceIte]
                    have := hrem (τ (u_of x.1 hx)); omega
                  · simp only [hx, hxS, ↓reduceDIte, ↓reduceIte]
                    have := hrem (σ (u_of x.1 hx)); omega
                · simp only [hx, ↓reduceDIte]; omega
              -- Induct on `S ⊆ V_bnd` for both feasibility and the Wasserstein telescope
              have hhyb : ∀ (S : Finset V) (hS : S ⊆ V_bnd),
                  (properListColorings GW (L_hyb S)).Nonempty ∧
                  wassersteinOne (uniformListColoringDist GW (L_hyb ∅))
                    (uniformListColoringDist GW (L_hyb S)) ≤
                    ∑ w ∈ S.attach,
                      treeMessageSub hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ rC
                        (ω_of w.1 (hS w.2)) := by
                intro S
                induction S using Finset.induction_on with
                | empty =>
                  intro _
                  have hne0 : (properListColorings GW (L_hyb ∅)).Nonempty := hL_empty.symm ▸ hneσ
                  refine ⟨hne0, ?_⟩
                  rw [wassersteinOne_self (isProbDist_uniformListColoringDist GW _ hne0)]
                  simp
                | @insert w S hwS ihS =>
                  intro hSub
                  have hwV : w ∈ V_bnd := hSub (Finset.mem_insert_self w S)
                  have hSSub : S ⊆ V_bnd := fun _ hx ↦ hSub (Finset.mem_insert_of_mem hx)
                  obtain ⟨hneS, hWS⟩ := ihS hSSub
                  have hwW : w ∈ W_verts := (Finset.mem_filter.mp hwV).1
                  let wW : W_verts := ⟨w, hwW⟩
                  let wΦ : Φ.verts := ⟨w, (Finset.mem_sdiff.mp hwW).1⟩
                  have hL_step : ∀ x : W_verts, x ≠ wW → L_hyb (insert w S) x = L_hyb S x := by
                    intro x hxw
                    have hxv : x.1 ≠ w := fun h ↦ hxw (Subtype.ext h)
                    dsimp only [L_hyb]
                    by_cases hx : x.1 ∈ V_bnd
                    · by_cases hxS : x.1 ∈ S
                      · simp only [hx, hxS, Finset.mem_insert_of_mem hxS, ↓reduceDIte, ↓reduceIte]
                      · have hxnot : x.1 ∉ insert w S := fun h ↦
                          hxS ((Finset.mem_insert.mp h).resolve_left hxv)
                        simp only [hx, hxS, hxnot, ↓reduceDIte, ↓reduceIte]
                    · simp only [hx, ↓reduceDIte]
                  have hneIns : (properListColorings GW (L_hyb (insert w S))).Nonempty := by
                    obtain ⟨ξ, hξ⟩ := hneS
                    have hξp := mem_properListColorings.mp hξ
                    let forb : Finset (Fin q) :=
                      insert (τ (u_of w hwV)) ((GW.neighborFinset wW).image ξ)
                    have hforb_card : forb.card ≤ GW.degree wW + 1 := by
                      calc forb.card ≤ ((GW.neighborFinset wW).image ξ).card + 1 :=
                            Finset.card_insert_le _ _
                        _ ≤ (GW.neighborFinset wW).card + 1 := by gcongr; exact Finset.card_image_le
                        _ = GW.degree wW + 1 := rfl
                    have hslack_w := Φ.slack wΦ
                    dsimp only [wΦ] at hslack_w
                    have hdeg_w : G.degree w ≤ D :=
                      (hVbnd_props w hwV).choose_spec.choose_spec.2.2.2.1
                    have hdeg_split :
                        (G.induce (Φ.verts : Set V)).degree wΦ ≥ GW.degree wW + 1 := by
                      rw [degree_induce_eq_card_neighborFinset_inter G Φ.verts wΦ,
                        degree_induce_eq_card_neighborFinset_inter G W_verts wW]
                      have hsub' : insert (u_of w hwV).1.1 (G.neighborFinset w ∩ W_verts) ⊆
                          G.neighborFinset w ∩ Φ.verts := fun y hy ↦ by
                        rcases Finset.mem_insert.mp hy with rfl | hy'
                        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
                            (hu_of_adj w hwV).symm, (u_of w hwV).1.2⟩
                        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy').1,
                            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy').2).1⟩
                      have hnot_in : (u_of w hwV).1.1 ∉ G.neighborFinset w ∩ W_verts := fun h ↦
                        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2
                          (Finset.mem_filter.mp (u_of w hwV).2).2
                      have hc := Finset.card_le_card hsub'
                      rwa [Finset.card_insert_of_notMem hnot_in] at hc
                    have havail_pos : 0 < (Φ.lists wΦ \ forb).card := by
                      have hs := Finset.card_sdiff_add_card_inter (Φ.lists wΦ) forb
                      have hi := Finset.card_le_card (Finset.inter_subset_right
                        (s₁ := Φ.lists wΦ) (s₂ := forb))
                      dsimp only [wΦ] at hs hi hdeg_split ⊢; omega
                    obtain ⟨c, hc⟩ := Finset.card_pos.mp havail_pos
                    obtain ⟨hcL, hcNot⟩ := Finset.mem_sdiff.mp hc
                    refine ⟨Function.update ξ wW c,
                      mem_properListColorings.mpr ⟨fun x ↦ ?_, fun x y hadj ↦ ?_⟩⟩
                    · by_cases hxw : x = wW
                      · subst hxw
                        simp only [Function.update_self, L_hyb, wW, hwV, Finset.mem_insert_self,
                          ↓reduceDIte, ↓reduceIte]
                        exact Finset.mem_sdiff.mpr ⟨hcL, Finset.notMem_singleton.mpr
                          fun h ↦ hcNot (h ▸ Finset.mem_insert_self _ _)⟩
                      · rw [Function.update_of_ne hxw, hL_step x hxw]; exact hξp.1 x
                    · by_cases hxw : x = wW
                      · subst hxw
                        have hyw : y ≠ wW := hadj.ne'
                        rw [Function.update_self, Function.update_of_ne hyw]
                        intro heq
                        exact hcNot (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                          ⟨y, (GW.mem_neighborFinset wW y).mpr hadj, heq.symm⟩))
                      · by_cases hyw : y = wW
                        · subst hyw
                          rw [Function.update_self, Function.update_of_ne hxw]
                          intro heq
                          exact hcNot (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                            ⟨x, (GW.mem_neighborFinset wW x).mpr hadj.symm, heq⟩))
                        · rw [Function.update_of_ne hxw, Function.update_of_ne hyw]
                          exact hξp.2 x y hadj
                  -- Build `Φ_hat` on `W_verts` restoring `Φ.lists wΦ` at `wW`
                  let L_hat : W_verts → Finset (Fin q) := fun x ↦
                    if x = wW then Φ.lists wΦ else L_hyb S x
                  have hsub_hat : ∀ x, L_hyb S x ⊆ L_hat x := fun x ↦ by
                    dsimp only [L_hat]; split_ifs with hxw
                    · subst hxw
                      simp only [L_hyb, wW, wΦ, hwV, hwS, ↓reduceDIte, ↓reduceIte]
                      exact Finset.sdiff_subset
                    · exact Finset.Subset.rfl
                  let Φ_hat : FeasibleListInstance G q :=
                    { verts := W_verts
                      lists := L_hat
                      nonempty := by
                        obtain ⟨ξ, hξ⟩ := hneS
                        exact ⟨ξ, mem_properListColorings.mpr
                          ⟨fun x ↦ hsub_hat x ((mem_properListColorings.mp hξ).1 x),
                            (mem_properListColorings.mp hξ).2⟩⟩
                      slack := fun x ↦ by
                        have hle := Finset.card_le_card (hsub_hat x)
                        have hs := hslack_hyb S x
                        dsimp only [GW] at hs
                        omega }
                  have hstep := wassersteinOne_remove_single_color_le Φ_hat wW (σ (u_of w hwV))
                    (τ (u_of w hwV)) (L₁ := L_hyb S) (L₂ := L_hyb (insert w S))
                    (fun x ↦ by
                      by_cases hxw : x = wW
                      · subst hxw
                        simp only [Φ_hat, L_hat, L_hyb, wW, wΦ, hwV, hwS, ↓reduceDIte, ↓reduceIte]
                      · simp only [Φ_hat, L_hat, hxw, ↓reduceIte])
                    (fun x ↦ by
                      by_cases hxw : x = wW
                      · subst hxw
                        simp only [Φ_hat, L_hat, L_hyb, wW, wΦ, hwV, Finset.mem_insert_self,
                          ↓reduceDIte, ↓reduceIte]
                      · simp only [Φ_hat, L_hat, hxw, ↓reduceIte]; exact hL_step x hxw)
                    hneS hneIns
                  have hcard_lt : Φ_hat.verts.card < n := by
                    rw [← hcard]; exact Finset.card_lt_card
                      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦
                        (Finset.mem_sdiff.mp (heq.ge v.2)).2 hvU⟩)
                  have hwJ : w ∈ J := (hVbnd_props w hwV).choose
                  have hih_w := ih Φ_hat.verts.card hcard_lt Φ_hat rfl wW hwJ
                  have hmsg_eq : treeMessage
                      (isTree_induce_treeActiveComp hT (mem_activeNodes.mpr ⟨⟨w, hwJ⟩, wW.2, rfl⟩))
                      (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ
                      ⟨contractNode G J ⟨w, hwJ⟩,
                        self_mem_treeActiveComp (mem_activeNodes.mpr ⟨⟨w, hwJ⟩, wW.2, rfl⟩)⟩ =
                      treeMessageSub hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ rC
                        (ω_of w hwV) := by
                    obtain ⟨_, heq_sub⟩ := treeMessage_treeActiveComp_sdiff_eq_sub hT isGood cost
                      ρ hωvM hgv (ω_of w hwV) (hω_mem_bnd w hwV)
                    let e_id : (contractedTree G J).induce
                        (treeActiveComp hT (activeNodes G J Φ_hat.verts)
                          (contractNode G J ⟨w, hwJ⟩) : Set _) ≃g
                        (contractedTree G J).induce
                        (treeActiveComp hT (M \ B) (ω_of w hwV).1 : Set _) :=
                      { toEquiv :=
                          { toFun := fun x ↦ ⟨x.1, hM_W ▸ x.2⟩
                            invFun := fun y ↦ ⟨y.1, hM_W.symm ▸ y.2⟩
                            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
                        map_rel_iff' := Iff.rfl }
                    rw [← heq_sub]
                    exact treeMessage_congr_iso _ _ e_id
                      (fun u ↦ isGood u.1) (fun u ↦ isGood u.1) (fun _ ↦ rfl)
                      (fun u ↦ cost u.1) (fun u ↦ cost u.1) (fun _ ↦ rfl) ρ _
                  have htri := wassersteinOne_triangle
                    (isProbDist_uniformListColoringDist GW (L_hyb ∅) (hL_empty.symm ▸ hneσ))
                    (isProbDist_uniformListColoringDist GW (L_hyb S) hneS)
                    (isProbDist_uniformListColoringDist GW (L_hyb (insert w S)) hneIns)
                  have hsum_ins : ∑ x ∈ (insert w S).attach,
                      treeMessageSub hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ rC
                        (ω_of x.1 (hSub x.2)) =
                      treeMessageSub hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ rC (ω_of w hwV) +
                      ∑ x ∈ S.attach, treeMessageSub hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) ρ rC
                        (ω_of x.1 (hSSub x.2)) := by
                    rw [Finset.attach_insert, Finset.sum_insert (by simp [hwS])]
                    congr 1
                    exact Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
                  exact ⟨hneIns, by rw [hsum_ins]; linarith⟩
              have hfull := (hhyb V_bnd Finset.Subset.rfl).2
              rwa [hL_empty, hL_full] at hfull
          refine le_trans hmix (le_of_eq ?_)
          rw [← Finset.sum_mul, Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, hp₂.sum_eq_one, mul_one]
          rw [hp₁.sum_eq_one, one_mul]
      · -- Second interior case: `v ∉ Σ` and `node(v)` is good
        have hTreeBall := isTree_closedBall_of_contractIsGood G J hJ badVerts hvBnd hgv
        have hDisj := disjoint_closedBall_badVerts_of_contractIsGood G J badVerts hJ.1 hvBnd hgv
        have hdeg : ∀ x ∈ closedBall G v.1 r, G.degree x ≤ D := fun x hx ↦
          not_lt.mp fun hlt ↦ Finset.disjoint_left.mp hDisj hx (hbad x hlt)
        have hrec := wasserstein_distance_recursive_bound hη₀ hη₁ hd hq Φ v hTreeBall hdeg
        dsimp only at hrec
        have hchild_le : sSup {r₀ : ℝ | ∃ (P : Finset Φ.verts)
            (hP : P ⊆ sphereFinset (G.induce (Φ.verts : Set V)) v R)
            (σ : P → Fin q) (_ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists P σ)
            (a : Fin q) (ha : IsFeasibleColor (G.induce (Φ.verts : Set V)) Φ.lists P σ v a)
            (u : Φ.verts) (hu : u ∈ sphereFinset (G.induce (Φ.verts : Set V)) v R \ P),
            let hvP : v ∉ P := fun h ↦
              notMem_sphereFinset_self (G.induce (Φ.verts : Set V)) v
                (by linarith [four_le_localScaleR η d]) (hP h)
            let Φ' := pinSubInstance Φ (insert v P) (insertPin P σ v a)
              (isFeasiblePinning_insertPin_of_isFeasibleColor hvP ha)
            let hu' : u.1 ∈ Φ'.verts := (mem_pinSubInstance_verts_iff _ _ _ _).mpr (by
              simp only [Finset.mem_insert, not_or]
              exact ⟨fun heq ↦ notMem_sphereFinset_self (G.induce (Φ.verts : Set V)) v
                (by linarith [four_le_localScaleR η d]) (heq ▸ (Finset.mem_sdiff.mp hu).1),
                (Finset.mem_sdiff.mp hu).2⟩)
            r₀ = colorWDist G Φ' ⟨u.1, hu'⟩} ≤
            (R : ℝ) * ρ ^ (-(R : ℝ)) * msg := by
          refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg R)
            (Real.rpow_nonneg hρ₀.le _)) hmsg_nn)
          rintro _ ⟨P, hP, σ, hσ, a, ha, u, hu, rfl⟩
          let GΦ := G.induce (Φ.verts : Set V)
          have hvP : v ∉ P := fun h ↦ notMem_sphereFinset_self GΦ v (by omega) (hP h)
          let Φ' := pinSubInstance Φ (insert v P) (insertPin P σ v a)
            (isFeasiblePinning_insertPin_of_isFeasibleColor hvP ha)
          have huS : u ∈ sphereFinset GΦ v R := (Finset.mem_sdiff.mp hu).1
          have hed : GΦ.edist v u = (R : ℕ∞) := (Finset.mem_filter.mp huS).2
          have hreach : GΦ.Reachable v u :=
            GΦ.edist_ne_top_iff_reachable.mp (by rw [hed]; exact ENat.natCast_ne_top R)
          have hdist_vu : GΦ.dist v u = R := by rw [SimpleGraph.dist, hed]; simp
          obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
          rw [hdist_vu] at hp
          have hpJ : ∀ z ∈ p.support, z.1 ∈ J := fun z hz ↦ by
            have hz_ball : z.1 ∈ closedBall G v.1 r := by
              let pz := (p.takeUntil z hz).map (Embedding.induce (Φ.verts : Set V)).toHom
              refine mem_closedBall.mpr ⟨⟨pz⟩, (SimpleGraph.dist_le pz).trans ?_⟩
              rw [Walk.length_map]
              exact ((Walk.length_takeUntil_le_length p hz).trans hp.le).trans (by omega)
            exact (closedBall_good_verts_properties G J badVerts hJ.1 hvBnd hgv hz_ball).1
          have huJ : u.1 ∈ J := hpJ u p.end_mem_support
          obtain ⟨qT, hqlen, hqsupp⟩ := walk_contractedTree_active p hpJ
          let ωu := contractNode G J ⟨u.1, huJ⟩
          have hωuC : ωu ∈ C := mem_treeActiveComp.mpr fun z hz ↦
            hqsupp z (qT.support_toPath_subset_support ((treePath_unique hT qT.toPath.2) ▸ hz))
          have hdist_T : (contractedTree G J).dist ωv ωu ≤ R :=
            (SimpleGraph.dist_le qT).trans (hqlen.trans hp.le)
          have hvNotΦ' : v.1 ∉ Φ'.verts := fun h ↦
            ((mem_pinSubInstance_verts_iff _ _ _ _).mp h) (Finset.mem_insert_self v P)
          have hΦ'_sub : Φ'.verts ⊆ Φ.verts := Finset.sdiff_subset
          have hcard_lt : Φ'.verts.card < n := by
            rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hΦ'_sub, fun heq ↦ hvNotΦ' (heq.ge v.2)⟩)
          have hM'_sub : activeNodes G J Φ'.verts ⊆ M := fun _ hω ↦ by
            obtain ⟨x, hx, rfl⟩ := mem_activeNodes.mp hω
            exact mem_activeNodes.mpr ⟨x, hΦ'_sub hx, rfl⟩
          have hωvNotM' : ωv ∉ activeNodes G J Φ'.verts := fun h ↦ by
            obtain ⟨x, hxΦ', hxω⟩ := mem_activeNodes.mp h
            have hxv : x = vJ := contractNode_injOn_notMem hxω
              ((isCycleNode_eq_false_iff G J ωv).mp
                (isCycleNode_eq_false_of_contractIsGood hgv) x hxω)
            exact hvNotΦ' ((congrArg Subtype.val hxv : x.1 = v.1) ▸ hxΦ')
          have hu' : u.1 ∈ Φ'.verts := (mem_pinSubInstance_verts_iff _ _ _ _).mpr (by
            simp only [Finset.mem_insert, not_or]
            exact ⟨fun heq ↦ notMem_sphereFinset_self GΦ v (by omega) (heq ▸ huS),
              (Finset.mem_sdiff.mp hu).2⟩)
          have hωuM' : ωu ∈ activeNodes G J Φ'.verts := mem_activeNodes.mpr ⟨⟨u.1, huJ⟩, hu', rfl⟩
          have hih_u := ih Φ'.verts.card hcard_lt Φ' rfl ⟨u.1, hu'⟩ huJ
          have hrr := treeMessage_treeActiveComp_le_reroot hT hM'_sub hωvM hωvNotM' hωuM' hωuC
            isGood cost hρ₀ hρ₁.le hcost_nn
          have hpow_le : (((contractedTree G J).dist ωv ωu : ℝ) *
              ρ⁻¹ ^ ((contractedTree G J).dist ωv ωu)) ≤ (R : ℝ) * ρ ^ (-(R : ℝ)) := by
            rw [Real.rpow_neg hρ₀.le, Real.rpow_natCast, ← inv_pow]
            exact mul_le_mul (by exact_mod_cast hdist_T)
              (pow_le_pow_right₀ ((one_le_inv₀ hρ₀).mpr hρ₁.le) hdist_T)
              (by positivity) (Nat.cast_nonneg R)
          exact hih_u.trans (hrr.trans (mul_le_mul_of_nonneg_right hpow_le hmsg_nn))
        have hdecay := local_decay_parameter_le hη₀ hη₁ hd
        have hcoeff : Real.exp (-localKappa η * (R : ℝ)) * harmonicReal (D ^ R) *
            ((R : ℝ) * ρ ^ (-(R : ℝ))) ≤ (1 / 4 : ℝ) := by
          dsimp only [D, R, ρ] at hdecay ⊢; linarith
        have hA_le : (D : ℝ) ^ R + 1 ≤ (1 / 2 : ℝ) * msg := by
          have hc := cost_le_treeMessage hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) hρ₀.le
            (fun u ↦ hcost_nn u.1) rC
          dsimp only [cost, rC, ωv] at hc
          rw [contractCost_of_not_isCycleNode_notMem_boundary
            (isCycleNode_eq_false_of_contractIsGood hgv) hvBnd] at hc
          dsimp only [A] at hc; linarith
        have hterm2 : Real.exp (-localKappa η * (R : ℝ)) * harmonicReal (D ^ R) *
            ((R : ℝ) * ρ ^ (-(R : ℝ)) * msg) ≤ (1 / 4 : ℝ) * msg := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff hmsg_nn
        have hrec' := hrec.trans (add_le_add_right (mul_le_mul_of_nonneg_left hchild_le
          (mul_nonneg (Real.exp_pos _).le (harmonicReal_nonneg _))) _)
        linarith

/-- Coupling independence by local marked tree messages (`lem:CI-by-local-message`), stated for
any finite simple graph `G` and any vertex subset `badVerts` containing all vertices of degree
strictly exceeding `erCutoffD η d`. -/
theorem local_ci_by_local_message_of_badVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {η d α : ℝ} {q : ℕ} (hη₀ : 0 < η) (hη₁ : η < 1) (hd : localThresholdD η ≤ d)
    (hq : (1 + η) * d ≤ (q : ℝ)) (hα : localRho η ≤ α)
    (badVerts : Finset V) (hbad : ∀ x : V, erCutoffD η d < G.degree x → x ∈ badVerts)
    {J : Finset V} (hJ : IsTreeOrUnicyclic (G.induce (J : Set V)))
    (Φ : FeasibleListInstance G q) (v : Φ.verts) (hvJ : v.1 ∈ J) :
    colorWDist G Φ v ≤
      treeMessage (isTree_contractedTree G J hJ)
        (contractIsGood G J badVerts (localScaler η d))
        (contractCost G J (localScaler η d) (localScaleR η d)
          (2 * ((erCutoffD η d : ℝ) ^ localScaleR η d + 1)) (graphWDist G q))
        α (contractNode G J ⟨v.1, hvJ⟩) := by
  let hT := isTree_contractedTree G J hJ
  let isGood := contractIsGood G J badVerts (localScaler η d)
  let cost := contractCost G J (localScaler η d) (localScaleR η d)
    (2 * ((erCutoffD η d : ℝ) ^ localScaleR η d + 1)) (graphWDist G q)
  have hρ₀ : 0 < localRho η := localRho_pos η
  have hcost_nn : ∀ ω, 0 ≤ cost ω := contractCost_nonneg (by positivity) (graphWDist_nonneg G q)
  have hstrong := local_ci_strong_of_badVerts hη₀ hη₁ hd hq badVerts hbad hJ
    Φ.verts.card Φ rfl v hvJ
  have hsub := treeMessage_mono_subtree hT
    (self_mem_treeActiveComp (mem_activeNodes.mpr ⟨⟨v.1, hvJ⟩, v.2, rfl⟩))
    (isTree_induce_treeActiveComp hT (mem_activeNodes.mpr ⟨⟨v.1, hvJ⟩, v.2, rfl⟩))
    isGood cost hρ₀.le hcost_nn
  exact hstrong.trans (hsub.trans
    (treeMessage_mono_alpha hT isGood cost hα (hρ₀.le.trans hα) (contractNode G J ⟨v.1, hvJ⟩)))

/-- Coupling independence by local marked tree messages (`lem:CI-by-local-message`) on
`SimpleGraph (Fin n)` with high-degree vertices `highDegVerts G (erCutoffD η d)`. -/
theorem local_ci_by_local_message {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {η d α : ℝ} {q : ℕ} (hη₀ : 0 < η) (hη₁ : η < 1) (hd : localThresholdD η ≤ d)
    (hq : (1 + η) * d ≤ (q : ℝ)) (hα : localRho η ≤ α)
    {J : Finset (Fin n)} (hJ : IsTreeOrUnicyclic (G.induce (J : Set (Fin n))))
    (Φ : FeasibleListInstance G q) (v : Φ.verts) (hvJ : v.1 ∈ J) :
    colorWDist G Φ v ≤
      treeMessage (isTree_contractedTree G J hJ)
        (contractIsGood G J (highDegVerts G (erCutoffD η d)) (localScaler η d))
        (contractCost G J (localScaler η d) (localScaleR η d)
          (2 * ((erCutoffD η d : ℝ) ^ localScaleR η d + 1)) (graphWDist G q))
        α (contractNode G J ⟨v.1, hvJ⟩) :=
  local_ci_by_local_message_of_badVerts hη₀ hη₁ hd hq hα (highDegVerts G (erCutoffD η d))
    (fun _ hlt ↦ mem_highDegVerts_degree.mpr hlt) hJ Φ v hvJ

end LocalCIMain

end Papers.arxiv_2610_25391
