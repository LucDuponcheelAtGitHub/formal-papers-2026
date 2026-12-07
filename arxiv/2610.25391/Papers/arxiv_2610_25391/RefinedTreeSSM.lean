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

public import Papers.arxiv_2610_25391.ColoringCore
public import Papers.arxiv_2610_25391.LocalTID
public import Papers.arxiv_2610_25391.TreePaths
public import Papers.arxiv_2610_25391.TreeSSMTID

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refined `q`-Independent Tree Strong Spatial Mixing

Refined `q`-independent tree strong spatial mixing (`tree_refined_ssm`) removing the `√q`
pre-factor via root-neighborhood deletion (`arXiv:2610.25391v2`).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.pinExtensions_congr`,
  `Papers.arxiv_2610_25391.listColoringMarginal_congr`,
  `Papers.arxiv_2610_25391.isFeasiblePinning_iff_nonempty_pinExtensions`.
* `Papers.arxiv_2610_25391.tree_refined_ssm`.

## Source correspondence

`section/coupling-independence.tex`, lines 171–215
(proof of `\label{cor:local-TID-on-tree}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

section RefinedTreeSSM

private lemma mem_subtreeVerts_iff_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r w x : V) : x ∈ subtreeVerts T r w ↔ T.dist r x = T.dist r w + T.dist w x := by
  rw [subtreeVerts_def]
  exact ⟨fun ⟨p, hp, hwp⟩ ↦ (mem_treePath_iff_dist hT r w x).mp (treePath_unique hT hp ▸ hwp),
    fun h ↦ ⟨treePath hT r x, treePath_isPath hT r x, (mem_treePath_iff_dist hT r w x).mpr h⟩⟩

private lemma subtreeVerts_dist_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r w : V}
    (hadj : T.Adj r w) (z : subtreeVerts T r w) :
    T.dist r z.1 = 1 + (T.induce (subtreeVerts T r w)).dist
      ⟨w, mem_subtreeVerts_self hT r w⟩ z := by
  have hTw := subtreeVerts_isTree (T := T) (r := r) (x := w) hT
  have hed := subtreeVerts_branch_edist hT hadj z.2
  rw [edist_eq_length_of_isPath hT (treePath_isPath hT r z.1), length_treePath,
    edist_eq_length_of_isPath hTw (treePath_isPath hTw _ z), length_treePath] at hed
  exact Nat.cast_injective (R := ℕ∞) (by simpa only [Nat.cast_add, Nat.cast_one] using hed)

private lemma tree_sphere_marg_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q : ℕ}
    (L : V → Finset (Fin q)) (r : V) (n : ℕ) (c : Fin q)
    {S : Finset V} (hmem_S : ∀ x : V, x ∈ S ↔ T.dist r x = n + 2)
    {B : Set V} [DecidablePred (· ∈ B)] (hB : ∀ x, x ∈ B ↔ T.dist r x < n + 2)
    (hrB : r ∈ B) (π : S → Fin q) (hπ : IsFeasiblePinning T L S π) :
    listColoringMarginal T L S π r c =
      unpinnedMarginal (T.induce B) (fun x ↦ effectiveList T L S π x.1) ⟨r, hrB⟩ c := by
  have hrS : r ∉ S := by rw [hmem_S]; simp
  rw [listColoringMarginal_eq_induce hπ hrS c]
  let H := T.induce {x : V | x ∉ S}
  let B' : Set {x : V | x ∉ S} := {x | x.1 ∈ B}
  obtain ⟨f, hf, hfp⟩ := hπ
  have hNeH : (properListColorings H (fun x ↦ effectiveList T L S π x.1)).Nonempty :=
    ⟨_, restrict_mem_effectiveList hf hfp⟩
  have hclosed : ∀ x ∈ B', ∀ y, H.Adj x y → y ∈ B' := fun x hx y hxy ↦ by
    have htri : T.dist r y.1 ≤ T.dist r x.1 + T.dist x.1 y.1 := hT.connected.dist_triangle
    have hadj : T.dist x.1 y.1 = 1 := dist_eq_one_iff_adj.mpr hxy
    have hx' := (hB x.1).mp hx
    have hyS : T.dist r y.1 ≠ n + 2 := fun h ↦ y.2 ((hmem_S y.1).mpr h)
    exact (hB y.1).mpr (by omega)
  rw [unpinnedMarginal_component_eq hNeH B' hclosed hrB c]
  let e : H.induce B' ≃g T.induce B :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, fun h ↦ by have := (hB x.1).mp x.2; rw [hmem_S] at h; omega⟩, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  convert unpinnedMarginal_iso e (fun x ↦ effectiveList T L S π x.1) ⟨⟨r, hrS⟩, hrB⟩ c

private lemma tree_ball_deg_add {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (r : V) (n : ℕ)
    {S : Finset V} (hmem_S : ∀ x : V, x ∈ S ↔ T.dist r x = n + 2)
    {B : Set V} [DecidablePred (· ∈ B)] (hB : ∀ x, x ∈ B ↔ T.dist r x < n + 2) (x : B) :
    (T.induce B).degree x + (T.neighborFinset x.1 ∩ S).card ≤ T.degree x.1 := by
  classical
  let s₁ := ((T.induce B).neighborFinset x).map ⟨Subtype.val, Subtype.coe_injective⟩
  have hdisj : Disjoint s₁ (T.neighborFinset x.1 ∩ S) := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
    rcases Finset.mem_map.mp h1 with ⟨⟨y, hyB⟩, _, rfl⟩
    have hyS := (hmem_S y).mp (Finset.mem_inter.mp h2).2
    have hyB' := (hB y).mp hyB; omega
  have hsub : s₁ ∪ (T.neighborFinset x.1 ∩ S) ⊆ T.neighborFinset x.1 :=
    Finset.union_subset (fun z hz ↦ by
      rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
      exact (T.mem_neighborFinset _ _).mpr (((T.induce B).mem_neighborFinset x y).mp hy))
      Finset.inter_subset_left
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hc

private lemma subtreeVerts_sphere_mem {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {m : ℕ}
    (hmem_S : ∀ x : V, x ∈ sphereFinset T r (m + 3) ↔ T.dist r x = m + 3)
    {w : V} (hadj : T.Adj r w) [DecidablePred (· ∈ subtreeVerts T r w)]
    {z : subtreeVerts T r w}
    (hz : z ∈ sphereFinset (T.induce (subtreeVerts T r w))
      ⟨w, mem_subtreeVerts_self hT r w⟩ (m + 2)) :
    z.1 ∈ sphereFinset T r (m + 3) := by
  refine (hmem_S z.1).mpr ?_
  have hTw := subtreeVerts_isTree (T := T) (r := r) (x := w) hT
  have hz_ed : (T.induce (subtreeVerts T r w)).edist ⟨w, mem_subtreeVerts_self hT r w⟩ z =
      ((m + 2 : ℕ) : ℕ∞) := mem_sphereFinset_iff.mp hz
  rw [edist_eq_length_of_isPath hTw (treePath_isPath hTw _ z), length_treePath] at hz_ed
  have h2 : (T.induce (subtreeVerts T r w)).dist ⟨w, mem_subtreeVerts_self hT r w⟩ z = m + 2 :=
    Nat.cast_injective (R := ℕ∞) hz_ed
  rw [subtreeVerts_dist_eq hT hadj z, h2]; omega

private lemma tree_child_branch_marginal_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q : ℕ}
    (L : V → Finset (Fin q)) (r : V) {m : ℕ}
    (hmem_S : ∀ x : V, x ∈ sphereFinset T r (m + 3) ↔ T.dist r x = m + 3)
    {B : Set V} [DecidablePred (· ∈ B)] (hB : ∀ x, x ∈ B ↔ T.dist r x < m + 3)
    (hrB : r ∈ B) (π : sphereFinset T r (m + 3) → Fin q)
    (hπ : IsFeasiblePinning T L (sphereFinset T r (m + 3)) π)
    {w : B} (hw : w ∈ (T.induce B).neighborFinset ⟨r, hrB⟩) (a : Fin q)
    [DecidablePred (· ∈ subtreeVerts T r w.1)]
    [DecidablePred (· ∈ subtreeVerts (T.induce B) ⟨r, hrB⟩ w)] :
    let TB := T.induce B
    let r₀ : B := ⟨r, hrB⟩
    let Lπ : B → Finset (Fin q) := fun x ↦ effectiveList T L (sphereFinset T r (m + 3)) π x.1
    let Tw := T.induce (subtreeVerts T r w.1)
    let w₀ : subtreeVerts T r w.1 := ⟨w.1, mem_subtreeVerts_self hT r w.1⟩
    let Sw := sphereFinset Tw w₀ (m + 2)
    let πw : Sw → Fin q := fun z ↦ π ⟨z.1.1, subtreeVerts_sphere_mem hT r hmem_S
      (SimpleGraph.induce_adj.mp (((T.induce B).mem_neighborFinset ⟨r, hrB⟩ w).mp hw)) z.2⟩
    IsFeasiblePinning Tw (fun x ↦ L x.1) Sw πw ∧
      unpinnedMarginal (TB.induce (subtreeVerts TB r₀ w)) (fun x ↦ Lπ x.1)
        ⟨w, mem_subtreeVerts_self (isTree_induce_of_path_closed hT hrB fun u hu x hx ↦ by
          rw [mem_treePath_iff_dist hT] at hx; have hu' := (hB u).mp hu
          exact (hB x).mpr (by omega)) r₀ w⟩ a =
        listColoringMarginal Tw (fun x ↦ L x.1) Sw πw w₀ a := by
  intro TB r₀ Lπ Tw w₀ Sw πw
  have hadj : T.Adj r w.1 := (TB.mem_neighborFinset r₀ w).mp hw
  have hTw : Tw.IsTree := subtreeVerts_isTree (T := T) (r := r) (x := w.1) hT
  have hTB : TB.IsTree := isTree_induce_of_path_closed hT hrB fun u hu x hx ↦ by
    rw [mem_treePath_iff_dist hT] at hx; have hu' := (hB u).mp hu; exact (hB x).mpr (by omega)
  have hmem_Sw : ∀ x : subtreeVerts T r w.1, x ∈ Sw ↔ Tw.dist w₀ x = m + 2 := fun x ↦ by
    have hed := edist_eq_length_of_isPath hTw (treePath_isPath hTw w₀ x)
    rw [length_treePath] at hed; dsimp only [Sw]; rw [mem_sphereFinset_iff, hed]
    exact ⟨fun h ↦ Nat.cast_injective (R := ℕ∞) h, fun h ↦ congr_arg ((↑) : ℕ → ℕ∞) h⟩
  obtain ⟨f, hf, hfπ⟩ := hπ
  have hπw : IsFeasiblePinning Tw (fun x ↦ L x.1) Sw πw :=
    ⟨fun x ↦ f x.1, ⟨fun x ↦ hf.1 x.1, fun _ _ hxy ↦ hf.2 _ _ hxy⟩, fun z ↦ hfπ ⟨z.1.1, _⟩⟩
  refine ⟨hπw, ?_⟩
  let Bw : Set (subtreeVerts T r w.1) := {z | Tw.dist w₀ z < m + 2}
  rw [tree_sphere_marg_eq hTw (fun x ↦ L x.1) w₀ m a hmem_Sw (B := Bw)
    (fun _ ↦ Iff.rfl) (by simp [Bw]) πw hπw]
  have hBw_dist : ∀ x : subtreeVerts T r w.1, x ∈ Bw ↔ x.1 ∈ B := fun x ↦ by
    change Tw.dist w₀ x < m + 2 ↔ _; dsimp only [Tw, w₀]
    rw [hB x.1, subtreeVerts_dist_eq hT hadj x]; omega
  have hsub_iff : ∀ x : B, x ∈ subtreeVerts TB r₀ w ↔ x.1 ∈ subtreeVerts T r w.1 := fun x ↦ by
    rw [mem_subtreeVerts_iff_dist hTB, mem_subtreeVerts_iff_dist hT,
      induce_dist_eq hT hTB r₀ x, induce_dist_eq hT hTB r₀ w, induce_dist_eq hT hTB w x]
  let e : TB.induce (subtreeVerts TB r₀ w) ≃g Tw.induce Bw :=
    { toFun := fun x ↦ ⟨⟨x.1.1, (hsub_iff x.1).mp x.2⟩, (hBw_dist _).mpr x.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, (hBw_dist x.1).mp x.2⟩,
        (hsub_iff ⟨x.1.1, (hBw_dist x.1).mp x.2⟩).mpr x.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have heff : ∀ x : subtreeVerts TB r₀ w,
      Lπ x.1 = effectiveList Tw (fun y ↦ L y.1) Sw πw (e x).1 := fun x ↦ by
    ext c; simp only [Lπ, mem_effectiveList_iff]; refine and_congr Iff.rfl ⟨fun h z hxz ↦ ?_,
      fun h z hxz ↦ ?_⟩
    · exact h ⟨z.1.1, subtreeVerts_sphere_mem hT r hmem_S hadj z.2⟩ hxz
    · have hz_ne_r : z.1 ≠ r := fun hzr ↦ by
        have hdz := (hmem_S z.1).mp z.2; rw [hzr, SimpleGraph.dist_self] at hdz; omega
      have hz_sub := branch_closed_adj_ne_root hT hadj ((hsub_iff x.1).mp x.2) hxz hz_ne_r
      have hzSw : (⟨z.1, hz_sub⟩ : subtreeVerts T r w.1) ∈ Sw := (hmem_Sw _).mpr (by
        have hdz := (hmem_S z.1).mp z.2
        have h1 := subtreeVerts_dist_eq hT hadj ⟨z.1, hz_sub⟩; dsimp only [Tw, w₀] at h1 ⊢; omega)
      exact h ⟨⟨z.1, hz_sub⟩, hzSw⟩ hxz
  rw [show (fun x : subtreeVerts TB r₀ w ↦ Lπ x.1) =
    (fun x ↦ effectiveList Tw (fun y ↦ L y.1) Sw πw (e x).1) from funext heff]
  exact unpinnedMarginal_iso e (fun x ↦ effectiveList Tw (fun y ↦ L y.1) Sw πw x.1)
    ⟨w, mem_subtreeVerts_self hTB r₀ w⟩ a

private lemma neg_log_one_sub_inv_add_one_le {M : ℕ} (hM : 1 ≤ M) :
    -Real.log (1 - 1 / ((M : ℝ) + 1)) ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hinv : (1 - 1 / ((M : ℝ) + 1))⁻¹ = 1 + 1 / (M : ℝ) := by field_simp [hMpos.ne']; ring
  calc -Real.log (1 - 1 / ((M : ℝ) + 1))
      = Real.log ((1 - 1 / ((M : ℝ) + 1))⁻¹) := (Real.log_inv _).symm
    _ = Real.log (1 + 1 / (M : ℝ)) := by rw [hinv]
    _ ≤ (1 + 1 / (M : ℝ)) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = 1 / (M : ℝ) := by ring

private lemma treeRecStep_log_ratio_le {q : ℕ} {ι : Type*} (L_r : Finset (Fin q))
    (I : Finset ι) (p₁ p₂ : ι → Fin q → ℝ)
    (hW₁ : ∀ a ∈ L_r, 0 < treeRecWeight L_r I p₁ a)
    (hW₂ : ∀ a ∈ L_r, 0 < treeRecWeight L_r I p₂ a)
    (hZ₁ : 0 < treeRecZ L_r I p₁) (hZ₂ : 0 < treeRecZ L_r I p₂)
    {c : Fin q} (hc : c ∈ L_r) {δW : ℝ}
    (hW_bd : ∀ a ∈ L_r, |Real.log (treeRecWeight L_r I p₁ a) -
      Real.log (treeRecWeight L_r I p₂ a)| ≤ δW) :
    |Real.log (treeRecStep L_r I p₁ c / treeRecStep L_r I p₂ c)| ≤ 2 * δW := by
  have hZ_dir : ∀ (q₁ q₂ : ι → Fin q → ℝ),
      (∀ a ∈ L_r, 0 < treeRecWeight L_r I q₁ a) → (∀ a ∈ L_r, 0 < treeRecWeight L_r I q₂ a) →
      0 < treeRecZ L_r I q₁ → 0 < treeRecZ L_r I q₂ →
      (∀ a ∈ L_r, Real.log (treeRecWeight L_r I q₁ a) -
        Real.log (treeRecWeight L_r I q₂ a) ≤ δW) →
      Real.log (treeRecZ L_r I q₁) - Real.log (treeRecZ L_r I q₂) ≤ δW := by
    intro q₁ q₂ h1 h2 hZ1 hZ2 hbd
    have hZ_exp : treeRecZ L_r I q₁ ≤ Real.exp δW * treeRecZ L_r I q₂ := by
      rw [treeRecZ_eq_sum_mem, treeRecZ_eq_sum_mem, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hexp := Real.exp_le_exp.mpr (show Real.log (treeRecWeight L_r I q₁ a) ≤
        δW + Real.log (treeRecWeight L_r I q₂ a) by linarith [hbd a ha])
      rw [Real.exp_add, Real.exp_log (h1 a ha), Real.exp_log (h2 a ha)] at hexp
      simpa only [treeRecWeight_def, ha, ↓reduceIte] using hexp
    rw [← Real.log_div hZ1.ne' hZ2.ne']
    exact (Real.log_le_log (div_pos hZ1 hZ2) ((div_le_iff₀ hZ2).mpr (by linarith))).trans_eq
      (Real.log_exp δW)
  have h21 : ∀ a ∈ L_r, Real.log (treeRecWeight L_r I p₂ a) -
      Real.log (treeRecWeight L_r I p₁ a) ≤ δW := fun a ha ↦ by
    linarith [(abs_le.mp (hW_bd a ha)).1]
  have hZ_bd : |Real.log (treeRecZ L_r I p₁) - Real.log (treeRecZ L_r I p₂)| ≤ δW :=
    abs_le.mpr ⟨by linarith [hZ_dir p₂ p₁ hW₂ hW₁ hZ₂ hZ₁ h21],
      hZ_dir p₁ p₂ hW₁ hW₂ hZ₁ hZ₂ fun a ha ↦ (abs_le.mp (hW_bd a ha)).2⟩
  rw [treeRecStep_def, treeRecStep_def,
    Real.log_div (div_pos (hW₁ c hc) hZ₁).ne' (div_pos (hW₂ c hc) hZ₂).ne',
    Real.log_div (hW₁ c hc).ne' hZ₁.ne', Real.log_div (hW₂ c hc).ne' hZ₂.ne',
    show (Real.log (treeRecWeight L_r I p₁ c) - Real.log (treeRecZ L_r I p₁)) -
      (Real.log (treeRecWeight L_r I p₂ c) - Real.log (treeRecZ L_r I p₂)) =
      (Real.log (treeRecWeight L_r I p₁ c) - Real.log (treeRecWeight L_r I p₂ c)) -
      (Real.log (treeRecZ L_r I p₁) - Real.log (treeRecZ L_r I p₂)) by ring]
  exact (abs_sub _ _).trans ((add_le_add (hW_bd c hc) hZ_bd).trans_eq (by ring))

private lemma treeRecWeight_log_sum {q : ℕ} {ι : Type*} (L_r : Finset (Fin q)) (I : Finset ι)
    (p : ι → Fin q → ℝ) (hp : ∀ w ∈ I, ∀ a, 0 < 1 - p w a) {a : Fin q} (ha : a ∈ L_r) :
    Real.log (treeRecWeight L_r I p a) = ∑ w ∈ I, Real.log (1 - p w a) := by
  rw [treeRecWeight_def]; simp only [ha, ↓reduceIte]
  exact Real.log_prod (fun w hw ↦ (hp w hw a).ne')

/-- Congruence for `pinExtensions` under equivalent boundary sets and values. -/
lemma pinExtensions_congr {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (L : W → Finset (Fin q))
    {Λ₁ Λ₂ : Finset W} (π₁ : Λ₁ → Fin q) (π₂ : Λ₂ → Fin q)
    (h12 : ∀ z : Λ₁, ∃ hz : z.1 ∈ Λ₂, π₁ z = π₂ ⟨z.1, hz⟩)
    (h21 : ∀ z : Λ₂, ∃ hz : z.1 ∈ Λ₁, π₂ z = π₁ ⟨z.1, hz⟩) :
    pinExtensions G L Λ₁ π₁ = pinExtensions G L Λ₂ π₂ := by
  ext f; simp only [pinExtensions_eq_filter, Finset.mem_filter]
  exact and_congr Iff.rfl ⟨fun h z ↦ let ⟨hz, heq⟩ := h21 z; (h ⟨z.1, hz⟩).trans heq.symm,
    fun h z ↦ let ⟨hz, heq⟩ := h12 z; (h ⟨z.1, hz⟩).trans heq.symm⟩

/-- Congruence for `listColoringMarginal` under equivalent pinnings. -/
lemma listColoringMarginal_congr {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (L : W → Finset (Fin q))
    {Λ₁ Λ₂ : Finset W} (π₁ : Λ₁ → Fin q) (π₂ : Λ₂ → Fin q)
    (h12 : ∀ z : Λ₁, ∃ hz : z.1 ∈ Λ₂, π₁ z = π₂ ⟨z.1, hz⟩)
    (h21 : ∀ z : Λ₂, ∃ hz : z.1 ∈ Λ₁, π₂ z = π₁ ⟨z.1, hz⟩) (u : W) :
    listColoringMarginal G L Λ₁ π₁ u = listColoringMarginal G L Λ₂ π₂ u := by
  ext c; rw [listColoringMarginal_eq_div, listColoringMarginal_eq_div,
    pinExtensions_congr G L π₁ π₂ h12 h21]

/-- A pinning is feasible iff `pinExtensions` is nonempty. -/
lemma isFeasiblePinning_iff_nonempty_pinExtensions {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (L : W → Finset (Fin q))
    (Λ : Finset W) (π : Λ → Fin q) :
    IsFeasiblePinning G L Λ π ↔ (pinExtensions G L Λ π).Nonempty := by
  rw [Finset.Nonempty]
  refine ⟨fun ⟨f, hf, hfπ⟩ ↦ ⟨f, ?_⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  · rw [pinExtensions_eq_filter, Finset.mem_filter]
    exact ⟨mem_properListColorings.mpr hf, hfπ⟩
  · rw [pinExtensions_eq_filter, Finset.mem_filter] at hf
    exact ⟨f, mem_properListColorings.mp hf.1, hf.2⟩

private lemma listColoringMarginal_mergePin_empty_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (L : W → Finset (Fin q))
    (S : Finset W) (π : S → Fin q) (hπ : IsFeasiblePinning G L S π)
    (emp : (∅ : Finset W) → Fin q) (π' : ↥(S \ ∅) → Fin q)
    (hπ' : ∀ z : ↥(S \ ∅), π' z = π ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩) (v : W) (a : Fin q) :
    IsFeasiblePinning G L (∅ ∪ (S \ ∅)) (mergePin ∅ (S \ ∅) emp π') ∧
      listColoringMarginal G L (∅ ∪ (S \ ∅)) (mergePin ∅ (S \ ∅) emp π') v a =
        listColoringMarginal G L S π v a := by
  have hpe := pinExtensions_congr G L (mergePin ∅ (S \ ∅) emp π') π
    (fun z ↦ ⟨(Finset.mem_sdiff.mp ((Finset.mem_union.mp z.2).resolve_left
      (Finset.notMem_empty _))).1, (mergePin_apply_not_mem _ _ _ _ z.2
      (Finset.notMem_empty _)).trans (hπ' _)⟩)
    (fun z ↦ by
      have hz := Finset.mem_union_right ∅ (Finset.mem_sdiff.mpr ⟨z.2, Finset.notMem_empty _⟩)
      exact ⟨hz, (hπ' _).symm.trans (mergePin_apply_not_mem _ _ _ _ hz
        (Finset.notMem_empty _)).symm⟩)
  refine ⟨(isFeasiblePinning_iff_nonempty_pinExtensions _ _ _ _).mpr
    (hpe ▸ (isFeasiblePinning_iff_nonempty_pinExtensions _ _ _ _).mp hπ), ?_⟩
  rw [listColoringMarginal_eq_div, listColoringMarginal_eq_div, hpe]

private lemma tree_refined_child_diff_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η d : ℝ} {q D : ℕ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hD_lb : 112 / η ^ 2 ≤ (D : ℝ))
    (hD_ub : (D : ℝ) ≤ (1 + η / 3) * d) (hq : (1 + η) * d ≤ (q : ℝ))
    (L : V → Finset (Fin q)) (hΔ : ∀ x : V, T.degree x ≤ D)
    (hL : ∀ x : V, T.degree x + (q - D) ≤ (L x).card) (hqD1 : 1 ≤ q - D)
    (r : V) (m : ℕ)
    (hmem_S : ∀ x : V, x ∈ sphereFinset T r (m + 3) ↔ T.dist r x = m + 3)
    {B : Set V} [DecidablePred (· ∈ B)] (hB : ∀ x, x ∈ B ↔ T.dist r x < m + 3)
    (hrB : r ∈ B) (hTB : (T.induce B).IsTree)
    (hslack_TB : ∀ (π : sphereFinset T r (m + 3) → Fin q) (x : B),
      (T.induce B).degree x + (q - D) ≤ (effectiveList T L (sphereFinset T r (m + 3)) π x.1).card)
    (σ τ : sphereFinset T r (m + 3) → Fin q)
    (hσ : IsFeasiblePinning T L (sphereFinset T r (m + 3)) σ)
    (hτ : IsFeasiblePinning T L (sphereFinset T r (m + 3)) τ)
    {w : B} (hw : w ∈ (T.induce B).neighborFinset ⟨r, hrB⟩) (a : Fin q)
    [DecidablePred (· ∈ subtreeVerts (T.induce B) ⟨r, hrB⟩ w)] :
    let TB := T.induce B
    let r₀ : B := ⟨r, hrB⟩
    let S := sphereFinset T r (m + 3)
    let pσ := unpinnedMarginal (TB.induce (subtreeVerts TB r₀ w))
      (fun x ↦ effectiveList T L S σ x.1.1) ⟨w, mem_subtreeVerts_self hTB r₀ w⟩ a
    let pτ := unpinnedMarginal (TB.induce (subtreeVerts TB r₀ w))
      (fun x ↦ effectiveList T L S τ x.1.1) ⟨w, mem_subtreeVerts_self hTB r₀ w⟩ a
    |pσ - pτ| ≤ (1 / (((q - D : ℕ) : ℝ) + 1)) *
      (localConstB η * Real.sqrt q * (Real.exp (-η / 16)) ^ (m + 2)) := by
  classical
  intro TB r₀ S pσ pτ
  let Tw := T.induce (subtreeVerts T r w.1)
  let w₀ : subtreeVerts T r w.1 := ⟨w.1, mem_subtreeVerts_self hT r w.1⟩
  have hTw : Tw.IsTree := subtreeVerts_isTree (T := T) (r := r) (x := w.1) hT
  have hΔw : ∀ x : subtreeVerts T r w.1, Tw.degree x ≤ D := fun x ↦
    (degree_induce_le _ x).trans (hΔ x.1)
  have hLw : ∀ x : subtreeVerts T r w.1, Tw.degree x + (q - D) ≤ (L x.1).card := fun x ↦
    (Nat.add_le_add_right (degree_induce_le _ x) (q - D)).trans (hL x.1)
  have hpτ_le : pτ ≤ 1 / (((q - D : ℕ) : ℝ) + 1) :=
    tree_nonroot_marginal_le hTB (fun x ↦ effectiveList T L S τ x.1) r₀ hqD1
      (fun x _ ↦ hslack_TB τ x) hw a
  obtain ⟨hπσ, hmargσ_w⟩ := tree_child_branch_marginal_eq hT L r hmem_S hB hrB σ hσ hw a
  obtain ⟨hπτ, hmargτ_w⟩ := tree_child_branch_marginal_eq hT L r hmem_S hB hrB τ hτ hw a
  change pσ = _ at hmargσ_w; change pτ = _ at hmargτ_w
  by_cases haL : a ∈ L w.1
  · have hweak := (tree_weak_ssm_and_tid hTw hη₀ hη₁ hD_lb hD_ub hq (fun x ↦ L x.1) hΔw hLw).1
    obtain ⟨g, hg⟩ := card_properListColorings_nonempty_of_degree_lt Tw (fun x ↦ L x.1)
      fun x ↦ by have := hLw x; omega
    let emp : (∅ : Finset (subtreeVerts T r w.1)) → Fin q :=
      fun x ↦ absurd x.2 (Finset.notMem_empty _)
    have hpi_empty : IsFeasiblePinning Tw (fun x ↦ L x.1) ∅ emp :=
      ⟨g, mem_properListColorings.mp hg, fun x ↦ absurd x.2 (Finset.notMem_empty _)⟩
    obtain ⟨g₀, hg₀, hga⟩ := exists_properListColoring_pin_single_of_degree_lt Tw
      (fun x ↦ L x.1) w₀ haL fun x _ ↦ by have := hLw x; omega
    have ha_feas : IsFeasibleColor Tw (fun x ↦ L x.1) ∅ emp w₀ a :=
      ⟨g₀, mem_properListColorings.mp hg₀, fun x ↦ absurd x.2 (Finset.notMem_empty _), hga⟩
    have hadj : T.Adj r w.1 := (TB.mem_neighborFinset r₀ w).mp hw
    let σw' : ↥(sphereFinset Tw w₀ (m + 2) \ ∅) → Fin q :=
      fun z ↦ σ ⟨z.1.1, subtreeVerts_sphere_mem hT r hmem_S hadj (Finset.mem_sdiff.mp z.2).1⟩
    let τw' : ↥(sphereFinset Tw w₀ (m + 2) \ ∅) → Fin q :=
      fun z ↦ τ ⟨z.1.1, subtreeVerts_sphere_mem hT r hmem_S hadj (Finset.mem_sdiff.mp z.2).1⟩
    obtain ⟨hσ_m, hσ_meq⟩ := listColoringMarginal_mergePin_empty_eq (fun x ↦ L x.1)
      (sphereFinset Tw w₀ (m + 2)) _ hπσ emp σw' (fun _ ↦ rfl) w₀ a
    obtain ⟨hτ_m, hτ_meq⟩ := listColoringMarginal_mergePin_empty_eq (fun x ↦ L x.1)
      (sphereFinset Tw w₀ (m + 2)) _ hπτ emp τw' (fun _ ↦ rfl) w₀ a
    obtain ⟨h1, h2, hbd⟩ := hweak.2 (m + 2) (by omega) ∅ emp hpi_empty w₀
      (Finset.notMem_empty _) a ha_feas σw' τw' hσ_m hτ_m
    dsimp only [Tw] at h2 hbd
    rw [hσ_meq, ← hmargσ_w] at hbd; rw [hτ_meq, ← hmargτ_w] at h2 hbd
    rw [show pσ - pτ = pτ * (pσ / pτ - 1) by field_simp [h2.ne'], abs_mul, abs_of_pos h2]
    exact mul_le_mul hpτ_le hbd (abs_nonneg _) (by positivity)
  · have hp0 : ∀ π : S → Fin q,
        unpinnedMarginal (TB.induce (subtreeVerts TB r₀ w))
          (fun x ↦ effectiveList T L S π x.1.1) ⟨w, mem_subtreeVerts_self hTB r₀ w⟩ a = 0 := by
      intro π; rw [unpinnedMarginal_eq_div]
      have hzero : ((properListColorings (TB.induce (subtreeVerts TB r₀ w))
          (fun x ↦ effectiveList T L S π x.1.1)).filter
          fun g ↦ g ⟨w, mem_subtreeVerts_self hTB r₀ w⟩ = a) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun g hg ha_eq ↦ haL <|
          (mem_effectiveList_iff.mp (ha_eq ▸ (mem_properListColorings.mp hg).1 _)).1
      simp [hzero]
    dsimp only [pσ, pτ]; rw [hp0 σ, hp0 τ, sub_zero, abs_zero]
    have := localConstB_pos hη₀; positivity

private lemma tree_unpinned_refined_ssm {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η d : ℝ} {q D : ℕ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hD_lb : 112 / η ^ 2 ≤ (D : ℝ))
    (hD_ub : (D : ℝ) ≤ (1 + η / 3) * d) (hq : (1 + η) * d ≤ (q : ℝ))
    (L : V → Finset (Fin q)) (hΔ : ∀ x : V, T.degree x ≤ D)
    (hL : ∀ x : V, T.degree x + (q - D) ≤ (L x).card)
    (r : V) {c : Fin q} (hc : c ∈ L r) {k : ℕ} (hk : 2 ≤ k)
    (σ τ : sphereFinset T r k → Fin q)
    (hσ : IsFeasiblePinning T L (sphereFinset T r k) σ)
    (hτ : IsFeasiblePinning T L (sphereFinset T r k) τ) :
    0 < listColoringMarginal T L (sphereFinset T r k) σ r c ∧
    0 < listColoringMarginal T L (sphereFinset T r k) τ r c ∧
    |listColoringMarginal T L (sphereFinset T r k) σ r c /
      listColoringMarginal T L (sphereFinset T r k) τ r c - 1| ≤
      localConstC η D * (Real.exp (-η / 16)) ^ k := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨_, _, _, _, _, _, hqD8, hqD_half, hrat_le⟩ :=
    weak_param_delta_bounds hη₀ hη₁ hD_lb hD_ub hq
  have hqD1 : 1 ≤ q - D := by omega
  have hqD_pos : (0 : ℝ) < ((q - D : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - D)
  have hD_pos : 0 < D := by
    have h112 : (112 : ℝ) < 112 / η ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hη₀)]; nlinarith [sq_nonneg η]
    exact_mod_cast (by linarith : (0 : ℝ) < (D : ℝ))
  let S := sphereFinset T r (n + 2)
  have hmem_S : ∀ x : V, x ∈ S ↔ T.dist r x = n + 2 := fun x ↦ by
    simp only [S, mem_sphereFinset_iff,
      edist_eq_length_of_isPath hT (treePath_isPath hT r x), length_treePath]
    exact ⟨fun h ↦ Nat.cast_injective (R := ℕ∞) h, fun h ↦ congr_arg ((↑) : ℕ → ℕ∞) h⟩
  let B : Set V := {x : V | T.dist r x < n + 2}
  have hrB : r ∈ B := by simp [B]
  let r₀ : B := ⟨r, hrB⟩
  let TB := T.induce B
  have hTB : TB.IsTree := isTree_induce_of_path_closed hT hrB fun u hu x hx ↦ by
    rw [mem_treePath_iff_dist hT] at hx; change T.dist r u < n + 2 at hu
    change T.dist r x < n + 2; omega
  have hdeg_TB_add : ∀ x : B, TB.degree x + (T.neighborFinset x.1 ∩ S).card ≤ T.degree x.1 :=
    fun x ↦ tree_ball_deg_add r n hmem_S (fun _ ↦ Iff.rfl) x
  have hΔ_TB : TB.degree r₀ ≤ D := by have := hdeg_TB_add r₀; have := hΔ r₀.1; omega
  have hslack_TB : ∀ (π : S → Fin q) (x : B),
      TB.degree x + (q - D) ≤ (effectiveList T L S π x.1).card := fun π x ↦ by
    have := hdeg_TB_add x; have := hL x.1
    have := effectiveList_card_add_ge (G := T) (L := L) S π x.1; omega
  have heff_r : ∀ (π : S → Fin q), effectiveList T L S π r₀.1 = L r := fun π ↦ by
    ext a; simp only [mem_effectiveList_iff]
    refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, fun ⟨z, hzS⟩ hadj _ ↦ ?_⟩⟩
    have h1 := dist_eq_one_iff_adj.mpr hadj; have h2 := (hmem_S z).mp hzS
    change T.dist r z = n + 2 at h2; change T.dist r z = 1 at h1; omega
  let Lπ (π : S → Fin q) : B → Finset (Fin q) := fun x ↦ effectiveList T L S π x.1
  let pπ (π : S → Fin q) : B → Fin q → ℝ := fun w a ↦
    unpinnedMarginal (TB.induce (subtreeVerts TB r₀ w)) (fun x ↦ Lπ π x.1)
      ⟨w, mem_subtreeVerts_self hTB r₀ w⟩ a
  let t0 : ℝ := ((q - D : ℕ) : ℝ) / (((q - D : ℕ) : ℝ) + 1)
  have ht0_pos : 0 < t0 := by positivity
  have ht0_eq : 1 - 1 / (((q - D : ℕ) : ℝ) + 1) = t0 := by dsimp only [t0]; field_simp; ring
  have hp_le : ∀ π w, w ∈ TB.neighborFinset r₀ → ∀ a, pπ π w a ≤ 1 / (((q - D : ℕ) : ℝ) + 1) :=
    fun π w hw a ↦ tree_nonroot_marginal_le hTB (Lπ π) r₀ hqD1 (fun x _ ↦ hslack_TB π x) hw a
  have hp0' : ∀ π w a, 0 ≤ pπ π w a := fun _ _ _ ↦ unpinnedMarginal_nonneg _ _ _ _
  have h1p_ge : ∀ π w, w ∈ TB.neighborFinset r₀ → ∀ a, t0 ≤ 1 - pπ π w a := fun π w hw a ↦ by
    linarith [hp_le π w hw a]
  have hW_pos : ∀ π a, a ∈ L r → 0 < treeRecWeight (L r) (TB.neighborFinset r₀) (pπ π) a :=
    fun π a ha ↦ by
      rw [treeRecWeight_def]; simp only [ha, ↓reduceIte]
      exact Finset.prod_pos fun w hw ↦ ht0_pos.trans_le (h1p_ge π w hw a)
  have hZ_pos : ∀ π, 0 < treeRecZ (L r) (TB.neighborFinset r₀) (pπ π) := fun π ↦ by
    rw [treeRecZ_eq_sum_mem]
    exact Finset.sum_pos (fun a _ ↦ Finset.prod_pos fun w hw ↦
      ht0_pos.trans_le (h1p_ge π w hw a)) ⟨c, hc⟩
  have hmarg : ∀ π (hπ : IsFeasiblePinning T L S π) a,
      listColoringMarginal T L S π r a = treeRecStep (L r) (TB.neighborFinset r₀) (pπ π) a :=
    fun π hπ a ↦ by
      have hNe : (properListColorings TB (Lπ π)).Nonempty :=
        card_properListColorings_nonempty_of_degree_lt TB (Lπ π) fun x ↦ by
          have := hslack_TB π x; dsimp only [Lπ]; omega
      rw [tree_sphere_marg_eq hT L r n a hmem_S (B := B) (fun _ ↦ Iff.rfl) hrB π hπ,
        tree_marginal_recursion hTB (Lπ π) hNe r₀ a, show Lπ π r₀ = L r from heff_r π]
  have hσ_pos : 0 < listColoringMarginal T L S σ r c := by
    rw [hmarg σ hσ c, treeRecStep_def]; exact div_pos (hW_pos σ c hc) (hZ_pos σ)
  have hτ_pos : 0 < listColoringMarginal T L S τ r c := by
    rw [hmarg τ hτ c, treeRecStep_def]; exact div_pos (hW_pos τ c hc) (hZ_pos τ)
  refine ⟨hσ_pos, hτ_pos, ?_⟩
  have hcoarse_W : ∀ w ∈ TB.neighborFinset r₀, ∀ a ∈ L r,
      |Real.log (1 - pπ σ w a) - Real.log (1 - pπ τ w a)| ≤ 1 / ((q - D : ℕ) : ℝ) :=
    fun w hw a _ ↦ by
      have hmin1 := Real.log_le_log ht0_pos (h1p_ge σ w hw a)
      have hmin2 := Real.log_le_log ht0_pos (h1p_ge τ w hw a)
      have hmax1 := Real.log_nonpos (ht0_pos.trans_le (h1p_ge σ w hw a)).le
        (by linarith [hp0' σ w a])
      have hmax2 := Real.log_nonpos (ht0_pos.trans_le (h1p_ge τ w hw a)).le
        (by linarith [hp0' τ w a])
      have hneg_le : -Real.log t0 ≤ 1 / ((q - D : ℕ) : ℝ) := by
        rw [← ht0_eq]; exact neg_log_one_sub_inv_add_one_le hqD1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcoarse_log :
      |Real.log (listColoringMarginal T L S σ r c / listColoringMarginal T L S τ r c)| ≤
        6 / η := by
    have h1 := treeRecStep_log_ratio_le (L r) (TB.neighborFinset r₀) (pπ σ) (pπ τ)
      (hW_pos σ) (hW_pos τ) (hZ_pos σ) (hZ_pos τ) hc (δW := (D : ℝ) / ((q - D : ℕ) : ℝ))
      fun a ha ↦ by
        rw [treeRecWeight_log_sum _ _ _ (fun w hw b ↦ ht0_pos.trans_le (h1p_ge σ w hw b)) ha,
          treeRecWeight_log_sum _ _ _ (fun w hw b ↦ ht0_pos.trans_le (h1p_ge τ w hw b)) ha,
          ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hΔ_R : (TB.degree r₀ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hΔ_TB
        calc ∑ w ∈ TB.neighborFinset r₀, |Real.log (1 - pπ σ w a) - Real.log (1 - pπ τ w a)|
            ≤ ∑ _w ∈ TB.neighborFinset r₀, (1 / ((q - D : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun w hw ↦ hcoarse_W w hw a ha
          _ = (TB.degree r₀ : ℝ) * (1 / ((q - D : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
          _ = (TB.degree r₀ : ℝ) / ((q - D : ℕ) : ℝ) := by rw [← div_eq_mul_one_div]
          _ ≤ (D : ℝ) / ((q - D : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hΔ_R hqD_pos.le
    rw [← hmarg σ hσ c, ← hmarg τ hτ c] at h1
    have h2 : 2 * ((D : ℝ) / ((q - D : ℕ) : ℝ)) ≤ 6 / η := by
      rw [mul_div_assoc', div_le_div_iff₀ hqD_pos hη₀]; nlinarith
    exact h1.trans h2
  rcases n with _ | m
  · have hm := (abs_exp_sub_one_le _).trans (mul_le_mul (Real.exp_le_exp.mpr hcoarse_log)
      hcoarse_log (abs_nonneg _) (Real.exp_pos _).le)
    rw [Real.exp_log (div_pos hσ_pos hτ_pos)] at hm
    refine hm.trans ?_; rw [localConstC_def]
    have hD2 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos
      nlinarith
    have hη3_pos : 0 < η ^ (-3 : ℝ) := Real.rpow_pos_of_pos hη₀ _
    have h6_le : 6 / η ≤ 512 * η ^ (-3 : ℝ) := by
      have h1 : η⁻¹ ≤ η ^ (-3 : ℝ) := by
        rw [← Real.rpow_neg_one η]
        exact Real.rpow_le_rpow_of_exponent_ge hη₀ hη₁.le (by norm_num)
      calc 6 / η = 6 * η⁻¹ := by ring
        _ ≤ 6 * η ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 512 * η ^ (-3 : ℝ) := by linarith
    have hexp_le : Real.exp (6 / η) ≤ Real.exp (20 / η) * (Real.exp (-η / 16)) ^ (0 + 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h14 : (2 : ℝ) * (η / 16) ≤ 14 / η := by rw [le_div_iff₀ hη₀]; nlinarith [sq_nonneg η]
      have h20 : (6 : ℝ) / η + 14 / η = 20 / η := by ring
      rw [show (((0 + 2 : ℕ) : ℝ) * (-η / 16)) = -(2 * (η / 16)) by norm_num; ring]
      linarith
    calc Real.exp (6 / η) * (6 / η)
        ≤ (Real.exp (20 / η) * (Real.exp (-η / 16)) ^ (0 + 2)) * (512 * η ^ (-3 : ℝ)) :=
          mul_le_mul hexp_le h6_le (by positivity) (by positivity)
      _ ≤ (Real.exp (20 / η) * (Real.exp (-η / 16)) ^ (0 + 2)) *
            (512 * η ^ (-3 : ℝ) * (D : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by ring
  · let ε : ℝ := (3 * Real.sqrt (D : ℝ) / η) * localConstB η * (Real.exp (-η / 16)) ^ (m + 2)
    have hfine_W : ∀ a ∈ L r,
        |Real.log (treeRecWeight (L r) (TB.neighborFinset r₀) (pπ σ) a) -
          Real.log (treeRecWeight (L r) (TB.neighborFinset r₀) (pπ τ) a)| ≤ ε := fun a ha ↦ by
      rw [treeRecWeight_log_sum _ _ _ (fun w hw b ↦ ht0_pos.trans_le (h1p_ge σ w hw b)) ha,
        treeRecWeight_log_sum _ _ _ (fun w hw b ↦ ht0_pos.trans_le (h1p_ge τ w hw b)) ha,
        ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ w ∈ TB.neighborFinset r₀,
          |Real.log (1 - pπ σ w a) - Real.log (1 - pπ τ w a)| ≤
            (1 / ((q - D : ℕ) : ℝ)) *
              (localConstB η * Real.sqrt q * (Real.exp (-η / 16)) ^ (m + 2)) := fun w hw ↦ by
        have h1 := abs_log_sub_log_le ht0_pos (h1p_ge σ w hw a) (h1p_ge τ w hw a)
        rw [show (1 - pπ σ w a) - (1 - pπ τ w a) = -(pπ σ w a - pπ τ w a) by ring, abs_neg] at h1
        have h2 := tree_refined_child_diff_le hT hη₀ hη₁ hD_lb hD_ub hq L hΔ hL hqD1 r m
          hmem_S (fun _ ↦ Iff.rfl) hrB hTB hslack_TB σ τ hσ hτ hw a
        refine h1.trans ((div_le_div_of_nonneg_right h2 ht0_pos.le).trans_eq ?_)
        dsimp only [t0]; field_simp
      have hcoeff : 0 ≤ localConstB η * (Real.exp (-η / 16)) ^ (m + 2) := by
        have := localConstB_pos hη₀; positivity
      have hrat1 : (TB.degree r₀ : ℝ) * Real.sqrt q / ((q - D : ℕ) : ℝ) ≤
          (D : ℝ) * Real.sqrt q / ((q - D : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ_TB)
          (Real.sqrt_nonneg _)) hqD_pos.le
      calc ∑ w ∈ TB.neighborFinset r₀, |Real.log (1 - pπ σ w a) - Real.log (1 - pπ τ w a)|
          ≤ ∑ _w ∈ TB.neighborFinset r₀, (1 / ((q - D : ℕ) : ℝ)) *
              (localConstB η * Real.sqrt q * (Real.exp (-η / 16)) ^ (m + 2)) :=
            Finset.sum_le_sum hpt
        _ = ((TB.degree r₀ : ℝ) * Real.sqrt q / ((q - D : ℕ) : ℝ)) *
              (localConstB η * (Real.exp (-η / 16)) ^ (m + 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]; ring
        _ ≤ ((D : ℝ) * Real.sqrt q / ((q - D : ℕ) : ℝ)) *
              (localConstB η * (Real.exp (-η / 16)) ^ (m + 2)) :=
            mul_le_mul_of_nonneg_right hrat1 hcoeff
        _ ≤ ε := (mul_le_mul_of_nonneg_right hrat_le hcoeff).trans_eq (by dsimp only [ε]; ring)
    have hfine_log :
        |Real.log (listColoringMarginal T L S σ r c / listColoringMarginal T L S τ r c)| ≤
          2 * ε := by
      have h1 := treeRecStep_log_ratio_le (L r) (TB.neighborFinset r₀) (pπ σ) (pπ τ)
        (hW_pos σ) (hW_pos τ) (hZ_pos σ) (hZ_pos τ) hc hfine_W
      rwa [← hmarg σ hσ c, ← hmarg τ hτ c] at h1
    have hexp_eq : Real.exp (η / 16 + 6 / η) * Real.exp (-η / 16) = Real.exp (6 / η) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod_eq : Real.exp (6 / η) * (2 * ε) =
        ((6 * Real.sqrt (D : ℝ) * Real.exp (η / 16 + 6 / η) / η) * localConstB η) *
          (Real.exp (-η / 16)) ^ (m + 3) := by
      dsimp only [ε]; rw [pow_succ _ (m + 2), ← hexp_eq]; ring
    have hbd := (abs_exp_sub_one_le _).trans (mul_le_mul (Real.exp_le_exp.mpr hcoarse_log)
      hfine_log (abs_nonneg _) (Real.exp_pos _).le)
    rw [Real.exp_log (div_pos hσ_pos hτ_pos), hprod_eq] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_right (tree_refined_const_le_C hη₀ hη₁ D).1
      (pow_nonneg (Real.exp_pos _).le _))

/-- Refined `q`-independent strong spatial mixing (`HasStrongSpatialMixing`) on any
bounded-degree tree `T` with list-degree slack `|L(x)| - deg_T(x) ≥ q - D`. -/
theorem tree_refined_ssm {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {η d : ℝ} {q D : ℕ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hD_lb : 112 / η ^ 2 ≤ (D : ℝ))
    (hD_ub : (D : ℝ) ≤ (1 + η / 3) * d) (hq : (1 + η) * d ≤ (q : ℝ))
    (L : V → Finset (Fin q)) (hΔ : ∀ x : V, T.degree x ≤ D)
    (hL : ∀ x : V, T.degree x + (q - D) ≤ (L x).card) :
    HasStrongSpatialMixing T L (Real.exp (-η / 16)) (localConstC η D) := by
  classical
  have hD_pos : 0 < D := by
    have : (112 : ℝ) < 112 / η ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hη₀)]; nlinarith [sq_nonneg η]
    exact_mod_cast (by linarith : (0 : ℝ) < (D : ℝ))
  refine ⟨localConstC_pos hη₀ hD_pos, fun k hk Λ π hπ v hvΛ c hc σ τ hσ hτ ↦ ?_⟩
  let S := sphereFinset T v k \ Λ
  let H := T.induce {x : V | x ∉ Λ}
  let L' : {x : V | x ∉ Λ} → Finset (Fin q) := fun x ↦ effectiveList T L Λ π x.1
  let v₀ : {x : V | x ∉ Λ} := ⟨v, hvΛ⟩
  let S_H : Finset {x : V | x ∉ Λ} := Finset.univ.filter fun x ↦ x.1 ∈ S
  let C : Set {x : V | x ∉ Λ} := {y | H.Reachable v₀ y}
  let T_v := H.induce C
  let L'' : C → Finset (Fin q) := fun x ↦ L' x.1
  let v_T : C := ⟨v₀, SimpleGraph.Reachable.refl v₀⟩
  let S_T := sphereFinset T_v v_T k
  have hTv : T_v.IsTree := isTree_induce_reachable (hT.isAcyclic.induce _) v₀
  have hC_closed : ∀ x ∈ C, ∀ y, H.Adj x y → y ∈ C := fun _ hx _ hxy ↦ hx.trans hxy.reachable
  have hSH_iff : ∀ x : C, x.1 ∈ S_H ↔ x ∈ S_T := fun x ↦ by
    rw [Finset.mem_filter, Finset.mem_sdiff, mem_sphereFinset_iff, mem_sphereFinset_iff]
    simp only [Finset.mem_univ, true_and, and_iff_left (show x.1.1 ∉ Λ from x.1.2)]
    exact (congrArg (· = (k : ℕ∞)) (edist_eq_induce_reachable hT.isAcyclic x)).to_iff
  have hΔ_Tv : ∀ x : C, T_v.degree x ≤ D := fun x ↦ by
    rw [degree_induce_eq_of_adj_closed hC_closed x]; exact (degree_induce_le _ x.1).trans (hΔ x.1.1)
  have hL_Tv : ∀ x : C, T_v.degree x + (q - D) ≤ (L'' x).card := fun x ↦ by
    rw [degree_induce_eq_of_adj_closed hC_closed x]
    exact effectiveList_induce_degree_slack T L hL Λ π x.1
  have hpin_to_T : ∀ (ρ : S → Fin q),
      IsFeasiblePinning T L (Λ ∪ S) (mergePin Λ S π ρ) →
      IsFeasiblePinning T_v L'' S_T
        (fun x ↦ ρ ⟨x.1.1.1, (Finset.mem_filter.mp ((hSH_iff x.1).mpr x.2)).2⟩) ∧
      listColoringMarginal T L (Λ ∪ S) (mergePin Λ S π ρ) v c =
        listColoringMarginal T_v L'' S_T
          (fun x ↦ ρ ⟨x.1.1.1, (Finset.mem_filter.mp ((hSH_iff x.1).mpr x.2)).2⟩) v_T c := by
    intro ρ ⟨f, hf, hf_m⟩
    have hfπ : ∀ x : Λ, f x.1 = π x := fun x ↦ by
      simpa [mergePin_apply_mem Λ S π ρ (Finset.mem_union_left S x.2) x.2] using
        hf_m ⟨x.1, Finset.mem_union_left S x.2⟩
    let ρ_H : S_H → Fin q := fun x ↦ ρ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
    have hρ_H : IsFeasiblePinning H L' S_H ρ_H := by
      refine ⟨fun x ↦ f x.1,
        mem_properListColorings.mp (restrict_mem_effectiveList hf hfπ), fun x ↦ ?_⟩
      have hxu : x.1.1 ∈ Λ ∪ S := Finset.mem_union_right Λ (Finset.mem_filter.mp x.2).2
      simpa [mergePin_apply_not_mem Λ S π ρ hxu x.1.2, ρ_H] using hf_m ⟨x.1.1, hxu⟩
    have ⟨g, hg, hgρ⟩ := hρ_H
    exact ⟨⟨fun x ↦ g x.1, ⟨fun x ↦ hg.1 x.1, fun _ _ hxy ↦ hg.2 _ _ hxy⟩,
        fun x ↦ hgρ ⟨x.1.1, (hSH_iff x.1).mpr x.2⟩⟩,
      (listColoringMarginal_mergePin_eq_induce hπ ρ hvΛ c).trans
        (listColoringMarginal_component_eq C hC_closed hρ_H hSH_iff (fun _ _ ↦ rfl)
          (SimpleGraph.Reachable.refl v₀) c)⟩
  obtain ⟨hσ_T, hmarg_σ⟩ := hpin_to_T σ hσ
  obtain ⟨hτ_T, hmarg_τ⟩ := hpin_to_T τ hτ
  rw [hmarg_σ, hmarg_τ]
  exact tree_unpinned_refined_ssm hTv hη₀ hη₁ hD_lb hD_ub hq L'' hΔ_Tv hL_Tv v_T
    (isFeasibleColor_mem_effectiveList hc) hk _ _ hσ_T hτ_T

end RefinedTreeSSM

end Papers.arxiv_2610_25391
