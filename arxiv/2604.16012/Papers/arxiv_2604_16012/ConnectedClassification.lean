module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaping Mao, "The Erdős-Faudree Problems and the Isolate-Free Core", arXiv:2604.16012v1
(2026-04-20; submitted 2026-04-17), https://arxiv.org/abs/2604.16012. Original paper copyright
(c) 2026 Yaping Mao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2604_16012.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Connected Bipartite Limit Classification for the Matching Size Ramsey Ratio

This module formalizes Section 3 of Yaping Mao, *The Erdős–Faudree Problems and the Isolate-Free
Core* (`arXiv:2604.16012`), establishing the vertex-deletion Ramsey lemma, the maximum-degree
lower bound on $\hat{r}(t K_2, G)$ and $\hat{r}_{\infty}(G)$, the bundled bipartite graph
family $B(\ell_1, \dots, \ell_k)$ and its host graph $U_t$ via König's vertex-cover duality, the
two-sided size Ramsey estimates for $B(\ell_1, \dots, \ell_k)$, the full limit classification
$\hat{r}_{\infty}(G_N) \to \alpha$ across $\alpha \in [0, 1]$ along connected bipartite
$N$-vertex graphs, and the asymptotic connected answer $\Delta(G_N) = N - 2 < N - 1$ with
$\hat{r}_{\infty}(G_N) \to 1$.

## Main declarations

* `Papers.arxiv_2604_16012.isEdgeRamsey₂_cliqueUnion_two_induce_compl_singleton`: vertex-deletion
  lemma for isolate-free targets (`G.support = Set.univ`), plus
  `Papers.arxiv_2604_16012.exists_not_isEdgeRamsey₂_cliqueUnion_two_induce_compl_singleton`
  exhibiting a finite connected host and nonempty isolated-vertex target where the unguarded
  deletion lemma fails.
* `Papers.arxiv_2604_16012.mul_maxDegree_add_card_edgeFinset_le_sizeRamseyNumber₂`,
  `Papers.arxiv_2604_16012.maxDegree_div_card_edgeFinset_le_matchingSizeRamseyRatio`:
  maximum-degree lower bounds $\hat{r}(t K_2, G) \ge (t - 1)\Delta(G) + |E(G)|$ and
  $\hat{r}_{\infty}(G) \ge \Delta(G) / |E(G)|$.
* `Papers.arxiv_2604_16012.bundledBipartiteGraph`,
  `Papers.arxiv_2604_16012.bundledBipartiteGraph_def`,
  `Papers.arxiv_2604_16012.bundledBipartiteGraph_adj`,
  `Papers.arxiv_2604_16012.instDecidableRelBundledBipartiteGraphAdj`,
  `Papers.arxiv_2604_16012.connected_bundledBipartiteGraph`,
  `Papers.arxiv_2604_16012.isBipartite_bundledBipartiteGraph`,
  `Papers.arxiv_2604_16012.card_bundledBipartiteGraph`,
  `Papers.arxiv_2604_16012.card_edgeFinset_bundledBipartiteGraph`,
  `Papers.arxiv_2604_16012.card_edgeFinset_bundledBipartiteGraph_of_two_le`,
  `Papers.arxiv_2604_16012.ncard_edgeSet_bundledBipartiteGraph`,
  `Papers.arxiv_2604_16012.maxDegree_bundledBipartiteGraph`: the bundled bipartite graph
  $B(\ell_1, \dots, \ell_k)$ and its basic parameters.
* `Papers.arxiv_2604_16012.isEdgeRamsey₂_bundledHostGraph`,
  `Papers.arxiv_2604_16012.bundledBipartiteGraph_sizeRamsey_bounds`: host-graph arrowing via
  König's theorem and two-sided size Ramsey bounds for $B(\ell_1, \dots, \ell_k)$.
* `Papers.arxiv_2604_16012.exists_connected_isBipartite_tendsto_of_mem_Ioc`,
  `Papers.arxiv_2604_16012.exists_connected_isBipartite_tendsto_zero`,
  `Papers.arxiv_2604_16012.thm_connected_classification`: connected bipartite limit
  classification over $\alpha \in [0, 1]$.
* `Papers.arxiv_2604_16012.cor_connected_one`: asymptotic connected answer to Erdős–Faudree
  Problem 1.

## Source correspondence

Corresponds to `Erdos_faudree_minimal_problem.tex`, Section 3:
* Lemma 3.1: `Papers.arxiv_2604_16012.isEdgeRamsey₂_cliqueUnion_two_induce_compl_singleton`,
  `Papers.arxiv_2604_16012.exists_not_isEdgeRamsey₂_cliqueUnion_two_induce_compl_singleton`.
* Proposition 3.2:
  `Papers.arxiv_2604_16012.mul_maxDegree_add_card_edgeFinset_le_sizeRamseyNumber₂`,
  `Papers.arxiv_2604_16012.maxDegree_div_card_edgeFinset_le_matchingSizeRamseyRatio`.
* Equation (3.1): `Papers.arxiv_2604_16012.bundledBipartiteGraph`,
  `Papers.arxiv_2604_16012.connected_bundledBipartiteGraph`,
  `Papers.arxiv_2604_16012.isBipartite_bundledBipartiteGraph`,
  `Papers.arxiv_2604_16012.card_bundledBipartiteGraph`,
  `Papers.arxiv_2604_16012.card_edgeFinset_bundledBipartiteGraph`,
  `Papers.arxiv_2604_16012.card_edgeFinset_bundledBipartiteGraph_of_two_le`,
  `Papers.arxiv_2604_16012.ncard_edgeSet_bundledBipartiteGraph`,
  `Papers.arxiv_2604_16012.maxDegree_bundledBipartiteGraph`.
* Proposition 3.3: `Papers.arxiv_2604_16012.isEdgeRamsey₂_bundledHostGraph`,
  `Papers.arxiv_2604_16012.bundledBipartiteGraph_sizeRamsey_bounds`.
* Theorem 3.4:
  `Papers.arxiv_2604_16012.exists_connected_isBipartite_tendsto_of_mem_Ioc`,
  `Papers.arxiv_2604_16012.exists_connected_isBipartite_tendsto_zero`,
  `Papers.arxiv_2604_16012.thm_connected_classification`.
* Corollary 3.6: `Papers.arxiv_2604_16012.cor_connected_one`.
-/

@[expose] public section

open Filter Finset Set SimpleGraph
open scoped Topology

namespace Papers.arxiv_2604_16012

/-! ### 1. Vertex Deletion and Maximum-Degree Lower Bound -/

section DeletionAndDegreeLower

private lemma isContained_of_isEdgeRamsey₂_cliqueUnion_two {V W : Type*}
    {F : SimpleGraph V} {G : SimpleGraph W} {t : ℕ} (ht : 1 ≤ t)
    (hF : F.IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G) : G ⊑ F := by
  let C : F.EdgeLabeling (Fin 2) := fun _ ↦ 1
  rcases isEdgeRamsey₂_iff.mp hF C with h0 | h1
  · exfalso
    rcases cliqueUnion_two_isContained_iff.mp h0 with ⟨f, g, _, _, _, hadj⟩
    have h0adj : (C.labelGraph 0).Adj (f ⟨0, ht⟩) (g ⟨0, ht⟩) := hadj ⟨0, ht⟩
    have hC := ((EdgeLabeling.labelGraph_adj (f ⟨0, ht⟩) (g ⟨0, ht⟩)).mp h0adj).2
    change (1 : Fin 2) = 0 at hC
    exact one_ne_zero hC
  · exact h1.mono_right C.labelGraph_le

/-- Vertex-deletion Ramsey lemma for isolate-free targets: if `G` has no isolated vertices
(`G.support = Set.univ`), `1 ≤ s`, and `F.IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin s ↦ 2)) G`,
then deleting any vertex `v : V` yields
`(F.induce ({v}ᶜ : Set V)).IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin (s - 1) ↦ 2)) G`. -/
theorem isEdgeRamsey₂_cliqueUnion_two_induce_compl_singleton {V W : Type*}
    {F : SimpleGraph V} {G : SimpleGraph W} {s : ℕ}
    (hG : G.support = Set.univ) (hs : 1 ≤ s)
    (hF : F.IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin s ↦ 2)) G) (v : V) :
    (F.induce ({v}ᶜ : Set V)).IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin (s - 1) ↦ 2)) G := by
  classical
  rw [isEdgeRamsey₂_iff]
  intro C
  let C' : F.EdgeLabeling (Fin 2) := EdgeLabeling.mk
    (fun x y hxy ↦ if h : x ∈ ({v}ᶜ : Set V) ∧ y ∈ ({v}ᶜ : Set V) then
      C.get ⟨x, h.1⟩ ⟨y, h.2⟩ hxy else 0)
    (fun x y hxy ↦ by
      split_ifs with h1 h2 h2
      · exact (C.get_comm ⟨y, h1.1⟩ ⟨x, h1.2⟩
          (show (F.induce ({v}ᶜ : Set V)).Adj ⟨x, h1.2⟩ ⟨y, h1.1⟩ from hxy)).symm
      · exact (h2 ⟨h1.2, h1.1⟩).elim
      · exact (h1 ⟨h2.2, h2.1⟩).elim
      · rfl)
  rcases isEdgeRamsey₂_iff.mp hF C' with h0 | h1
  · refine Or.inl ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    simp only [Nat.succ_sub_one]
    rcases cliqueUnion_two_isContained_iff.mp h0 with ⟨f, g, hf, hg, hfg, hadj⟩
    have hex : ∃ i₀ : Fin (m + 1), ∀ j : Fin (m + 1), j ≠ i₀ → f j ≠ v ∧ g j ≠ v := by
      by_cases hhit : ∃ i : Fin (m + 1), f i = v ∨ g i = v
      · rcases hhit with ⟨i₀, hi₀⟩
        refine ⟨i₀, fun j hj ↦ ?_⟩
        rcases hi₀ with rfl | rfl
        · exact ⟨fun h ↦ hj (hf h), fun h ↦ hfg i₀ j h.symm⟩
        · exact ⟨fun h ↦ hfg j i₀ h, fun h ↦ hj (hg h)⟩
      · push Not at hhit
        exact ⟨0, fun j _ ↦ hhit j⟩
    rcases hex with ⟨i₀, hi₀⟩
    let f' : Fin m → ({v}ᶜ : Set V) :=
      fun j ↦ ⟨f (i₀.succAbove j), (hi₀ _ (Fin.succAbove_ne i₀ j)).1⟩
    let g' : Fin m → ({v}ᶜ : Set V) :=
      fun j ↦ ⟨g (i₀.succAbove j), (hi₀ _ (Fin.succAbove_ne i₀ j)).2⟩
    refine cliqueUnion_two_isContained_iff.mpr ⟨f', g', ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact Fin.succAbove_right_injective (hf (congrArg Subtype.val hab))
    · intro a b hab
      exact Fin.succAbove_right_injective (hg (congrArg Subtype.val hab))
    · intro a b hab
      exact hfg _ _ (congrArg Subtype.val hab)
    · intro j
      have hadj_j := hadj (i₀.succAbove j)
      obtain ⟨hFadj, hC'⟩ := (EdgeLabeling.labelGraph_adj _ _).mp hadj_j
      change C'.get (f (i₀.succAbove j)) (g (i₀.succAbove j)) hFadj = 0 at hC'
      have hne : f (i₀.succAbove j) ∈ ({v}ᶜ : Set V) ∧
          g (i₀.succAbove j) ∈ ({v}ᶜ : Set V) := hi₀ _ (Fin.succAbove_ne i₀ j)
      rw [EdgeLabeling.get_mk] at hC'
      have hC0 : C.get (f' j) (g' j) hFadj = 0 := by
        simpa [hne] using hC'
      exact (EdgeLabeling.labelGraph_adj (f' j) (g' j)).mpr ⟨hFadj, hC0⟩
  · refine Or.inr ?_
    rcases h1 with ⟨c⟩
    have hc_ne : ∀ w : W, c w ∈ ({v}ᶜ : Set V) := fun w hw ↦ by
      have hw_supp : w ∈ G.support := hG ▸ Set.mem_univ w
      obtain ⟨w', hww'⟩ := (mem_support G).mp hw_supp
      obtain ⟨hFadj, hC'⟩ := (EdgeLabeling.labelGraph_adj (c w) (c w')).mp (c.toHom.map_adj hww')
      change C'.get (c w) (c w') hFadj = 1 at hC'
      have hnot : ¬ (c w ∈ ({v}ᶜ : Set V) ∧ c w' ∈ ({v}ᶜ : Set V)) := fun h ↦ h.1 hw
      rw [EdgeLabeling.get_mk] at hC'
      simp only [hnot, ↓reduceDIte] at hC'
      exact zero_ne_one hC'
    refine ⟨⟨⟨fun w ↦ ⟨c w, hc_ne w⟩, fun {x y} hxy ↦ ?_⟩, ?_⟩⟩
    · obtain ⟨hFadj, hC'⟩ := (EdgeLabeling.labelGraph_adj (c x) (c y)).mp (c.toHom.map_adj hxy)
      change C'.get (c x) (c y) hFadj = 1 at hC'
      have hne : c x ∈ ({v}ᶜ : Set V) ∧ c y ∈ ({v}ᶜ : Set V) := ⟨hc_ne x, hc_ne y⟩
      rw [EdgeLabeling.get_mk] at hC'
      have hC1 : C.get ⟨c x, hc_ne x⟩ ⟨c y, hc_ne y⟩ hFadj = 1 := by
        simpa [hne] using hC'
      exact (EdgeLabeling.labelGraph_adj _ _).mpr ⟨hFadj, hC1⟩
    · intro x y hxy
      exact c.injective (congrArg Subtype.val hxy)

/-- Counterexample showing that vertex deletion fails without the isolate-free hypothesis on `G`:
with `F = pathGraph 6`, `G = K₂ ∪ 4 K₁`, and `v = 0`, `F` is connected and `G.edgeSet.Nonempty`,
`F.IsEdgeRamsey₂ (2 K₂) G` holds, yet `(F.induce {v}ᶜ).IsEdgeRamsey₂ (1 K₂) G` fails. -/
theorem exists_not_isEdgeRamsey₂_cliqueUnion_two_induce_compl_singleton :
    ∃ (F G : SimpleGraph (Fin 6)) (v : Fin 6),
      F.Connected ∧ G.edgeSet.Nonempty ∧
      F.IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin 2 ↦ 2)) G ∧
      ¬ (F.induce ({v}ᶜ : Set (Fin 6))).IsEdgeRamsey₂
          (cliqueUnion (fun _ : Fin 1 ↦ 2)) G := by
  classical
  let F : SimpleGraph (Fin 6) := pathGraph 6
  let G : SimpleGraph (Fin 6) := SimpleGraph.fromEdgeSet {s((0 : Fin 6), 1)}
  refine ⟨F, G, 0, connected_pathGraph_add_one 5, ⟨s(0, 1), by simp [G]⟩, ?_, ?_⟩
  · rw [isEdgeRamsey₂_iff]
    intro C
    by_cases h1 : ∃ e : F.edgeSet, C e = 1
    · refine Or.inr ?_
      rcases h1 with ⟨⟨e, he⟩, hCe⟩
      induction e using Sym2.ind with | _ u v =>
      have huv : (C.labelGraph 1).Adj u v := (EdgeLabeling.labelGraph_adj u v).mpr ⟨he, hCe⟩
      have hne : u ≠ v := (C.labelGraph 1).ne_of_adj huv
      let S₀ : Finset (Fin 6) := (Finset.univ.erase 0).erase 1
      let Suv : Finset (Fin 6) := (Finset.univ.erase u).erase v
      have hS₀_card : S₀.card = 4 := by decide
      have hSuv_card : Suv.card = 4 := by
        have h1 : (Finset.univ.erase u).card + 1 = 6 := by
          have h := Finset.card_erase_add_one (Finset.mem_univ u)
          rwa [Finset.card_univ, Fintype.card_fin] at h
        have hv_mem : v ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
        have h2 : Suv.card + 1 = (Finset.univ.erase u).card := Finset.card_erase_add_one hv_mem
        omega
      let eqv : S₀ ≃ Suv :=
        (S₀.equivFin.trans (Fin.castOrderIso (hS₀_card.trans hSuv_card.symm)).toEquiv).trans
          Suv.equivFin.symm
      let φ : Fin 6 → Fin 6 := fun x ↦
        if hx0 : x = 0 then u else if hx1 : x = 1 then v
        else (eqv ⟨x, Finset.mem_erase.mpr
          ⟨hx1, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩⟩).1
      have hmem_ne : ∀ z : Suv, z.1 ≠ u ∧ z.1 ≠ v := fun z ↦
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp z.2).2).1, (Finset.mem_erase.mp z.2).1⟩
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        rcases eq_or_ne x 0 with rfl | hx0 <;> rcases eq_or_ne y 0 with rfl | hy0
        · rfl
        · rcases eq_or_ne y 1 with rfl | hy1
          · simp only [φ, ↓reduceDIte, show (1 : Fin 6) ≠ 0 by decide] at hxy
            exact absurd hxy hne
          · simp only [φ, ↓reduceDIte, hy0, hy1] at hxy
            exact absurd hxy.symm (hmem_ne _).1
        · rcases eq_or_ne x 1 with rfl | hx1
          · simp only [φ, ↓reduceDIte, show (1 : Fin 6) ≠ 0 by decide] at hxy
            exact absurd hxy.symm hne
          · simp only [φ, ↓reduceDIte, hx0, hx1] at hxy
            exact absurd hxy (hmem_ne _).1
        · rcases eq_or_ne x 1 with rfl | hx1 <;> rcases eq_or_ne y 1 with rfl | hy1
          · rfl
          · simp only [φ, ↓reduceDIte, hx0, hy0, hy1] at hxy
            exact absurd hxy.symm (hmem_ne _).2
          · simp only [φ, ↓reduceDIte, hx0, hx1, hy0] at hxy
            exact absurd hxy (hmem_ne _).2
          · simp only [φ, ↓reduceDIte, hx0, hx1, hy0, hy1] at hxy
            exact congrArg Subtype.val (eqv.injective (Subtype.ext hxy))
      refine ⟨⟨⟨φ, fun {x y} hGxy ↦ ?_⟩, hφ_inj⟩⟩
      rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hGxy
      rcases hGxy with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · simpa [φ] using huv
      · simpa [φ] using huv.symm
    · refine Or.inl ?_
      push Not at h1
      have hcol0 : ∀ e : F.edgeSet, C e = 0 := fun e ↦ by
        have hne1 := h1 e
        omega
      let f : Fin 2 → Fin 6 := fun i ↦ if i = 0 then 0 else 2
      let g : Fin 2 → Fin 6 := fun i ↦ if i = 0 then 1 else 3
      refine cliqueUnion_two_isContained_iff.mpr ⟨f, g, ?_, ?_, ?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f]
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [g]
      · intro i j; fin_cases i <;> fin_cases j <;> decide
      · intro i
        fin_cases i
        · have hadj : F.Adj 0 1 := by simp [F, pathGraph_adj]
          exact (EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, hcol0 ⟨s(0, 1), hadj⟩⟩
        · have hadj : F.Adj 2 3 := by simp [F, pathGraph_adj]
          exact (EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, hcol0 ⟨s(2, 3), hadj⟩⟩
  · intro hR
    let C₁ : (F.induce ({(0 : Fin 6)}ᶜ : Set (Fin 6))).EdgeLabeling (Fin 2) := fun _ ↦ 1
    rcases isEdgeRamsey₂_iff.mp hR C₁ with h0 | h1
    · rcases cliqueUnion_two_isContained_iff.mp h0 with ⟨f, g, _, _, _, hadj⟩
      have hC := ((EdgeLabeling.labelGraph_adj _ _).mp (hadj 0)).2
      change (1 : Fin 2) = 0 at hC
      exact one_ne_zero hC
    · rcases h1 with ⟨c⟩
      have hle := Fintype.card_le_of_injective c c.injective
      have hcard_compl : Fintype.card ({(0 : Fin 6)}ᶜ : Set (Fin 6)) = 5 := by
        rw [show Fintype.card ({(0 : Fin 6)}ᶜ : Set (Fin 6)) =
          Fintype.card {x : Fin 6 // x ≠ 0} from Fintype.card_congr (Equiv.refl _),
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [Fintype.card_fin, hcard_compl] at hle
      omega

private lemma mul_maxDegree_add_card_edgeFinset_le_of_isEdgeRamsey₂ {V W : Type*}
    [Fintype V] [Fintype W] {F : SimpleGraph V} [DecidableRel F.Adj]
    {G : SimpleGraph W} [DecidableRel G.Adj] {t : ℕ}
    (hG : G.edgeSet.Nonempty) (hGsupp : G.support = Set.univ) (ht : 1 ≤ t)
    (hF : F.IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G) :
    (t - 1) * G.maxDegree + #G.edgeFinset ≤ #F.edgeFinset := by
  classical
  induction t, ht using Nat.le_induction generalizing V with
  | base =>
    have hsub : G ⊑ F := isContained_of_isEdgeRamsey₂_cliqueUnion_two le_rfl hF
    rcases hsub with ⟨c⟩
    have hle : G.edgeSet.ncard ≤ F.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective c.mapEdgeSet
        (Hom.mapEdgeSet.injective c.toHom c.injective)
    rw [← coe_edgeFinset, ← coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset] at hle
    simpa using hle
  | succ t ht ih =>
    have hsub : G ⊑ F := isContained_of_isEdgeRamsey₂_cliqueUnion_two (by omega) hF
    have hnonemptyW : Nonempty W := by
      rcases hG with ⟨e, he⟩
      induction e using Sym2.ind with | _ u _ => exact ⟨u⟩
    have hnonemptyV : Nonempty V := by
      rcases hsub with ⟨c⟩
      exact ⟨c (Classical.arbitrary W)⟩
    have hdeg_mono : G.maxDegree ≤ F.maxDegree := hsub.maxDegree_mono
    obtain ⟨v, hv⟩ := F.exists_maximal_degree_vertex
    have hFv : G.maxDegree ≤ F.degree v := hv ▸ hdeg_mono
    have hF_ramsey := isEdgeRamsey₂_cliqueUnion_two_induce_compl_singleton hGsupp (by omega) hF v
    have h_ind := ih (F := F.induce ({v}ᶜ : Set V)) hF_ramsey
    have h_card : #(F.induce ({v}ᶜ : Set V)).edgeFinset = #F.edgeFinset - F.degree v := by
      convert (F.card_edgeFinset_induce_compl_singleton v).trans
        (F.card_edgeFinset_deleteIncidenceSet v)
    have h_deg_le : F.degree v ≤ #F.edgeFinset := F.degree_le_card_edgeFinset v
    have hmul : (t + 1 - 1) * G.maxDegree = G.maxDegree + (t - 1) * G.maxDegree := by
      have ht1 : t = 1 + (t - 1) := by omega
      calc (t + 1 - 1) * G.maxDegree = t * G.maxDegree := by simp
        _ = (1 + (t - 1)) * G.maxDegree := by rw [← ht1]
        _ = G.maxDegree + (t - 1) * G.maxDegree := by ring
    omega

/-- **Degree lower bound (`prop:delta-lower`)**: for every finite nonempty graph `G` and `t ≥ 1`,
`(t - 1) * G.maxDegree + #G.edgeFinset ≤ sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G`.
-/
theorem mul_maxDegree_add_card_edgeFinset_le_sizeRamseyNumber₂ {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (hG : G.edgeSet.Nonempty) (ht : 1 ≤ t) :
    (t - 1) * G.maxDegree + #G.edgeFinset ≤
      sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G := by
  classical
  rw [sizeRamseyNumber₂_cliqueUnion_two_induce_support G t, ← maxDegree_induce_support_eq G,
    ← card_edgeFinset_induce_support_eq G]
  refine le_sizeRamseyNumber₂_of_forall_card_edgeFinset fun N F _ hF ↦ ?_
  have hG_supp_ne : (G.induce G.support).edgeSet.Nonempty := by
    rcases hG with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := he
    exact ⟨s(⟨u, huv.mem_support_left⟩, ⟨v, huv.mem_support_right⟩), huv⟩
  exact mul_maxDegree_add_card_edgeFinset_le_of_isEdgeRamsey₂
    hG_supp_ne (support_induce_support_eq_univ G) ht hF

/-- **Degree-ratio lower bound (Proposition 3.2)**: for every finite nonempty graph `G`,
`(G.maxDegree : ℝ) / (#G.edgeFinset : ℝ) ≤ matchingSizeRamseyRatio G`. -/
theorem maxDegree_div_card_edgeFinset_le_matchingSizeRamseyRatio {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.edgeSet.Nonempty) :
    (G.maxDegree : ℝ) / (#G.edgeFinset : ℝ) ≤ matchingSizeRamseyRatio G := by
  have he_pos : (0 : ℝ) < #G.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
    exact_mod_cast (Set.ncard_pos (Set.toFinite G.edgeSet)).mpr hG
  have h_ncard : (G.edgeSet.ncard : ℝ) = (#G.edgeFinset : ℝ) := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  have h_lhs_tendsto : Filter.Tendsto
      (fun t : ℕ ↦ ((t - 1 : ℕ) : ℝ) / (t : ℝ) * ((G.maxDegree : ℝ) / (#G.edgeFinset : ℝ)))
      Filter.atTop (𝓝 ((G.maxDegree : ℝ) / (#G.edgeFinset : ℝ))) := by
    have hratio : Filter.Tendsto (fun t : ℕ ↦ ((t - 1 : ℕ) : ℝ) / (t : ℝ))
        Filter.atTop (𝓝 1) := by
      have h1 : Filter.Tendsto (fun t : ℕ ↦ 1 - (1 : ℝ) / (t : ℝ)) Filter.atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
      have ht_pos : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only
      rw [Nat.cast_sub ht, Nat.cast_one]
      field_simp
    simpa using hratio.mul_const ((G.maxDegree : ℝ) / (#G.edgeFinset : ℝ))
  refine le_of_tendsto_of_tendsto' h_lhs_tendsto (tendsto_matchingSizeRamseyRatio hG) fun t ↦ ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [Nat.zero_sub, Nat.cast_zero, zero_div, zero_mul]
    positivity
  · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have h1 : (t - 1) * G.maxDegree ≤
        sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G := by
      have h := mul_maxDegree_add_card_edgeFinset_le_sizeRamseyNumber₂ G hG ht
      omega
    have h_sr : ((t - 1 : ℕ) : ℝ) * (G.maxDegree : ℝ) ≤
        (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) := by
      exact_mod_cast h1
    calc ((t - 1 : ℕ) : ℝ) / (t : ℝ) * ((G.maxDegree : ℝ) / (#G.edgeFinset : ℝ))
        = (((t - 1 : ℕ) : ℝ) * (G.maxDegree : ℝ)) / ((t : ℝ) * (#G.edgeFinset : ℝ)) := by
          ring
      _ ≤ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) G : ℝ) /
            ((t : ℝ) * (G.edgeSet.ncard : ℝ)) := by
          rw [h_ncard]
          exact div_le_div_of_nonneg_right h_sr (by positivity)

end DeletionAndDegreeLower

/-! ### 2. The Bundled Bipartite Graph `B(ℓ₁, ..., ℓₖ)` -/

section BundledBipartite

/-- The bundled bipartite graph $B(\ell_1, \dots, \ell_k)$, obtained from $K_{k,k}$ by attaching
$\ell_i$ pendant leaves to the $i$-th vertex of the left part (`Sum.inl i`). -/
def bundledBipartiteGraph (k : ℕ) (ℓ : Fin k → ℕ) :
    SimpleGraph (Fin k ⊕ Fin k ⊕ (Σ i : Fin k, Fin (ℓ i))) where
  Adj u v := match u, v with
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inl _ => True
    | .inl i, .inr (.inr p) => i = p.1
    | .inr (.inr p), .inl i => i = p.1
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with i | j | ⟨i, m⟩ <;> rcases v with i' | j' | ⟨i', m'⟩ <;> simp_all⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | j | ⟨i, m⟩ <;> simp at h⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.bundledBipartiteGraph`. -/
lemma bundledBipartiteGraph_def (k : ℕ) (ℓ : Fin k → ℕ) :
    (bundledBipartiteGraph k ℓ).Adj = fun u v ↦ match u, v with
      | .inl _, .inr (.inl _) => True
      | .inr (.inl _), .inl _ => True
      | .inl i, .inr (.inr p) => i = p.1
      | .inr (.inr p), .inl i => i = p.1
      | _, _ => False := rfl

/-- Adjacency characterization for `SimpleGraph.bundledBipartiteGraph`. -/
@[simp, grind =]
lemma bundledBipartiteGraph_adj {k : ℕ} {ℓ : Fin k → ℕ}
    {u v : Fin k ⊕ Fin k ⊕ (Σ i : Fin k, Fin (ℓ i))} :
    (bundledBipartiteGraph k ℓ).Adj u v ↔
      match u, v with
      | .inl _, .inr (.inl _) => True
      | .inr (.inl _), .inl _ => True
      | .inl i, .inr (.inr p) => i = p.1
      | .inr (.inr p), .inl i => i = p.1
      | _, _ => False := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.bundledBipartiteGraph`. -/
instance instDecidableRelBundledBipartiteGraphAdj (k : ℕ) (ℓ : Fin k → ℕ) :
    DecidableRel (bundledBipartiteGraph k ℓ).Adj := fun u v ↦
  match u, v with
  | .inl _, .inr (.inl _) => isTrue (by simp)
  | .inr (.inl _), .inl _ => isTrue (by simp)
  | .inl i, .inr (.inr p) => decidable_of_iff (i = p.1) (by simp)
  | .inr (.inr p), .inl i => decidable_of_iff (i = p.1) (by simp)
  | .inl _, .inl _ => isFalse (by simp)
  | .inr (.inl _), .inr (.inl _) => isFalse (by simp)
  | .inr (.inl _), .inr (.inr _) => isFalse (by simp)
  | .inr (.inr _), .inr (.inl _) => isFalse (by simp)
  | .inr (.inr _), .inr (.inr _) => isFalse (by simp)

/-- `bundledBipartiteGraph k ℓ` is connected whenever `1 ≤ k`. -/
theorem connected_bundledBipartiteGraph {k : ℕ} (hk : 1 ≤ k) (ℓ : Fin k → ℕ) :
    (bundledBipartiteGraph k ℓ).Connected := by
  let i₀ : Fin k := ⟨0, hk⟩
  have hnonempty : Nonempty (Fin k ⊕ Fin k ⊕ (Σ i : Fin k, Fin (ℓ i))) := ⟨.inl i₀⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach_inl : ∀ x, (bundledBipartiteGraph k ℓ).Reachable (.inl i₀) x := by
    rintro (i | j | ⟨i, m⟩)
    · exact (Adj.reachable
        (by simp : (bundledBipartiteGraph k ℓ).Adj (.inl i₀) (.inr (.inl i₀)))).trans
        (Adj.reachable (by simp : (bundledBipartiteGraph k ℓ).Adj (.inr (.inl i₀)) (.inl i)))
    · exact Adj.reachable (by simp)
    · have h1 : (bundledBipartiteGraph k ℓ).Reachable (.inl i₀) (.inl i) :=
        (Adj.reachable
          (by simp : (bundledBipartiteGraph k ℓ).Adj (.inl i₀) (.inr (.inl i₀)))).trans
          (Adj.reachable (by simp : (bundledBipartiteGraph k ℓ).Adj (.inr (.inl i₀)) (.inl i)))
      exact h1.trans (Adj.reachable (by simp))
  exact (hreach_inl u).symm.trans (hreach_inl v)

/-- `bundledBipartiteGraph k ℓ` is bipartite for every `k` and `ℓ`. -/
theorem isBipartite_bundledBipartiteGraph (k : ℕ) (ℓ : Fin k → ℕ) :
    (bundledBipartiteGraph k ℓ).IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ match v with | .inl _ => 0 | .inr _ => 1) ?_⟩
  rintro (i | j | ⟨i, m⟩) (i' | j' | ⟨i', m'⟩) hadj <;> simp at hadj ⊢

/-- Vertex cardinality of `bundledBipartiteGraph k ℓ`: `2 * k + ∑ i, ℓ i`. -/
theorem card_bundledBipartiteGraph (k : ℕ) (ℓ : Fin k → ℕ) :
    Fintype.card (Fin k ⊕ Fin k ⊕ (Σ i : Fin k, Fin (ℓ i))) = 2 * k + ∑ i, ℓ i := by
  simp [Fintype.card_sum, Fintype.card_sigma]
  omega

private lemma degree_bundledBipartiteGraph_inl {k : ℕ} {ℓ : Fin k → ℕ} (i : Fin k) :
    (bundledBipartiteGraph k ℓ).degree (.inl i) = k + ℓ i := by
  let f₁ : Fin k ↪ Fin k ⊕ Fin k ⊕ (Σ j : Fin k, Fin (ℓ j)) :=
    ⟨fun j ↦ .inr (.inl j), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  let f₂ : Fin (ℓ i) ↪ Fin k ⊕ Fin k ⊕ (Σ j : Fin k, Fin (ℓ j)) :=
    ⟨fun m ↦ .inr (.inr ⟨i, m⟩), fun _ _ h ↦
      eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2⟩
  have hnb : (bundledBipartiteGraph k ℓ).neighborFinset (.inl i) =
      Finset.univ.map f₁ ∪ Finset.univ.map f₂ := by
    ext (a | b | ⟨j, m⟩)
    · simp [f₁, f₂]
    · simp only [mem_neighborFinset, bundledBipartiteGraph_adj, Finset.mem_union,
        Finset.mem_map, Finset.mem_univ, true_and, true_iff, f₁]
      exact Or.inl ⟨b, rfl⟩
    · simp only [mem_neighborFinset, bundledBipartiteGraph_adj, Finset.mem_union,
        Finset.mem_map, Finset.mem_univ, true_and, f₁, f₂]
      constructor
      · intro h
        subst h
        exact Or.inr ⟨m, rfl⟩
      · rintro (⟨_, h⟩ | ⟨m', h⟩)
        · cases h
        · exact (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1
  have hdisj : Disjoint (Finset.univ.map f₁) (Finset.univ.map f₂) := by
    rw [Finset.disjoint_left]
    rintro x h1 h2
    rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
    cases h
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]

private lemma degree_bundledBipartiteGraph_inr_inl {k : ℕ} {ℓ : Fin k → ℕ} (j : Fin k) :
    (bundledBipartiteGraph k ℓ).degree (.inr (.inl j)) = k := by
  let f : Fin k ↪ Fin k ⊕ Fin k ⊕ (Σ i : Fin k, Fin (ℓ i)) :=
    ⟨fun i ↦ .inl i, fun _ _ h ↦ Sum.inl.inj h⟩
  have hnb : (bundledBipartiteGraph k ℓ).neighborFinset (.inr (.inl j)) = Finset.univ.map f := by
    ext (a | b | ⟨i, m⟩)
    · simp only [mem_neighborFinset, bundledBipartiteGraph_adj, Finset.mem_map, Finset.mem_univ,
        true_and, true_iff, f]
      exact ⟨a, rfl⟩
    · simp [f]
    · simp [f]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma degree_bundledBipartiteGraph_inr_inr {k : ℕ} {ℓ : Fin k → ℕ}
    (p : Σ i : Fin k, Fin (ℓ i)) :
    (bundledBipartiteGraph k ℓ).degree (.inr (.inr p)) = 1 := by
  have hnb : (bundledBipartiteGraph k ℓ).neighborFinset (.inr (.inr p)) = {.inl p.1} := by
    ext (a | b | ⟨i, m⟩)
    · simp
    · simp
    · simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Edge count (`Finset.card`) of `bundledBipartiteGraph k ℓ`: `k ^ 2 + ∑ i, ℓ i`. -/
theorem card_edgeFinset_bundledBipartiteGraph (k : ℕ) (ℓ : Fin k → ℕ) :
    #(bundledBipartiteGraph k ℓ).edgeFinset = k ^ 2 + ∑ i, ℓ i := by
  have h2 : 2 * #(bundledBipartiteGraph k ℓ).edgeFinset = 2 * (k ^ 2 + ∑ i, ℓ i) := by
    rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp_rw [degree_bundledBipartiteGraph_inl, degree_bundledBipartiteGraph_inr_inl,
      degree_bundledBipartiteGraph_inr_inr]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Fintype.card_sigma, mul_one]
    ring
  omega

/-- Edge count (`Finset.card`) of `bundledBipartiteGraph k ℓ` for `2 ≤ k`:
`#(bundledBipartiteGraph k ℓ).edgeFinset = (2 * k + ∑ i, ℓ i) + k * (k - 2)`. -/
theorem card_edgeFinset_bundledBipartiteGraph_of_two_le {k : ℕ} (hk : 2 ≤ k) (ℓ : Fin k → ℕ) :
    #(bundledBipartiteGraph k ℓ).edgeFinset = (2 * k + ∑ i, ℓ i) + k * (k - 2) := by
  rw [card_edgeFinset_bundledBipartiteGraph]
  have hk2 : k ^ 2 = 2 * k + k * (k - 2) := by
    have hmul : k * 2 + k * (k - 2) = k * k := by
      rw [← mul_add, show 2 + (k - 2) = k by omega]
    nlinarith
  omega

/-- Edge count (`Set.ncard`) of `bundledBipartiteGraph k ℓ`: `k ^ 2 + ∑ i, ℓ i`. -/
theorem ncard_edgeSet_bundledBipartiteGraph (k : ℕ) (ℓ : Fin k → ℕ) :
    (bundledBipartiteGraph k ℓ).edgeSet.ncard = k ^ 2 + ∑ i, ℓ i := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_bundledBipartiteGraph]

/-- Maximum degree of `bundledBipartiteGraph k ℓ` for `1 ≤ k` and `Antitone ℓ`:
`k + ℓ ⟨0, hk⟩`. -/
theorem maxDegree_bundledBipartiteGraph {k : ℕ} (hk : 1 ≤ k) {ℓ : Fin k → ℕ}
    (hℓ : Antitone ℓ) :
    (bundledBipartiteGraph k ℓ).maxDegree = k + ℓ ⟨0, hk⟩ := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ (k + ℓ ⟨0, hk⟩) fun v ↦ ?_
    rcases v with i | j | p
    · rw [degree_bundledBipartiteGraph_inl]
      have hle : ℓ i ≤ ℓ ⟨0, hk⟩ := hℓ (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
      omega
    · rw [degree_bundledBipartiteGraph_inr_inl]
      omega
    · rw [degree_bundledBipartiteGraph_inr_inr]
      omega
  · calc k + ℓ ⟨0, hk⟩ = (bundledBipartiteGraph k ℓ).degree (.inl ⟨0, hk⟩) :=
          (degree_bundledBipartiteGraph_inl ⟨0, hk⟩).symm
      _ ≤ (bundledBipartiteGraph k ℓ).maxDegree := degree_le_maxDegree _ _

end BundledBipartite

/-! ### 3. Host Graph and Two-Sided Size Ramsey Bounds for `B(ℓ₁, ..., ℓₖ)` -/

section BundleBounds

private lemma bundledBipartiteGraph_isContained_induce_compl {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    {ℓ : Fin k → ℕ} (hℓ : Antitone ℓ)
    (S : Finset (Fin (k + (t - 1)) ⊕ Fin (k + (t - 1)) ⊕
      (Σ j : Fin (k + (t - 1)), Fin
        (Fin.addCases ℓ (fun _ : Fin (t - 1) ↦ ℓ ⟨0, hk⟩) j))))
    (hS : S.card ≤ t - 1) :
    bundledBipartiteGraph k ℓ ⊑
      (bundledBipartiteGraph (k + (t - 1))
        (Fin.addCases ℓ (fun _ : Fin (t - 1) ↦ ℓ ⟨0, hk⟩))).induce (Sᶜ : Set _) := by
  classical
  let k' := k + (t - 1)
  let ℓ' : Fin k' → ℕ := Fin.addCases ℓ (fun _ : Fin (t - 1) ↦ ℓ ⟨0, hk⟩)
  let V' := Fin k' ⊕ Fin k' ⊕ (Σ j : Fin k', Fin (ℓ' j))
  let f₁ : V' → Finset (Fin k') := fun x ↦ match x with
    | .inl j => {j}
    | .inr (.inl _) => ∅
    | .inr (.inr ⟨j, _⟩) => {j}
  let f₂ : V' → Finset (Fin k') := fun x ↦ match x with
    | .inl _ => ∅
    | .inr (.inl j) => {j}
    | .inr (.inr _) => ∅
  let D₁ : Finset (Fin k') := S.biUnion f₁
  let D₂ : Finset (Fin k') := S.biUnion f₂
  have hD₁_card : D₁.card ≤ t - 1 := by
    calc D₁.card ≤ ∑ x ∈ S, (f₁ x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, 1 := Finset.sum_le_sum fun x _ ↦ by
          rcases x with j | j | ⟨j, m⟩ <;> simp [f₁]
      _ = S.card := by simp
      _ ≤ t - 1 := hS
  have hD₂_card : D₂.card ≤ t - 1 := by
    calc D₂.card ≤ ∑ x ∈ S, (f₂ x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, 1 := Finset.sum_le_sum fun x _ ↦ by
          rcases x with j | j | ⟨j, m⟩ <;> simp [f₂]
      _ = S.card := by simp
      _ ≤ t - 1 := hS
  let G₁ : Finset (Fin k') := Finset.univ \ D₁
  let G₂ : Finset (Fin k') := Finset.univ \ D₂
  have hG₂_card : k ≤ G₂.card := by
    have hcard : G₂.card = k' - D₂.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D₂), Finset.card_univ, Fintype.card_fin]
    omega
  let A : Finset (Fin k) := Finset.univ.filter fun i ↦ Fin.castAdd (t - 1) i ∈ G₁
  let B : Finset (Fin (t - 1)) := Finset.univ.filter fun r ↦ Fin.natAdd k r ∈ G₁
  let Ac : Finset (Fin k) := Finset.univ \ A
  let Bc : Finset (Fin (t - 1)) := Finset.univ \ B
  let eL : Fin k ↪ Fin k' := ⟨Fin.castAdd (t - 1), Fin.castAdd_injective k (t - 1)⟩
  let eR : Fin (t - 1) ↪ Fin k' := ⟨Fin.natAdd k, Fin.natAdd_injective (t - 1) k⟩
  have hAB_disj : Disjoint (Ac.map eL) (Bc.map eR) := by
    rw [Finset.disjoint_left]
    rintro x h1 h2
    rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨r, _, h⟩
    have hi : (eL i).val < k := i.isLt
    have hr : k ≤ (eR r).val := Nat.le_add_right k r.val
    have hval := congrArg Fin.val h
    omega
  have hAB_sub : Ac.map eL ∪ Bc.map eR ⊆ D₁ := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_map.mp h1 with ⟨i, hi, rfl⟩
      have hiA : i ∉ A := (Finset.mem_sdiff.mp hi).2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, G₁, Finset.mem_sdiff,
        not_not] at hiA
      exact hiA
    · rcases Finset.mem_map.mp h2 with ⟨r, hr, rfl⟩
      have hrB : r ∉ B := (Finset.mem_sdiff.mp hr).2
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, G₁, Finset.mem_sdiff,
        not_not] at hrB
      exact hrB
  have hAc_le_B : Ac.card ≤ B.card := by
    have hsum_le : Ac.card + Bc.card ≤ D₁.card := by
      calc Ac.card + Bc.card = (Ac.map eL).card + (Bc.map eR).card := by simp
        _ = (Ac.map eL ∪ Bc.map eR).card := (Finset.card_union_of_disjoint hAB_disj).symm
        _ ≤ D₁.card := Finset.card_le_card hAB_sub
    have hB_part : B.card + Bc.card = t - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
      have hle : B.card ≤ t - 1 := by
        calc B.card ≤ (Finset.univ : Finset (Fin (t - 1))).card := Finset.card_le_univ B
          _ = t - 1 := Fintype.card_fin _
      omega
    omega
  let ψ : Ac → B := fun x ↦ B.equivFin.symm (Fin.castLE hAc_le_B (Ac.equivFin x))
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦
    Ac.equivFin.injective (Fin.castLE_injective hAc_le_B (B.equivFin.symm.injective hxy))
  let φ : Fin k → Fin k' := fun i ↦
    if hi : i ∈ A then Fin.castAdd (t - 1) i
    else Fin.natAdd k (ψ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp only [φ, hi, hj, ↓reduceDIte] at hij
      exact Fin.castAdd_injective k (t - 1) hij
    · simp only [φ, hi, hj, ↓reduceDIte] at hij
      have h1 : (Fin.castAdd (t - 1) i).val < k := i.isLt
      have h2 : k ≤ (Fin.natAdd k
          (ψ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1).val :=
        Nat.le_add_right k _
      have hval := congrArg Fin.val hij
      omega
    · simp only [φ, hi, hj, ↓reduceDIte] at hij
      have h1 : k ≤ (Fin.natAdd k
          (ψ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1).val :=
        Nat.le_add_right k _
      have h2 : (Fin.castAdd (t - 1) j).val < k := j.isLt
      have hval := congrArg Fin.val hij
      omega
    · simp only [φ, hi, hj, ↓reduceDIte] at hij
      have hnat := Fin.natAdd_injective (t - 1) k hij
      exact congrArg Subtype.val (hψ_inj (Subtype.ext hnat))
  have hφ_mem : ∀ i, φ i ∈ G₁ := fun i ↦ by
    by_cases hi : i ∈ A
    · simp only [φ, hi, ↓reduceDIte]
      exact (Finset.mem_filter.mp hi).2
    · simp only [φ, hi, ↓reduceDIte]
      exact (Finset.mem_filter.mp (ψ ⟨i, _⟩).2).2
  have hφ_le : ∀ i, ℓ i ≤ ℓ' (φ i) := fun i ↦ by
    by_cases hi : i ∈ A
    · simp only [φ, hi, ↓reduceDIte, ℓ', Fin.addCases_left]
      exact le_rfl
    · simp only [φ, hi, ↓reduceDIte, ℓ', Fin.addCases_right]
      exact hℓ (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  let η : Fin k → Fin k' := fun j ↦ (G₂.equivFin.symm (Fin.castLE hG₂_card j)).1
  have hη_inj : Function.Injective η := fun a b hab ↦
    Fin.castLE_injective hG₂_card (G₂.equivFin.symm.injective (Subtype.ext hab))
  have hη_mem : ∀ j, η j ∈ G₂ := fun j ↦ (G₂.equivFin.symm (Fin.castLE hG₂_card j)).2
  have h_not_mem_inl : ∀ i, (.inl (φ i) : V') ∈ (Sᶜ : Set V') := fun i hin ↦ by
    have hD : φ i ∈ D₁ := Finset.mem_biUnion.mpr ⟨.inl (φ i), hin, Finset.mem_singleton_self _⟩
    exact (Finset.mem_sdiff.mp (hφ_mem i)).2 hD
  have h_not_mem_inr_inl : ∀ j, (.inr (.inl (η j)) : V') ∈ (Sᶜ : Set V') := fun j hin ↦ by
    have hD : η j ∈ D₂ :=
      Finset.mem_biUnion.mpr ⟨.inr (.inl (η j)), hin, Finset.mem_singleton_self _⟩
    exact (Finset.mem_sdiff.mp (hη_mem j)).2 hD
  have h_not_mem_inr_inr : ∀ (i : Fin k) (m : Fin (ℓ i)),
      (.inr (.inr ⟨φ i, Fin.castLE (hφ_le i) m⟩) : V') ∈ (Sᶜ : Set V') := fun i m hin ↦ by
    have hD : φ i ∈ D₁ := Finset.mem_biUnion.mpr
      ⟨.inr (.inr ⟨φ i, Fin.castLE (hφ_le i) m⟩), hin, Finset.mem_singleton_self _⟩
    exact (Finset.mem_sdiff.mp (hφ_mem i)).2 hD
  let mapV : Fin k ⊕ Fin k ⊕ (Σ i : Fin k, Fin (ℓ i)) → (Sᶜ : Set V')
    | .inl i => ⟨.inl (φ i), h_not_mem_inl i⟩
    | .inr (.inl j) => ⟨.inr (.inl (η j)), h_not_mem_inr_inl j⟩
    | .inr (.inr ⟨i, m⟩) => ⟨.inr (.inr ⟨φ i, Fin.castLE (hφ_le i) m⟩), h_not_mem_inr_inr i m⟩
  have hmap_inj : Function.Injective mapV := by
    rintro (i₁ | j₁ | ⟨i₁, m₁⟩) (i₂ | j₂ | ⟨i₂, m₂⟩) h
    · exact congrArg Sum.inl (hφ_inj (Sum.inl.inj (congrArg Subtype.val h)))
    · cases congrArg Subtype.val h
    · cases congrArg Subtype.val h
    · cases congrArg Subtype.val h
    · exact congrArg (Sum.inr ∘ Sum.inl)
        (hη_inj (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))))
    · cases congrArg Subtype.val h
    · cases congrArg Subtype.val h
    · cases congrArg Subtype.val h
    · have hp := Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h)))
      have hi : i₁ = i₂ := hφ_inj hp.1
      subst hi
      have hm : Fin.castLE (hφ_le i₁) m₁ = Fin.castLE (hφ_le i₁) m₂ := eq_of_heq hp.2
      rw [Fin.castLE_injective (hφ_le i₁) hm]
  refine ⟨⟨⟨mapV, fun {u v} huv ↦ ?_⟩, hmap_inj⟩⟩
  rcases u with i₁ | j₁ | ⟨i₁, m₁⟩ <;> rcases v with i₂ | j₂ | ⟨i₂, m₂⟩
  · simp at huv
  · simp [mapV]
  · simp only [bundledBipartiteGraph_adj] at huv
    subst huv
    simp [mapV]
  · simp [mapV]
  · simp at huv
  · simp at huv
  · simp only [bundledBipartiteGraph_adj] at huv
    subst huv
    simp [mapV]
  · simp at huv
  · simp at huv

/-- **Host-graph Ramsey arrowing (`prop:bundle-bounds`)**: for `1 ≤ k`, `1 ≤ t`, and `Antitone ℓ`,
the host graph $U_t$ obtained from `bundledBipartiteGraph` by adding `t - 1` extra stars of size
`ℓ ⟨0, hk⟩` is two-color edge-Ramsey for `(t K₂, bundledBipartiteGraph k ℓ)`. -/
theorem isEdgeRamsey₂_bundledHostGraph {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    {ℓ : Fin k → ℕ} (hℓ : Antitone ℓ) :
    (bundledBipartiteGraph (k + (t - 1))
      (Fin.addCases ℓ (fun _ : Fin (t - 1) ↦ ℓ ⟨0, hk⟩))).IsEdgeRamsey₂
      (cliqueUnion (fun _ : Fin t ↦ 2)) (bundledBipartiteGraph k ℓ) := by
  classical
  let k' := k + (t - 1)
  let ℓ' : Fin k' → ℕ := Fin.addCases ℓ (fun _ : Fin (t - 1) ↦ ℓ ⟨0, hk⟩)
  let U := bundledBipartiteGraph k' ℓ'
  rw [isEdgeRamsey₂_iff]
  intro C
  by_cases hred : cliqueUnion (fun _ : Fin t ↦ 2) ⊑ C.labelGraph 0
  · exact Or.inl hred
  · refine Or.inr ?_
    have hbip : (C.labelGraph 0).IsBipartite :=
      (isBipartite_bundledBipartiteGraph k' ℓ').of_hom (Hom.ofLE C.labelGraph_le)
    obtain ⟨S, hScov, hScard⟩ := hbip.exists_isVertexCover_card_lt_of_not_cliqueUnion_two hred
    have hS_le : S.card ≤ t - 1 := by omega
    have hsub := bundledBipartiteGraph_isContained_induce_compl hk ht hℓ S hS_le
    have hblue : U.induce (Sᶜ : Set _) ⊑ C.labelGraph 1 := by
      refine ⟨⟨⟨Subtype.val, fun {u v} huv ↦ ?_⟩, Subtype.val_injective⟩⟩
      have hUadj : U.Adj u.1 v.1 := huv
      have hnot0 : ¬ (C.labelGraph 0).Adj u.1 v.1 := fun h0 ↦ by
        rcases hScov h0 with hu | hv
        · exact u.2 hu
        · exact v.2 hv
      have hC_ne0 : C ⟨s(u.1, v.1), hUadj⟩ ≠ 0 := fun hC0 ↦
        hnot0 ((EdgeLabeling.labelGraph_adj u.1 v.1).mpr ⟨hUadj, hC0⟩)
      have hC1 : C ⟨s(u.1, v.1), hUadj⟩ = 1 := by omega
      exact (EdgeLabeling.labelGraph_adj u.1 v.1).mpr ⟨hUadj, hC1⟩
    exact hsub.trans hblue

/-- **Two-sided size Ramsey estimate for `bundledBipartiteGraph` (`prop:bundle-bounds`)**:
for `2 ≤ k`, `1 ≤ t`, and `Antitone ℓ`, setting `n = 2 * k + ∑ i, ℓ i`,
`(t - 1) * (k + ℓ ⟨0, hk0⟩) + n + k * (k - 2) ≤ sizeRamseyNumber₂ (t K₂) (B k ℓ)` and
`sizeRamseyNumber₂ (t K₂) (B k ℓ) ≤ n + (t - 1) * ℓ ⟨0, hk0⟩ + (k + t - 1) ^ 2 - 2 * k`. -/
theorem bundledBipartiteGraph_sizeRamsey_bounds {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    {ℓ : Fin k → ℕ} (hℓ : Antitone ℓ) :
    let n := 2 * k + ∑ i, ℓ i
    (t - 1) * (k + ℓ ⟨0, by omega⟩) + n + k * (k - 2) ≤
      sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) (bundledBipartiteGraph k ℓ) ∧
    sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) (bundledBipartiteGraph k ℓ) ≤
      n + (t - 1) * ℓ ⟨0, by omega⟩ + (k + t - 1) ^ 2 - 2 * k := by
  intro n
  have hk1 : 1 ≤ k := by omega
  have hB_ne : (bundledBipartiteGraph k ℓ).edgeSet.Nonempty :=
    ⟨s(.inl ⟨0, hk1⟩, .inr (.inl ⟨0, hk1⟩)), by simp⟩
  constructor
  · have hlow := mul_maxDegree_add_card_edgeFinset_le_sizeRamseyNumber₂
      (bundledBipartiteGraph k ℓ) hB_ne ht
    rw [maxDegree_bundledBipartiteGraph hk1 hℓ,
      card_edgeFinset_bundledBipartiteGraph_of_two_le hk ℓ] at hlow
    omega
  · let ℓ' : Fin (k + (t - 1)) → ℕ := Fin.addCases ℓ (fun _ : Fin (t - 1) ↦ ℓ ⟨0, hk1⟩)
    have hRamsey := isEdgeRamsey₂_bundledHostGraph hk1 ht hℓ
    have hup := sizeRamseyNumber₂_le_card_edgeFinset hRamsey
    rw [card_edgeFinset_bundledBipartiteGraph, Fin.sum_univ_add] at hup
    have hsum_left : ∑ i : Fin k, ℓ' (Fin.castAdd (t - 1) i) = ∑ i : Fin k, ℓ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ℓ']
    have hsum_right : ∑ r : Fin (t - 1), ℓ' (Fin.natAdd k r) = (t - 1) * ℓ ⟨0, hk1⟩ := by
      simp [ℓ']
    rw [hsum_left, hsum_right] at hup
    have hk_eq : k + (t - 1) = k + t - 1 := by omega
    have h2k_le : 2 * k ≤ n := by omega
    rw [hk_eq] at hup
    omega

end BundleBounds

/-! ### 4. Connected Bipartite Limit Classification and Problem 1 Corollary -/

section Classification

private lemma sum_ite_lt_eq (m a r : ℕ) (hr : r < m) :
    ∑ j : Fin m, (if j.val < r then a + 1 else a) = m * a + r := by
  have hsplit : ∀ j : Fin m, (if j.val < r then a + 1 else a) = a + if j.val < r then 1 else 0 :=
    fun j ↦ by split_ifs <;> rfl
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_boole, Nat.cast_id]
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.val < r) =
      Finset.univ.map (Fin.castLEEmb hr.le) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castLEEmb]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
  rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma overFin_bundledBipartiteGraph_props {k N : ℕ} (hk : 2 ≤ k) {ℓ : Fin k → ℕ}
    (hℓ : Antitone ℓ) (hN : 2 * k + ∑ i, ℓ i = N) :
    let hc : Fintype.card (Fin k ⊕ Fin k ⊕ (Σ i : Fin k, Fin (ℓ i))) = N :=
      (card_bundledBipartiteGraph k ℓ).trans hN
    let G := (bundledBipartiteGraph k ℓ).overFin hc
    G.Connected ∧ G.IsBipartite ∧ G.edgeSet.Nonempty ∧
      G.edgeSet.ncard = N + k * (k - 2) ∧
      (∀ [DecidableRel G.Adj], G.maxDegree = k + ℓ ⟨0, by omega⟩) ∧
      ((k + ℓ ⟨0, by omega⟩ : ℝ) / ((N + k * (k - 2) : ℕ) : ℝ) ≤ matchingSizeRamseyRatio G) ∧
      (∀ t : ℕ, 1 ≤ t → matchingSizeRamseyRatio G ≤
        ((N + (t - 1) * ℓ ⟨0, by omega⟩ + (k + t - 1) ^ 2 - 2 * k : ℕ) : ℝ) /
          ((t : ℝ) * ((N + k * (k - 2) : ℕ) : ℝ))) := by
  classical
  intro hc G
  let B := bundledBipartiteGraph k ℓ
  let iso : B ≃g G := B.overFinIso hc
  have hk1 : 1 ≤ k := by omega
  have hB_ne : B.edgeSet.Nonempty := ⟨s(.inl ⟨0, hk1⟩, .inr (.inl ⟨0, hk1⟩)), by simp [B]⟩
  have hB_card : B.edgeSet.ncard = N + k * (k - 2) := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_bundledBipartiteGraph_of_two_le hk ℓ, hN]
  have hG_conn : G.Connected := iso.connected_iff.mp (connected_bundledBipartiteGraph hk1 ℓ)
  have hG_bip : G.IsBipartite := (isBipartite_bundledBipartiteGraph k ℓ).of_hom iso.symm.toHom
  have hG_ne : G.edgeSet.Nonempty := by
    rcases hB_ne with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    exact ⟨s(iso u, iso v), iso.map_rel_iff.mpr he⟩
  have hG_card : G.edgeSet.ncard = N + k * (k - 2) := by
    rw [← hB_card, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr iso.mapEdgeSet).symm
  have hG_deg : ∀ [DecidableRel G.Adj], G.maxDegree = k + ℓ ⟨0, by omega⟩ := by
    intro _
    rw [iso.symm.maxDegree_eq, maxDegree_bundledBipartiteGraph hk1 hℓ]
  have hG_low : (k + ℓ ⟨0, by omega⟩ : ℝ) / ((N + k * (k - 2) : ℕ) : ℝ) ≤
      matchingSizeRamseyRatio G := by
    have hlow := maxDegree_div_card_edgeFinset_le_matchingSizeRamseyRatio G hG_ne
    have hfin : (#G.edgeFinset : ℝ) = ((N + k * (k - 2) : ℕ) : ℝ) := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset, hG_card]
    rw [hG_deg, hfin] at hlow
    exact_mod_cast hlow
  refine ⟨hG_conn, hG_bip, hG_ne, hG_card, hG_deg, hG_low, fun t ht ↦ ?_⟩
  have hle_div := matchingSizeRamseyRatio_le_div hB_ne ht
  have hsr_up := (bundledBipartiteGraph_sizeRamsey_bounds hk ht hℓ).2
  rw [hN] at hsr_up
  have hsr_up' : (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) B : ℝ) ≤
      ((N + (t - 1) * ℓ ⟨0, by omega⟩ + (k + t - 1) ^ 2 - 2 * k : ℕ) : ℝ) := by
    exact_mod_cast hsr_up
  have hN_pos : 0 < N + k * (k - 2) := by omega
  have hden_pos : (0 : ℝ) < (t : ℝ) * ((N + k * (k - 2) : ℕ) : ℝ) := by positivity
  rw [matchingSizeRamseyRatio_congr iso.symm]
  calc matchingSizeRamseyRatio B
      ≤ (sizeRamseyNumber₂ (cliqueUnion (fun _ : Fin t ↦ 2)) B : ℝ) /
          ((t : ℝ) * (B.edgeSet.ncard : ℝ)) := hle_div
    _ ≤ ((N + (t - 1) * ℓ ⟨0, by omega⟩ + (k + t - 1) ^ 2 - 2 * k : ℕ) : ℝ) /
          ((t : ℝ) * ((N + k * (k - 2) : ℕ) : ℝ)) := by
        rw [hB_card]
        exact div_le_div_of_nonneg_right hsr_up' hden_pos.le

private lemma natSqrt_real_bounds {N : ℕ} (hN : 4 ≤ N) :
    2 ≤ Nat.sqrt N ∧ (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) ∧
      Real.sqrt (N : ℝ) < (Nat.sqrt N : ℝ) + 1 ∧
      (Nat.sqrt N : ℝ) + 1 ≤ (3 / 2 : ℝ) * (Nat.sqrt N : ℝ) ∧
      (N : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (N : ℝ) := by
  have hq2 : 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have hq_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)
  have hq_lt : Real.sqrt (N : ℝ) < (Nat.sqrt N : ℝ) + 1 :=
    (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_sqrt' N)
  have hq_three_halves : (Nat.sqrt N : ℝ) + 1 ≤ (3 / 2 : ℝ) * (Nat.sqrt N : ℝ) := by
    have : (2 : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hq2
    linarith only [this]
  have hrpow : (N : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg N), inv_eq_one_div]
  exact ⟨hq2, hq_le, hq_lt, hq_three_halves, hrpow⟩

private def balanceSeq (k s ℓ₁ : ℕ) (i : Fin k) : ℕ :=
  let rem := s - ℓ₁
  let a := rem / (k - 1)
  let r := rem % (k - 1)
  if i.val = 0 then ℓ₁ else if i.val - 1 < r then a + 1 else a

private lemma balanceSeq_props {k s ℓ₁ : ℕ} (hk : 2 ≤ k) (h1 : ℓ₁ ≤ s) (h2 : s ≤ k * ℓ₁) :
    balanceSeq k s ℓ₁ ⟨0, by omega⟩ = ℓ₁ ∧
      Antitone (balanceSeq k s ℓ₁) ∧
      ∑ i : Fin k, balanceSeq k s ℓ₁ i = s := by
  let rem := s - ℓ₁
  let a := rem / (k - 1)
  let r := rem % (k - 1)
  have hdiv_mod : (k - 1) * a + r = rem := Nat.div_add_mod rem (k - 1)
  have hr_lt : r < k - 1 := Nat.mod_lt rem (by omega)
  have hrem_le : rem ≤ (k - 1) * ℓ₁ := by
    have hk_eq : k = 1 + (k - 1) := by omega
    have hk1 : k * ℓ₁ = ℓ₁ + (k - 1) * ℓ₁ := by
      conv_lhs => rw [hk_eq, add_mul, one_mul]
    omega
  have ha_le : a ≤ ℓ₁ := by
    by_contra! hlt
    have : (k - 1) * ℓ₁ < (k - 1) * a := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    omega
  have ha1_le : r > 0 → a + 1 ≤ ℓ₁ := fun hr ↦ by
    by_contra! hlt
    have : (k - 1) * ℓ₁ ≤ (k - 1) * a := Nat.mul_le_mul_left (k - 1) (by omega)
    omega
  refine ⟨by simp [balanceSeq], fun i j hij ↦ ?_, ?_⟩
  · have hij_val : i.val ≤ j.val := hij
    dsimp only [balanceSeq]
    change (if j.val = 0 then ℓ₁ else if j.val - 1 < r then a + 1 else a) ≤
        if i.val = 0 then ℓ₁ else if i.val - 1 < r then a + 1 else a
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · simp [hi0, hj0]
      · simp only [hi0, ↓reduceIte, hj0]
        split_ifs with hjr
        · exact ha1_le (by omega)
        · exact ha_le
    · have hj0 : j.val ≠ 0 := by omega
      have hij_sub : i.val - 1 ≤ j.val - 1 := by omega
      simp only [hi0, ↓reduceIte, hj0]
      split_ifs <;> omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hm1 : m = k - 1 := by omega
    subst hm1
    have hcast : ∑ i : Fin k, balanceSeq k s ℓ₁ i =
        ∑ i : Fin ((k - 1) + 1), balanceSeq k s ℓ₁ (i.cast hm.symm) :=
      Fintype.sum_equiv (finCongr hm) _ _ fun _ ↦ rfl
    rw [hcast, Fin.sum_univ_succ]
    have h0 : balanceSeq k s ℓ₁ ((0 : Fin ((k - 1) + 1)).cast hm.symm) = ℓ₁ := by
      simp [balanceSeq]
    have hsucc : ∑ j : Fin (k - 1), balanceSeq k s ℓ₁ (j.succ.cast hm.symm) =
        (k - 1) * a + r := by
      have heq : ∀ j : Fin (k - 1),
          balanceSeq k s ℓ₁ (j.succ.cast hm.symm) = if j.val < r then a + 1 else a :=
        fun j ↦ by simp [balanceSeq]; rfl
      simp_rw [heq]
      exact sum_ite_lt_eq (k - 1) a r hr_lt
    rw [h0, hsucc, hdiv_mod]
    omega

/-- **Connected bipartite limit classification, case $\alpha \in (0, 1]$
(`thm:connected-classification`)**: there exist `N₀ : ℕ`, `C > 0`, and a family of graphs
`G : ∀ N : ℕ, SimpleGraph (Fin N)` such that for all `N ≥ N₀`, `G N` is connected, bipartite,
and nonempty, with `|E(G N)| = N + O_α(1)`, `Δ(G N) = α * N + O_α(1)`, and
`|sri(G N) - α| ≤ C * N ^ (-1/2)`, so `sri(G N) → α`. -/
theorem exists_connected_isBipartite_tendsto_of_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ (N₀ : ℕ) (C : ℝ) (G : ∀ N : ℕ, SimpleGraph (Fin N)),
      0 < C ∧
      (∀ N, N₀ ≤ N →
        (G N).Connected ∧ (G N).IsBipartite ∧ (G N).edgeSet.Nonempty ∧
        |((G N).edgeSet.ncard : ℝ) - N| ≤ C ∧
        (∀ [DecidableRel (G N).Adj], |((G N).maxDegree : ℝ) - α * N| ≤ C) ∧
        |matchingSizeRamseyRatio (G N) - α| ≤ C * (N : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 α) := by
  classical
  rcases hα with ⟨hα_pos, hα_le⟩
  let k : ℕ := Nat.ceil (1 / α) + 2
  have hk2 : 2 ≤ k := by omega
  have hk_mul : 1 + 2 * α ≤ (k : ℝ) * α := by
    have hceil : 1 / α ≤ (Nat.ceil (1 / α) : ℝ) := Nat.le_ceil _
    have hmul : 1 ≤ (Nat.ceil (1 / α) : ℝ) * α := by
      calc (1 : ℝ) = (1 / α) * α := (div_mul_cancel₀ 1 hα_pos.ne').symm
        _ ≤ (Nat.ceil (1 / α) : ℝ) * α := mul_le_mul_of_nonneg_right hceil hα_pos.le
    have hcast : (k : ℝ) = (Nat.ceil (1 / α) : ℝ) + 2 := by push_cast [k]; rfl
    calc (1 : ℝ) + 2 * α ≤ (Nat.ceil (1 / α) : ℝ) * α + 2 * α := by linarith only [hmul]
      _ = ((Nat.ceil (1 / α) : ℝ) + 2) * α := by ring
      _ = (k : ℝ) * α := by rw [← hcast]
  let N₀ : ℕ := max 4 (2 * k + Nat.ceil ((k : ℝ) / (2 * α)) + 1)
  have hℓ_props : ∀ N : ℕ, N₀ ≤ N →
      Nat.floor (α * ((N - 2 * k : ℕ) : ℝ)) ≤ N - 2 * k ∧
      N - 2 * k ≤ k * Nat.floor (α * ((N - 2 * k : ℕ) : ℝ)) := fun N hN ↦ by
    set s := N - 2 * k
    set ℓ₁ := Nat.floor (α * (s : ℝ))
    have hs_ge : (k : ℝ) / (2 * α) ≤ s := by
      have hceil : Nat.ceil ((k : ℝ) / (2 * α)) ≤ s := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h2αs : (k : ℝ) ≤ 2 * α * (s : ℝ) := by
      have := mul_le_mul_of_nonneg_left hs_ge (by positivity : 0 ≤ 2 * α)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hℓ₁_le : ℓ₁ ≤ s := Nat.floor_le_of_le (by
      calc α * (s : ℝ) ≤ 1 * (s : ℝ) := mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg s)
        _ = s := one_mul _)
    have hs_lt_real : (s : ℝ) < (k : ℝ) * (ℓ₁ : ℝ) := by
      have hfl : α * (s : ℝ) - 1 < (ℓ₁ : ℝ) := Nat.sub_one_lt_floor _
      have hmul : (k : ℝ) * (α * (s : ℝ) - 1) < (k : ℝ) * (ℓ₁ : ℝ) :=
        mul_lt_mul_of_pos_left hfl (by positivity)
      have hk_diff : (s : ℝ) ≤ (k : ℝ) * (α * (s : ℝ) - 1) := by
        have h1 : (1 + 2 * α) * (s : ℝ) ≤ (k : ℝ) * α * (s : ℝ) :=
          mul_le_mul_of_nonneg_right hk_mul (Nat.cast_nonneg s)
        linarith only [h1, h2αs]
      exact hk_diff.trans_lt hmul
    exact ⟨hℓ₁_le, Nat.le_of_lt (by exact_mod_cast hs_lt_real)⟩
  let mkℓ : ℕ → Fin k → ℕ := fun N ↦
    balanceSeq k (N - 2 * k) (Nat.floor (α * ((N - 2 * k : ℕ) : ℝ)))
  have mkℓ_sum : ∀ N, N₀ ≤ N → 2 * k + ∑ i, mkℓ N i = N := fun N hN ↦ by
    have hN2k : 2 * k ≤ N := by omega
    have h := (balanceSeq_props hk2 (hℓ_props N hN).1 (hℓ_props N hN).2).2.2
    change ∑ i : Fin k, mkℓ N i = N - 2 * k at h
    omega
  let G : ∀ N : ℕ, SimpleGraph (Fin N) := fun N ↦
    if hN : N₀ ≤ N then
      (bundledBipartiteGraph k (mkℓ N)).overFin
        ((card_bundledBipartiteGraph k (mkℓ N)).trans (mkℓ_sum N hN))
    else ⊥
  let C : ℝ := max (3 * (k : ℝ) + 1 + (k : ℝ) * ((k : ℝ) - 2)) (3 / 2 + ((k : ℝ) + 1) ^ 2)
  have hC_pos : 0 < C :=
    (by positivity : (0 : ℝ) < 3 / 2 + ((k : ℝ) + 1) ^ 2).trans_le (le_max_right _ _)
  have hmain : ∀ N, N₀ ≤ N →
      (G N).Connected ∧ (G N).IsBipartite ∧ (G N).edgeSet.Nonempty ∧
      |((G N).edgeSet.ncard : ℝ) - N| ≤ C ∧
      (∀ [DecidableRel (G N).Adj], |((G N).maxDegree : ℝ) - α * N| ≤ C) ∧
      |matchingSizeRamseyRatio (G N) - α| ≤ C * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro N hN
    have hbp := balanceSeq_props hk2 (hℓ_props N hN).1 (hℓ_props N hN).2
    have hG_eq : G N = (bundledBipartiteGraph k (mkℓ N)).overFin
        ((card_bundledBipartiteGraph k (mkℓ N)).trans (mkℓ_sum N hN)) := by
      simp only [G, hN, ↓reduceDIte]
    obtain ⟨hconn, hbip, hne, hcard, hdeg, hlow, hup⟩ :=
      overFin_bundledBipartiteGraph_props hk2 hbp.2.1 (mkℓ_sum N hN)
    rw [← hG_eq] at hconn hbip hne hcard hdeg hlow hup
    have hk_sub : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk2]; norm_num
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hkk2_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 2) :=
      mul_nonneg (by positivity) (by linarith only [hk_real])
    have hden_eq : ((N + k * (k - 2) : ℕ) : ℝ) = (N : ℝ) + (k : ℝ) * ((k : ℝ) - 2) := by
      push_cast; rw [hk_sub]
    have hℓ₀_eq : mkℓ N ⟨0, by omega⟩ = Nat.floor (α * ((N - 2 * k : ℕ) : ℝ)) := hbp.1
    have hN2k : 2 * k ≤ N := by omega
    have hs_cast : ((N - 2 * k : ℕ) : ℝ) = (N : ℝ) - 2 * (k : ℝ) := by
      rw [Nat.cast_sub hN2k]; push_cast; rfl
    have hfl_le : (mkℓ N ⟨0, by omega⟩ : ℝ) ≤ α * ((N : ℝ) - 2 * (k : ℝ)) := by
      rw [hℓ₀_eq, ← hs_cast]; exact Nat.floor_le (by positivity)
    have hfl_gt : α * ((N : ℝ) - 2 * (k : ℝ)) - 1 < (mkℓ N ⟨0, by omega⟩ : ℝ) := by
      rw [hℓ₀_eq, ← hs_cast]; exact Nat.sub_one_lt_floor _
    have hC1 : (3 : ℝ) * (k : ℝ) + 1 + (k : ℝ) * ((k : ℝ) - 2) ≤ C := le_max_left _ _
    have hC2 : (3 / 2 : ℝ) + ((k : ℝ) + 1) ^ 2 ≤ C := le_max_right _ _
    have hedge_abs : |((G N).edgeSet.ncard : ℝ) - (N : ℝ)| ≤ C := by
      rw [hcard, hden_eq, show (N : ℝ) + (k : ℝ) * ((k : ℝ) - 2) - (N : ℝ) =
        (k : ℝ) * ((k : ℝ) - 2) by ring, abs_of_nonneg hkk2_nn]
      linarith only [hk_real, hC1]
    have hdeg_abs : ∀ [DecidableRel (G N).Adj], |((G N).maxDegree : ℝ) - α * (N : ℝ)| ≤ C := by
      intro _
      rw [hdeg, abs_le]
      push_cast
      have h2kα : 2 * (k : ℝ) * α ≤ 2 * (k : ℝ) :=
        mul_le_of_le_one_right (by positivity) hα_le
      have h0 : 0 ≤ 2 * (k : ℝ) * α := by positivity
      exact ⟨by linarith only [hfl_gt, h2kα, hk_real, hkk2_nn, hC1],
        by linarith only [hfl_le, h0, hkk2_nn, hC1]⟩
    have hsqrt := natSqrt_real_bounds (by omega : 4 ≤ N)
    set q := Nat.sqrt N
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hratio_abs : |matchingSizeRamseyRatio (G N) - α| ≤ C * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [abs_le, hsqrt.2.2.2.2]
      constructor
      · have hden_pos : (0 : ℝ) < (N : ℝ) + (k : ℝ) * ((k : ℝ) - 2) := by positivity
        have hN_le_den : (N : ℝ) ≤ (N : ℝ) + (k : ℝ) * ((k : ℝ) - 2) := by
          linarith only [hkk2_nn]
        have hαkk2 : α * ((k : ℝ) * ((k : ℝ) - 2)) ≤ (k : ℝ) * ((k : ℝ) - 2) :=
          mul_le_of_le_one_left hkk2_nn hα_le
        have h2kα : 2 * (k : ℝ) * α ≤ 2 * (k : ℝ) :=
          mul_le_of_le_one_right (by positivity) hα_le
        have hnum : α * ((N : ℝ) + (k : ℝ) * ((k : ℝ) - 2)) -
            ((k : ℝ) + (mkℓ N ⟨0, by omega⟩ : ℝ)) ≤ C := by
          linarith only [hfl_gt, hαkk2, h2kα, hk_real, hC1]
        have h1 : α - ((k : ℝ) + (mkℓ N ⟨0, by omega⟩ : ℝ)) /
            ((N : ℝ) + (k : ℝ) * ((k : ℝ) - 2)) =
            (α * ((N : ℝ) + (k : ℝ) * ((k : ℝ) - 2)) -
              ((k : ℝ) + (mkℓ N ⟨0, by omega⟩ : ℝ))) /
              ((N : ℝ) + (k : ℝ) * ((k : ℝ) - 2)) := by
          field_simp
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
        have hsqrt_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
          calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith only [hN1])
            _ = N := Real.sqrt_sq (Nat.cast_nonneg N)
        have hdiff : α - ((k : ℝ) + (mkℓ N ⟨0, by omega⟩ : ℝ)) /
            ((N : ℝ) + (k : ℝ) * ((k : ℝ) - 2)) ≤ C / Real.sqrt (N : ℝ) := by
          rw [h1]
          exact ((div_le_div_of_nonneg_right hnum hden_pos.le).trans
            (div_le_div_of_nonneg_left hC_pos.le hN_pos hN_le_den)).trans
            (div_le_div_of_nonneg_left hC_pos.le (Real.sqrt_pos.mpr hN_pos) hsqrt_le_N)
        rw [hden_eq] at hlow
        linarith only [hdiff, hlow,
          show C * (1 / Real.sqrt (N : ℝ)) = C / Real.sqrt (N : ℝ) by ring]
      · have hup_q := hup q (by omega : 1 ≤ q)
        have hden_ge : (q : ℝ) * (N : ℝ) ≤ (q : ℝ) * ((N : ℝ) + (k : ℝ) * ((k : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hkk2_nn]) hq_pos.le
        have hℓ_bound : (mkℓ N ⟨0, by omega⟩ : ℝ) ≤ α * (N : ℝ) := by
          have : 0 ≤ 2 * (k : ℝ) * α := by positivity
          linarith only [hfl_le, this]
        have h2k_le : 2 * k ≤ N + (q - 1) * mkℓ N ⟨0, by omega⟩ + (k + q - 1) ^ 2 := by omega
        have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
        have hkq_sub : ((k + q - 1 : ℕ) : ℝ) = (k : ℝ) + (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k + q)]; push_cast; rfl
        have hnum_cast : ((N + (q - 1) * mkℓ N ⟨0, by omega⟩ +
            (k + q - 1) ^ 2 - 2 * k : ℕ) : ℝ) ≤
            (N : ℝ) + (q : ℝ) * α * (N : ℝ) + ((k : ℝ) + (q : ℝ)) ^ 2 := by
          rw [Nat.cast_sub h2k_le]
          push_cast
          rw [hq_sub, hkq_sub]
          have hsq : ((k : ℝ) + (q : ℝ) - 1) ^ 2 ≤ ((k : ℝ) + (q : ℝ)) ^ 2 := by
            have h0 : 0 ≤ (k : ℝ) + (q : ℝ) - 1 := by linarith only [hk_real, hq_pos]
            nlinarith only [h0]
          have h1 : ((q : ℝ) - 1) * (mkℓ N ⟨0, by omega⟩ : ℝ) ≤ (q : ℝ) * (α * (N : ℝ)) := by
            have hq_m1 : (q : ℝ) - 1 ≤ q := by linarith only []
            have hq1_nn : 0 ≤ (q : ℝ) - 1 := by
              have : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
              linarith only [this]
            calc ((q : ℝ) - 1) * (mkℓ N ⟨0, by omega⟩ : ℝ)
                ≤ ((q : ℝ) - 1) * (α * (N : ℝ)) := mul_le_mul_of_nonneg_left hℓ_bound hq1_nn
              _ ≤ (q : ℝ) * (α * (N : ℝ)) := mul_le_mul_of_nonneg_right hq_m1 (by positivity)
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith only [hsq, h1, hk0]
        rw [hden_eq] at hup_q
        have hrat1 : matchingSizeRamseyRatio (G N) ≤
            α + 1 / (q : ℝ) + ((k : ℝ) + (q : ℝ)) ^ 2 / ((q : ℝ) * (N : ℝ)) := by
          calc matchingSizeRamseyRatio (G N)
              ≤ ((N + (q - 1) * mkℓ N ⟨0, by omega⟩ + (k + q - 1) ^ 2 - 2 * k : ℕ) : ℝ) /
                    ((q : ℝ) * ((N : ℝ) + (k : ℝ) * ((k : ℝ) - 2))) := hup_q
            _ ≤ ((N : ℝ) + (q : ℝ) * α * (N : ℝ) + ((k : ℝ) + (q : ℝ)) ^ 2) /
                  ((q : ℝ) * ((N : ℝ) + (k : ℝ) * ((k : ℝ) - 2))) :=
                  div_le_div_of_nonneg_right hnum_cast (by positivity)
            _ ≤ ((N : ℝ) + (q : ℝ) * α * (N : ℝ) + ((k : ℝ) + (q : ℝ)) ^ 2) /
                  ((q : ℝ) * (N : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
            _ = α + 1 / (q : ℝ) + ((k : ℝ) + (q : ℝ)) ^ 2 / ((q : ℝ) * (N : ℝ)) := by
                  field_simp; ring
        have hkq_mul : ((k : ℝ) + (q : ℝ)) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 := by
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
          have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hkq_le : (k : ℝ) + (q : ℝ) ≤ ((k : ℝ) + 1) * (q : ℝ) := by
            nlinarith only [hq1, hk_nn]
          have hkq_nn : 0 ≤ (k : ℝ) + (q : ℝ) := by positivity
          rw [show ((k : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 = (((k : ℝ) + 1) * (q : ℝ)) ^ 2 by ring]
          nlinarith only [hkq_le, hkq_nn]
        have hterm1 : 1 / (q : ℝ) ≤ (3 / 2 : ℝ) / Real.sqrt (N : ℝ) := by
          have hle : Real.sqrt (N : ℝ) ≤ (3 / 2 : ℝ) * (q : ℝ) :=
            hsqrt.2.2.1.le.trans hsqrt.2.2.2.1
          rw [div_le_div_iff₀ hq_pos (Real.sqrt_pos.mpr hN_pos)]
          linarith only [hle]
        have hterm2 : ((k : ℝ) + (q : ℝ)) ^ 2 / ((q : ℝ) * (N : ℝ)) ≤
            ((k : ℝ) + 1) ^ 2 / Real.sqrt (N : ℝ) := by
          calc ((k : ℝ) + (q : ℝ)) ^ 2 / ((q : ℝ) * (N : ℝ))
              ≤ (((k : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2) / ((q : ℝ) * (N : ℝ)) :=
                div_le_div_of_nonneg_right hkq_mul (by positivity)
            _ = ((k : ℝ) + 1) ^ 2 * (q : ℝ) / (N : ℝ) := by field_simp
            _ ≤ ((k : ℝ) + 1) ^ 2 * Real.sqrt (N : ℝ) / (N : ℝ) := by
                gcongr; exact hsqrt.2.1
            _ = ((k : ℝ) + 1) ^ 2 / Real.sqrt (N : ℝ) := by
                field_simp
                rw [Real.sq_sqrt (Nat.cast_nonneg N)]
        have hsum_terms : 1 / (q : ℝ) + ((k : ℝ) + (q : ℝ)) ^ 2 / ((q : ℝ) * (N : ℝ)) ≤
            C * (1 / Real.sqrt (N : ℝ)) := by
          calc 1 / (q : ℝ) + ((k : ℝ) + (q : ℝ)) ^ 2 / ((q : ℝ) * (N : ℝ))
              ≤ (3 / 2 : ℝ) / Real.sqrt (N : ℝ) + ((k : ℝ) + 1) ^ 2 / Real.sqrt (N : ℝ) :=
                add_le_add hterm1 hterm2
            _ = ((3 / 2 : ℝ) + ((k : ℝ) + 1) ^ 2) * (1 / Real.sqrt (N : ℝ)) := by ring
            _ ≤ C * (1 / Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_right hC2 (by positivity)
        linarith only [hrat1, hsum_terms]
    exact ⟨hconn, hbip, hne, hedge_abs, hdeg_abs, hratio_abs⟩
  refine ⟨N₀, C, G, hC_pos, hmain, ?_⟩
  have htend0 : Filter.Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (-(1 / 2 : ℝ)))
      Filter.atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at htend0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend0
  filter_upwards [eventually_ge_atTop N₀] with N hN
  exact (hmain N hN).2.2.2.2.2

/-- **Connected bipartite limit classification, case $\alpha = 0$
(`thm:connected-classification`)**: there exist `C > 0` and a family
`G : ∀ N : ℕ, SimpleGraph (Fin N)` such that for all `N ≥ 4`, `G N` is connected, bipartite, and
nonempty, with `(G N).edgeSet.ncard ≤ 2 * N`, `(G N).maxDegree ≤ 2 * Real.sqrt N + 2`, and
`(G N).matchingSizeRamseyRatio ≤ C * N ^ (-1/2)`, so `sri(G N) → 0`. -/
theorem exists_connected_isBipartite_tendsto_zero :
    ∃ (C : ℝ) (G : ∀ N : ℕ, SimpleGraph (Fin N)),
      0 < C ∧
      (∀ N, 4 ≤ N →
        (G N).Connected ∧ (G N).IsBipartite ∧ (G N).edgeSet.Nonempty ∧
        (G N).edgeSet.ncard ≤ 2 * N ∧
        (∀ [DecidableRel (G N).Adj], ((G N).maxDegree : ℝ) ≤ 2 * Real.sqrt (N : ℝ) + 2) ∧
        matchingSizeRamseyRatio (G N) ≤ C * (N : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 0) := by
  classical
  let mkℓ₀ : ∀ N : ℕ, Fin (Nat.sqrt N) → ℕ := fun N i ↦
    let q := Nat.sqrt N
    let s := N - 2 * q
    if i.val < s % q then s / q + 1 else s / q
  have mkℓ₀_anti : ∀ N, Antitone (mkℓ₀ N) := fun N i j hij ↦ by
    dsimp only [mkℓ₀]
    have hij_val : i.val ≤ j.val := hij
    split_ifs <;> omega
  have hq_sq_le : ∀ N, 4 ≤ N → 2 ≤ Nat.sqrt N ∧ 2 * Nat.sqrt N ≤ N := fun N hN ↦ by
    have hq2 : 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    exact ⟨hq2, (Nat.mul_le_mul_right _ hq2).trans hsq⟩
  have mkℓ₀_sum : ∀ N, 4 ≤ N → 2 * Nat.sqrt N + ∑ i, mkℓ₀ N i = N := fun N hN ↦ by
    obtain ⟨hq2, h2q⟩ := hq_sq_le N hN
    set q := Nat.sqrt N
    set s := N - 2 * q
    have hr_lt : s % q < q := Nat.mod_lt s (by omega)
    have hdiv_mod : q * (s / q) + s % q = s := Nat.div_add_mod s q
    rw [sum_ite_lt_eq q (s / q) (s % q) hr_lt, hdiv_mod]
    omega
  have mkℓ₀_head_le : ∀ N (hN : 4 ≤ N),
      mkℓ₀ N ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (hq_sq_le N hN).1⟩ ≤ Nat.sqrt N :=
    fun N hN ↦ by
    obtain ⟨hq2, h2q⟩ := hq_sq_le N hN
    let q := Nat.sqrt N
    let s := N - 2 * q
    have hdiv_mod : q * (s / q) + s % q = s := Nat.div_add_mod s q
    have hlt_succ : N < (q + 1) * (q + 1) := Nat.lt_succ_sqrt N
    have hs_le : s ≤ q * q := by
      have : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
      omega
    change (if (0 : ℕ) < s % q then s / q + 1 else s / q) ≤ q
    split_ifs with hr
    · have ha_lt : s / q < q := by
        by_contra! hle
        have : q * q ≤ q * (s / q) := Nat.mul_le_mul_left q hle
        omega
      omega
    · have ha_le : s / q ≤ q := by
        by_contra! hlt
        have : q * q < q * (s / q) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        omega
      omega
  let G : ∀ N : ℕ, SimpleGraph (Fin N) := fun N ↦
    if hN : 4 ≤ N then
      (bundledBipartiteGraph (Nat.sqrt N) (mkℓ₀ N)).overFin
        ((card_bundledBipartiteGraph (Nat.sqrt N) (mkℓ₀ N)).trans (mkℓ₀_sum N hN))
    else ⊥
  have hmain : ∀ N, 4 ≤ N →
      (G N).Connected ∧ (G N).IsBipartite ∧ (G N).edgeSet.Nonempty ∧
      (G N).edgeSet.ncard ≤ 2 * N ∧
      (∀ [DecidableRel (G N).Adj], ((G N).maxDegree : ℝ) ≤ 2 * Real.sqrt (N : ℝ) + 2) ∧
      matchingSizeRamseyRatio (G N) ≤ (9 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro N hN
    obtain ⟨hq2, _⟩ := hq_sq_le N hN
    have hG_eq : G N = (bundledBipartiteGraph N.sqrt (mkℓ₀ N)).overFin
        ((card_bundledBipartiteGraph N.sqrt (mkℓ₀ N)).trans (mkℓ₀_sum N hN)) := by
      simp only [G, hN, ↓reduceDIte]
    obtain ⟨hconn, hbip, hne, hcard, hdeg, _, hup⟩ :=
      overFin_bundledBipartiteGraph_props hq2 (mkℓ₀_anti N) (mkℓ₀_sum N hN)
    rw [← hG_eq] at hconn hbip hne hcard hdeg hup
    have hq_sq : N.sqrt * N.sqrt ≤ N := Nat.sqrt_le N
    have hcard_le : (G N).edgeSet.ncard ≤ 2 * N := by
      rw [hcard]
      have h1 : N.sqrt * (N.sqrt - 2) ≤ N.sqrt * N.sqrt :=
        Nat.mul_le_mul_left N.sqrt (Nat.sub_le N.sqrt 2)
      omega
    have hhead : mkℓ₀ N ⟨0, by omega⟩ ≤ N.sqrt := mkℓ₀_head_le N hN
    have hsqrt := natSqrt_real_bounds hN
    have hdeg_le : ∀ [DecidableRel (G N).Adj],
        ((G N).maxDegree : ℝ) ≤ 2 * Real.sqrt (N : ℝ) + 2 := fun {_} ↦ by
      rw [hdeg]
      have hreal : ((N.sqrt + mkℓ₀ N ⟨0, by omega⟩ : ℕ) : ℝ) ≤ 2 * (N.sqrt : ℝ) := by
        exact_mod_cast (by omega : N.sqrt + mkℓ₀ N ⟨0, by omega⟩ ≤ 2 * N.sqrt)
      linarith only [hreal, hsqrt.2.1]
    have hratio_le : matchingSizeRamseyRatio (G N) ≤ (9 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hup_q := hup N.sqrt (by omega : 1 ≤ N.sqrt)
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hq_pos : (0 : ℝ) < N.sqrt := by exact_mod_cast (by omega : 0 < N.sqrt)
      have hnum_nat : N + (N.sqrt - 1) * mkℓ₀ N ⟨0, by omega⟩ +
          (N.sqrt + N.sqrt - 1) ^ 2 - 2 * N.sqrt ≤ 6 * N := by
        have h1 : (N.sqrt - 1) * mkℓ₀ N ⟨0, by omega⟩ ≤ N.sqrt * N.sqrt :=
          (Nat.mul_le_mul_right _ (Nat.sub_le N.sqrt 1)).trans (Nat.mul_le_mul_left N.sqrt hhead)
        have h2 : (N.sqrt + N.sqrt - 1) ^ 2 ≤ 4 * (N.sqrt * N.sqrt) := by
          calc (N.sqrt + N.sqrt - 1) ^ 2 ≤ (2 * N.sqrt) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ = 4 * (N.sqrt * N.sqrt) := by ring
        omega
      have hnum_real : ((N + (N.sqrt - 1) * mkℓ₀ N ⟨0, by omega⟩ +
          (N.sqrt + N.sqrt - 1) ^ 2 - 2 * N.sqrt : ℕ) : ℝ) ≤ 6 * (N : ℝ) := by
        exact_mod_cast hnum_nat
      have hq2_sub : ((N.sqrt - 2 : ℕ) : ℝ) = (N.sqrt : ℝ) - 2 := by
        rw [Nat.cast_sub hq2]; norm_num
      have hq_real2 : (2 : ℝ) ≤ N.sqrt := by exact_mod_cast hq2
      have hqq2_nn : 0 ≤ (N.sqrt : ℝ) * ((N.sqrt : ℝ) - 2) :=
        mul_nonneg hq_pos.le (by linarith only [hq_real2])
      have hden_eq : ((N + N.sqrt * (N.sqrt - 2) : ℕ) : ℝ) =
          (N : ℝ) + (N.sqrt : ℝ) * ((N.sqrt : ℝ) - 2) := by
        push_cast; rw [hq2_sub]
      have hden_ge : (N.sqrt : ℝ) * (N : ℝ) ≤
          (N.sqrt : ℝ) * ((N + N.sqrt * (N.sqrt - 2) : ℕ) : ℝ) := by
        rw [hden_eq]
        exact mul_le_mul_of_nonneg_left (by linarith only [hqq2_nn]) hq_pos.le
      have hrat_q : matchingSizeRamseyRatio (G N) ≤ 6 / (N.sqrt : ℝ) := by
        calc matchingSizeRamseyRatio (G N)
            ≤ ((N + (N.sqrt - 1) * mkℓ₀ N ⟨0, by omega⟩ +
                (N.sqrt + N.sqrt - 1) ^ 2 - 2 * N.sqrt : ℕ) : ℝ) /
                  ((N.sqrt : ℝ) * ((N + N.sqrt * (N.sqrt - 2) : ℕ) : ℝ)) := hup_q
          _ ≤ (6 * (N : ℝ)) / ((N.sqrt : ℝ) * ((N + N.sqrt * (N.sqrt - 2) : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_right hnum_real (by positivity)
          _ ≤ (6 * (N : ℝ)) / ((N.sqrt : ℝ) * (N : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
          _ = 6 / (N.sqrt : ℝ) := by field_simp
      have hq_sqrt : 6 / (N.sqrt : ℝ) ≤ 9 / Real.sqrt (N : ℝ) := by
        have hle : Real.sqrt (N : ℝ) ≤ (3 / 2 : ℝ) * (N.sqrt : ℝ) :=
          hsqrt.2.2.1.le.trans hsqrt.2.2.2.1
        rw [div_le_div_iff₀ hq_pos (Real.sqrt_pos.mpr hN_pos)]
        linarith only [hle]
      rw [hsqrt.2.2.2.2]
      linarith only [hrat_q, hq_sqrt,
        show (9 : ℝ) * (1 / Real.sqrt (N : ℝ)) = 9 / Real.sqrt (N : ℝ) by ring]
    exact ⟨hconn, hbip, hne, hcard_le, hdeg_le, hratio_le⟩
  refine ⟨9, G, by norm_num, hmain, ?_⟩
  have htend0 : Filter.Tendsto (fun N : ℕ ↦ (9 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)))
      Filter.atTop (𝓝 ((9 : ℝ) * 0)) :=
    tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at htend0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0 ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with N hN
    exact (matchingSizeRamseyRatio_mem_Icc (hmain N hN).2.2.1).1
  · filter_upwards [eventually_ge_atTop 4] with N hN
    exact (hmain N hN).2.2.2.2.2

/-- **Connected bipartite limit classification (`thm:connected-classification`)**: for every
`α ∈ Set.Icc (0 : ℝ) 1`, there exist `N₀ : ℕ` and a family `G : ∀ N : ℕ, SimpleGraph (Fin N)` of
connected bipartite nonempty graphs for `N ≥ N₀` such that `(G N).matchingSizeRamseyRatio → α`
as `N → ∞`. -/
theorem thm_connected_classification {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (N₀ : ℕ) (G : ∀ N : ℕ, SimpleGraph (Fin N)),
      (∀ N, N₀ ≤ N → (G N).Connected ∧ (G N).IsBipartite ∧ (G N).edgeSet.Nonempty) ∧
      Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 α) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hpos
  · obtain ⟨_, G, _, hmain, htend⟩ := exists_connected_isBipartite_tendsto_zero
    exact ⟨4, G, fun N hN ↦ ⟨(hmain N hN).1, (hmain N hN).2.1, (hmain N hN).2.2.1⟩, htend⟩
  · obtain ⟨N₀, _, G, _, hmain, htend⟩ :=
      exists_connected_isBipartite_tendsto_of_mem_Ioc ⟨hpos, hα.2⟩
    exact ⟨N₀, G, fun N hN ↦ ⟨(hmain N hN).1, (hmain N hN).2.1, (hmain N hN).2.2.1⟩, htend⟩

/-- **Asymptotic connected answer to Erdős–Faudree Problem 1 (`cor:connected-one`)**: there exists
a family `G : ∀ N : ℕ, SimpleGraph (Fin N)` such that for all `N ≥ 4`, `G N` is connected,
bipartite, and nonempty, `(G N).edgeSet.ncard = N`, `(G N).maxDegree = N - 2 < N - 1`, and
`(G N).matchingSizeRamseyRatio → 1` as `N → ∞`. -/
theorem cor_connected_one :
    ∃ G : ∀ N : ℕ, SimpleGraph (Fin N),
      (∀ N, 4 ≤ N →
        (G N).Connected ∧ (G N).IsBipartite ∧ (G N).edgeSet.Nonempty ∧
        (G N).edgeSet.ncard = N ∧
        (∀ [DecidableRel (G N).Adj], (G N).maxDegree = N - 2 ∧ (G N).maxDegree < N - 1)) ∧
      Filter.Tendsto (fun N ↦ matchingSizeRamseyRatio (G N)) Filter.atTop (𝓝 1) := by
  classical
  let mkℓ₁ : ∀ N : ℕ, Fin 2 → ℕ := fun N i ↦ if i.val = 0 then N - 4 else 0
  have mkℓ₁_anti : ∀ N, Antitone (mkℓ₁ N) := fun N i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [mkℓ₁]
  have mkℓ₁_sum : ∀ N, 4 ≤ N → 2 * 2 + ∑ i, mkℓ₁ N i = N := fun N hN ↦ by
    rw [Fin.sum_univ_two]
    simp only [mkℓ₁, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    omega
  let G : ∀ N : ℕ, SimpleGraph (Fin N) := fun N ↦
    if hN : 4 ≤ N then
      (bundledBipartiteGraph 2 (mkℓ₁ N)).overFin
        ((card_bundledBipartiteGraph 2 (mkℓ₁ N)).trans (mkℓ₁_sum N hN))
    else ⊥
  have hmain : ∀ N, 4 ≤ N →
      (G N).Connected ∧ (G N).IsBipartite ∧ (G N).edgeSet.Nonempty ∧
      (G N).edgeSet.ncard = N ∧
      (∀ [DecidableRel (G N).Adj], (G N).maxDegree = N - 2 ∧ (G N).maxDegree < N - 1) ∧
      (((N : ℝ) - 2) / (N : ℝ) ≤ matchingSizeRamseyRatio (G N)) := by
    intro N hN
    have hG_eq : G N = (bundledBipartiteGraph 2 (mkℓ₁ N)).overFin
        ((card_bundledBipartiteGraph 2 (mkℓ₁ N)).trans (mkℓ₁_sum N hN)) := by
      simp only [G, hN, ↓reduceDIte]
    obtain ⟨hconn, hbip, hne, hcard, hdeg, hlow, _⟩ :=
      overFin_bundledBipartiteGraph_props (by omega : 2 ≤ 2) (mkℓ₁_anti N) (mkℓ₁_sum N hN)
    rw [← hG_eq] at hconn hbip hne hcard hdeg hlow
    have hcard' : (G N).edgeSet.ncard = N := by simpa using hcard
    have hℓ₀ : mkℓ₁ N ⟨0, by omega⟩ = N - 4 := by simp [mkℓ₁]
    have hdeg' : ∀ [DecidableRel (G N).Adj],
        (G N).maxDegree = N - 2 ∧ (G N).maxDegree < N - 1 := fun {_} ↦ by
      rw [hdeg, hℓ₀]
      omega
    have hlow' : ((N : ℝ) - 2) / (N : ℝ) ≤ matchingSizeRamseyRatio (G N) := by
      have hnum : (2 : ℝ) + (mkℓ₁ N ⟨0, by omega⟩ : ℝ) = (N : ℝ) - 2 := by
        rw [hℓ₀, Nat.cast_sub hN]; push_cast; ring
      have hden : ((N + 2 * (2 - 2) : ℕ) : ℝ) = (N : ℝ) := by simp
      have hlow'' : ((2 : ℝ) + (mkℓ₁ N ⟨0, by omega⟩ : ℝ)) /
          ((N + 2 * (2 - 2) : ℕ) : ℝ) ≤ matchingSizeRamseyRatio (G N) := by
        simpa using hlow
      rwa [hnum, hden] at hlow''
    exact ⟨hconn, hbip, hne, hcard', hdeg', hlow'⟩
  refine ⟨G, fun N hN ↦ let h := hmain N hN; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, ?_⟩
  have htend_low : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) - 2) / (N : ℝ)) Filter.atTop (𝓝 1) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ 1 - (2 : ℝ) / (N : ℝ)) Filter.atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with N hN
    exact (hmain N hN).2.2.2.2.2
  · filter_upwards [eventually_ge_atTop 4] with N hN
    exact (matchingSizeRamseyRatio_mem_Icc (hmain N hN).2.2.1).2

end Classification

end Papers.arxiv_2604_16012
