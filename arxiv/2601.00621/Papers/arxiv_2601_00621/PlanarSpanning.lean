module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqian Zhang, "Some lemmas on spectral
   radius of graphs: including an application", arXiv:2601.00621 (v3),
   https://arxiv.org/abs/2601.00621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00621.Defs

import PaperLib.Combinatorics.PlanarExtremal.CycleReduction
import Papers.arxiv_2601_00621.PlanarBridgeSurgery
import Papers.arxiv_2601_00621.PlanarCycleSurgery
import Papers.arxiv_2601_00621.PlanarExtremalCandidates
import Papers.arxiv_2601_00621.PlanarJoinForest
import Papers.arxiv_2601_00621.PlanarPerronClaims

/-!
# Spanning $K_2 \vee \overline{K_{n-2}}$ Structure of Extremal $C_\ell$-Free Planar Graphs

This module formalizes Claim 5, Claim 6, and Lemma 4.1 (`\label{spanning}`) of Wenqian Zhang's
*Some lemmas on spectral radius of graphs: including an application* (`arXiv:2601.00621v3`) under
standard Lean axioms: every extremal $C_\ell$-free planar graph
$G \in \mathrm{SPEX}(\mathcal{G}_{n,\ell})$ for $n \ge 1.8 \times 10^{17}$ and $5 \le \ell \le n$
contains an adjacent dominating pair `u' ≠ u''` adjacent to every remaining vertex (hence a
spanning subgraph $K_2 \vee \overline{K_{n-2}}$), and decomposes as `joinK2 (disjointPaths m)`
with `3 ≤ t` paths satisfying `m 0 + m 1 ≤ ℓ - 3`.

## Main declarations

- `Papers.«arxiv-2601.00621».exists_adj_dominating_pair_of_mem_spex`: existence of adjacent
  dominating vertices `u' ≠ u''` in any $G \in \mathrm{SPEX}(\mathcal{G}_{n,\ell})$ for
  $n \ge 1.8 \times 10^{17}$ and $5 \le \ell \le n$ (Claims 1–6 of Lemma `\label{spanning}`).
- `Papers.«arxiv-2601.00621».nonempty_copy_joinK2_bot_of_mem_spex`: Lemma `\label{spanning}`,
  showing $G$ contains $K_2 \vee \overline{K_{n-2}}$ as a spanning subgraph.
- `Papers.«arxiv-2601.00621».exists_spanning_le_iso_joinK2_bot_of_mem_spex`: spanning-subgraph
  form of Lemma `\label{spanning}`, yielding $H \le G$ with $H \simeq K_2 \vee \overline{K_{n-2}}$.
- `Papers.«arxiv-2601.00621».exists_iso_joinK2_disjointPaths_of_mem_spex`: exact linear-forest
  join decomposition $G \simeq K_2 \vee \bigcup_{i=1}^t P_{m_i}$ with `3 ≤ t`, `Antitone m`,
  `∀ i, 1 ≤ m i`, and `m 0 + m 1 ≤ ℓ - 3`.

## Source correspondence

Corresponds to Section 4 (lines 546–610 and 627–630) of
`Lemmas_on_spectral_radius.tex` (`arXiv:2601.00621v3`):
- Lines 546–590 (Claim 5): $S = \emptyset$ via planar $5$-degeneracy on $G[S]$ and surgical
  rerouting `claim5Graph`.
- Lines 596–609 (Claim 6 & Lemma `\label{spanning}`): `G.Adj u' u''` and spanning
  $K_2 \vee \overline{K_{n-2}}$ (`nonempty_copy_joinK2_bot_of_mem_spex` and
  `exists_spanning_le_iso_joinK2_bot_of_mem_spex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00621

open SimpleGraph Finset
open scoped Matrix

/-! ### 1. Claim 5: Exhausting the Non-Common Vertices ($S = \emptyset$) -/

section ClaimFive

private lemma claim5_common_exhausts {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hn : 18 * 10 ^ 16 ≤ Fintype.card V)
    (hG : G ∈ spex (cycleFreePlanarFamily V ℓ))
    {x : V → ℝ} {u' u'' : V} (hu : u' ≠ u'')
    (hx_pos : ∀ v, 0 < x v) (hx_le : ∀ v, x v ≤ 1) (hx_u' : x u' = 1)
    (hx_u'' : (997 / 1000 : ℝ) ≤ x u'')
    (hx_eig : ∀ u, graphSpectralRadius G * x u = ∑ v ∈ G.neighborFinset u, x v)
    (hx_c3 : ∀ u : V, u ≠ u' → u ≠ u'' → x u ≤ (3 / 100 : ℝ))
    (hx_c4 : ∀ u : V, u ≠ u' → u ≠ u'' → 1 / graphSpectralRadius G ≤ x u)
    (hd_u' : 999 * (Fintype.card V : ℝ) / 1000 ≤ (G.degree u' : ℝ))
    (hd_u'' : 996 * (Fintype.card V : ℝ) / 1000 ≤ (G.degree u'' : ℝ)) :
    ∀ v : V, v ≠ u' → v ≠ u'' → G.Adj u' v ∧ G.Adj u'' v := by
  classical
  have hG_mem := mem_spex_iff.mp hG
  have hG_cfp : IsCycleFreePlanar ℓ G := mem_cycleFreePlanarFamily_iff.mp hG_mem.1
  have hG_pl : G.IsTopologicallyPlanar := (isCycleFreePlanar_iff.mp hG_cfp).1
  let R_set : Set V := {v : V | G.Adj u' v ∧ G.Adj u'' v}
  let S_set : Set V := ({u', u''} ∪ R_set)ᶜ
  let R : Finset V := Finset.univ.filter (· ∈ R_set)
  let S : Finset V := Finset.univ.filter (· ∈ S_set)
  have hR_card : 995 * Fintype.card V / 1000 ≤ R.card := by
    have hnat1 : 999 * Fintype.card V ≤ 1000 * G.degree u' := by
      have : (999 * Fintype.card V : ℝ) ≤ 1000 * (G.degree u' : ℝ) := by linarith
      exact_mod_cast this
    have hnat2 : 996 * Fintype.card V ≤ 1000 * G.degree u'' := by
      have : (996 * Fintype.card V : ℝ) ≤ 1000 * (G.degree u'' : ℝ) := by linarith
      exact_mod_cast this
    have hinter : G.neighborFinset u' ∩ G.neighborFinset u'' = R := by
      ext v; simp [R, R_set, G.mem_neighborFinset]
    have huni := Finset.card_union_add_card_inter (G.neighborFinset u') (G.neighborFinset u'')
    have huni_le : (G.neighborFinset u' ∪ G.neighborFinset u'').card ≤ Fintype.card V :=
      Finset.card_le_univ _
    rw [hinter] at huni
    rw [← G.card_neighborFinset_eq_degree u'] at hnat1
    rw [← G.card_neighborFinset_eq_degree u''] at hnat2
    omega
  have hS_card : S.card ≤ 5 * Fintype.card V / 1000 + 5 := by
    have hnat1 : 999 * Fintype.card V ≤ 1000 * G.degree u' := by
      have : (999 * Fintype.card V : ℝ) ≤ 1000 * (G.degree u' : ℝ) := by linarith
      exact_mod_cast this
    have hnat2 : 996 * Fintype.card V ≤ 1000 * G.degree u'' := by
      have : (996 * Fintype.card V : ℝ) ≤ 1000 * (G.degree u'' : ℝ) := by linarith
      exact_mod_cast this
    have hsub : S ⊆ (Finset.univ \ G.neighborFinset u') ∪ (Finset.univ \ G.neighborFinset u'') := by
      intro v hv
      simp only [S, S_set, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, R_set,
        Set.mem_ofPred_eq, not_and] at hv
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
      by_cases h1 : G.Adj u' v
      · exact Or.inr ⟨Finset.mem_univ _, fun h2 ↦ hv.2 h1 ((G.mem_neighborFinset u'' v).mp h2)⟩
      · exact Or.inl ⟨Finset.mem_univ _, fun h2 ↦ h1 ((G.mem_neighborFinset u' v).mp h2)⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hle
    rw [← G.card_neighborFinset_eq_degree u'] at hnat1
    rw [← G.card_neighborFinset_eq_degree u''] at hnat2
    omega
  have hRS_ratio : 10 * S.card + 1 ≤ R.card := by omega
  by_contra hnot
  push Not at hnot
  obtain ⟨v₀, hv₀1, hv₀2, hv₀_bad⟩ := hnot
  have hv₀_S : v₀ ∈ S := by
    simp only [S, S_set, R_set, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Set.mem_ofPred_eq, not_and]
    exact ⟨⟨hv₀1, hv₀2⟩, hv₀_bad⟩
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v₀, hv₀_S⟩
  let Rbad : Finset V := R.filter fun r ↦ ∃ v ∈ S, G.Adj v r
  have hRbad_le : Rbad.card ≤ 2 * S.card := by
    have hcov : Rbad ⊆ S.biUnion fun v ↦ R.filter (G.Adj v) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrR, v, hvS, hvr⟩
      exact Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_filter.mpr ⟨hrR, hvr⟩⟩
    have hpt : ∀ v ∈ S, (R.filter (G.Adj v)).card ≤ 2 := fun v hvS ↦ by
      have hv_not : v ≠ u' ∧ v ≠ u'' := by
        simp only [S, S_set, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
          Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hvS
        exact hvS.1
      have hsub : R.filter (G.Adj v) ⊆
          Finset.univ.filter fun r : V ↦ G.Adj u' r ∧ G.Adj u'' r ∧ G.Adj v r := by
        intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrR, hvr⟩
        have hrR' := (Finset.mem_filter.mp hrR).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrR'.1, hrR'.2, hvr⟩
      exact (Finset.card_le_card hsub).trans
        (card_neighbors_inter_common_le_two hG_pl hu hv_not.1 hv_not.2)
    calc Rbad.card ≤ (S.biUnion fun v ↦ R.filter (G.Adj v)).card := Finset.card_le_card hcov
      _ ≤ ∑ v ∈ S, (R.filter (G.Adj v)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum hpt
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hRgood_ne : (R \ Rbad).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    have : Rbad.card < R.card := by omega
    exact Nat.sub_pos_of_lt this
  obtain ⟨u₃, hu₃_mem⟩ := hRgood_ne
  rcases Finset.mem_sdiff.mp hu₃_mem with ⟨hu₃R, hu₃_nS⟩
  have hu₃R_set : u₃ ∈ R_set := (Finset.mem_filter.mp hu₃R).2
  have hu₃_noS : ∀ v ∈ S, ¬ G.Adj v u₃ := fun v hvS h ↦
    hu₃_nS (Finset.mem_filter.mpr ⟨hu₃R, v, hvS, h⟩)
  have hu₃_ne : u₃ ≠ u' ∧ u₃ ≠ u'' := ⟨hu₃R_set.1.ne.symm, hu₃R_set.2.ne.symm⟩
  have hu₃_deg : G.degree u₃ ≤ 4 := by
    have hsub : G.neighborFinset u₃ ⊆ {u', u''} ∪ (R.filter (G.Adj u₃)) := by
      intro w hw; rw [G.mem_neighborFinset] at hw
      by_cases hw' : w = u' ∨ w = u''
      · rcases hw' with rfl | rfl <;> simp
      · push Not at hw'
        by_cases hwR : w ∈ R
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwR, hw⟩)
        · have hwS : w ∈ S := by
            simp only [S, S_set, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
              Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            refine ⟨hw', fun h ↦ hwR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
          exact absurd hw.symm (hu₃_noS w hwS)
    have hR3 : (R.filter (G.Adj u₃)).card ≤ 2 := by
      have hsub' : R.filter (G.Adj u₃) ⊆
          Finset.univ.filter fun r : V ↦ G.Adj u' r ∧ G.Adj u'' r ∧ G.Adj u₃ r := by
        intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrR, h3r⟩
        have hrR' := (Finset.mem_filter.mp hrR).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrR'.1, hrR'.2, h3r⟩
      exact (Finset.card_le_card hsub').trans
        (card_neighbors_inter_common_le_two hG_pl hu hu₃_ne.1 hu₃_ne.2)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_pair hu, G.card_neighborFinset_eq_degree] at hle
    exact hle.trans (by omega)
  let ρ := graphSpectralRadius G
  have hρ_pos : 0 < ρ := by
    have := hx_pos u'
    have hmul : 0 ≤ ρ * x u' := by
      rw [hx_eig u']; exact Finset.sum_nonneg fun v _ ↦ (hx_pos v).le
    by_contra! hle
    have hsum : ∑ v ∈ G.neighborFinset u', x v = 0 := by
      have hnonpos : ρ * x u' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (hx_pos u').le
      have h0 : ρ * x u' = 0 := le_antisymm hnonpos hmul
      rw [← hx_eig u', h0]
    have hR0 : R.card = 0 := by
      by_contra hne
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      have hrN : r ∈ G.neighborFinset u' :=
        (G.mem_neighborFinset u' r).mpr (Finset.mem_filter.mp hr).2.1
      have hle_sum := Finset.single_le_sum (fun w _ ↦ (hx_pos w).le) hrN
      linarith [hx_pos r]
    omega
  have hu₃_x : x u₃ ≤ 4 / ρ := by
    rw [le_div_iff₀ hρ_pos, mul_comm, hx_eig u₃]
    have hsum : ∑ v ∈ G.neighborFinset u₃, x v ≤ (G.degree u₃ : ℝ) := by
      calc ∑ v ∈ G.neighborFinset u₃, x v
          ≤ ∑ _v ∈ G.neighborFinset u₃, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hx_le v
        _ = ((G.neighborFinset u₃).card : ℝ) := by simp
        _ = (G.degree u₃ : ℝ) := by rw [G.card_neighborFinset_eq_degree]
    have hdeg_r : (G.degree u₃ : ℝ) ≤ 4 := by exact_mod_cast hu₃_deg
    exact hsum.trans hdeg_r
  obtain ⟨rk, hrk⟩ := (hG_pl.induce S_set).exists_outDegree_le_five_order
  let G₂ := claim5Graph G u' u'' u₃
  have hG₂_mem : G₂ ∈ cycleFreePlanarFamily V ℓ :=
    mem_cycleFreePlanarFamily_iff.mpr (claim5Graph_isCycleFreePlanar hℓ hu hu₃R_set hG_cfp)
  have hρ_le := hG_mem.2 G₂ hG₂_mem
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := hx_pos u'; rw [h0] at this; exact lt_irrefl _ this
  let rkS : V → ℕ := fun a ↦ if ha : a ∈ S then (rk ⟨a, (Finset.mem_filter.mp ha).2⟩).val else 0
  have hrkS_inj : ∀ {a b : V}, a ∈ S → b ∈ S → a ≠ b → rkS a ≠ rkS b := by
    intro a b ha hb hab heq
    have heq' : (rk ⟨a, (Finset.mem_filter.mp ha).2⟩).val =
        (rk ⟨b, (Finset.mem_filter.mp hb).2⟩).val := by
      simpa [rkS, ha, hb] using heq
    exact hab (congrArg Subtype.val (rk.injective (Fin.ext heq')))
  have hS_bound : ∀ a ∈ S,
      (7 / 10 : ℝ) ≤ (x u' + x u'') -
        ∑ b ∈ (G.neighborFinset a).filter (· ∉ S), x b -
        ∑ b ∈ (G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b), x b := by
    intro a haS
    have haS_set : a ∈ S_set := (Finset.mem_filter.mp haS).2
    have ha_ne : a ≠ u' ∧ a ≠ u'' := by
      simp only [S_set, Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at haS_set
      exact haS_set.1
    have ha_notR : ¬ (G.Adj u' a ∧ G.Adj u'' a) := by
      simp only [S_set, Set.mem_compl_iff, Set.mem_union, R_set, Set.mem_ofPred_eq,
        not_or] at haS_set
      exact haS_set.2
    let P_set := (G.neighborFinset a).filter (· ∈ ({u', u''} : Finset V))
    let R_nbhd := (G.neighborFinset a).filter (· ∈ R)
    have hnonS_sub : (G.neighborFinset a).filter (· ∉ S) ⊆ P_set ∪ R_nbhd := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbN, hb_nS⟩
      by_cases hbP : b = u' ∨ b = u''
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hbN, by rcases hbP with rfl | rfl <;> simp⟩)
      · push Not at hbP
        have hbR : b ∈ R := by
          simp only [S, S_set, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
            Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb_nS
          by_contra hbR'
          exact hb_nS ⟨hbP, fun hR ↦ hbR' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩)⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbN, hbR⟩)
    have hP_sum : ∑ b ∈ P_set, x b ≤ 1 := by
      by_cases h1 : G.Adj u' a
      · have h2 : ¬ G.Adj u'' a := fun h ↦ ha_notR ⟨h1, h⟩
        have hP_sub : P_set ⊆ {u'} := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbN, hbP⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hbP ⊢
          rcases hbP with hb_u' | hb_u''
          · exact hb_u'
          · exact absurd ((G.mem_neighborFinset a u'').mp (hb_u'' ▸ hbN)).symm h2
        calc ∑ b ∈ P_set, x b ≤ ∑ b ∈ {u'}, x b :=
              Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ (hx_pos _).le
          _ = 1 := by simp [hx_u']
      · have hP_sub : P_set ⊆ {u''} := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbN, hbP⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hbP ⊢
          rcases hbP with hb_u' | hb_u''
          · exact absurd ((G.mem_neighborFinset a u').mp (hb_u' ▸ hbN)).symm h1
          · exact hb_u''
        calc ∑ b ∈ P_set, x b ≤ ∑ b ∈ {u''}, x b :=
              Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ (hx_pos _).le
          _ = x u'' := by simp
          _ ≤ 1 := hx_le u''
    have hR_sum : ∑ b ∈ R_nbhd, x b ≤ 2 * (3 / 100 : ℝ) := by
      have hR_card_le : R_nbhd.card ≤ 2 := by
        have hsub : R_nbhd ⊆
            Finset.univ.filter fun r : V ↦ G.Adj u' r ∧ G.Adj u'' r ∧ G.Adj a r := by
          intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrN, hrR⟩
          have hrR' := (Finset.mem_filter.mp hrR).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrR'.1, hrR'.2,
            (G.mem_neighborFinset a r).mp hrN⟩
        exact (Finset.card_le_card hsub).trans
          (card_neighbors_inter_common_le_two hG_pl hu ha_ne.1 ha_ne.2)
      calc ∑ b ∈ R_nbhd, x b ≤ ∑ _b ∈ R_nbhd, (3 / 100 : ℝ) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hbR := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2
            exact hx_c3 b hbR.1.ne.symm hbR.2.ne.symm
        _ = (R_nbhd.card : ℝ) * (3 / 100 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (3 / 100 : ℝ) := by gcongr; exact_mod_cast hR_card_le
    have hS_out_sum :
        ∑ b ∈ (G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b), x b ≤
          5 * (3 / 100 : ℝ) := by
      have hcard_le :
          ((G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b)).card ≤ 5 := by
        let F_S := Finset.univ.filter fun w : S_set ↦
          (G.induce S_set).Adj ⟨a, haS_set⟩ w ∧ rk ⟨a, haS_set⟩ < rk w
        have hsub : (G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b) ⊆
            F_S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbN, hbS, hlt⟩
          have hbS_set : b ∈ S_set := (Finset.mem_filter.mp hbS).2
          refine Finset.mem_map.mpr ⟨⟨b, hbS_set⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.mem_neighborFinset a b).mp hbN, ?_⟩, rfl⟩
          dsimp only [rkS] at hlt
          by_cases haS' : a ∈ S <;> by_cases hbS' : b ∈ S
          · simp only [haS', hbS', dite_true] at hlt
            exact Fin.lt_def.mpr hlt
          · exact absurd hbS hbS'
          · exact absurd haS haS'
          · exact absurd haS haS'
        have hF : F_S.card ≤ 5 := by convert hrk ⟨a, haS_set⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_map _).trans_le hF)
      calc ∑ b ∈ (G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b), x b
          ≤ ∑ _b ∈ (G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b), (3 / 100 : ℝ) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hbS_set : b ∈ S_set := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2.1).2
            simp only [S_set, Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff,
              Set.mem_singleton_iff, not_or] at hbS_set
            exact hx_c3 b hbS_set.1.1 hbS_set.1.2
        _ = (((G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b)).card : ℝ) *
              (3 / 100 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 5 * (3 / 100 : ℝ) := by gcongr; exact_mod_cast hcard_le
    have hnonS_sum : ∑ b ∈ (G.neighborFinset a).filter (· ∉ S), x b ≤ 1 + 2 * (3 / 100 : ℝ) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := x) hnonS_sub fun _ _ _ ↦ (hx_pos _).le
      have h2 := Finset.sum_union_inter (s₁ := P_set) (s₂ := R_nbhd) (f := x)
      have hinter : 0 ≤ ∑ b ∈ P_set ∩ R_nbhd, x b := Finset.sum_nonneg fun _ _ ↦ (hx_pos _).le
      linarith
    linarith
  let Δ : V → V → ℝ := fun a b ↦
    (if G₂.Adj a b then x a * x b else 0) - (if G.Adj a b then x a * x b else 0)
  have hΔ_symm : ∀ a b : V, Δ a b = Δ b a := fun a b ↦ by
    simp only [Δ, adj_comm G₂, adj_comm G, mul_comm (x a) (x b)]
  have hquad_diff :
      x ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ a : V, ∑ b : V, Δ a b := by
    simp only [dotProduct, Matrix.mulVec, adjMatrix_apply, Δ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  have hquad_lower :
      2 * (∑ a ∈ S, x a * (7 / 10 : ℝ)) - 2 * ∑ b ∈ R.filter (G.Adj u₃), x u₃ * x b ≤
        ∑ a : V, ∑ b : V, Δ a b := by
    have hsplit_all :
        ∑ a : V, ∑ b : V, Δ a b =
          2 * ∑ a ∈ S, ∑ b ∈ Finset.univ.filter (· ∉ S), Δ a b +
          ∑ a ∈ S, ∑ b ∈ S, Δ a b +
          ∑ a ∈ Finset.univ.filter (· ∉ S), ∑ b ∈ Finset.univ.filter (· ∉ S), Δ a b := by
      have ha_part := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ S)
        (fun a ↦ ∑ b : V, Δ a b)
      have hb_part : ∀ (s : Finset V) (g : V → V → ℝ),
          ∑ a ∈ s, ∑ b : V, g a b =
            ∑ a ∈ s, (∑ b ∈ S, g a b + ∑ b ∈ Finset.univ.filter (· ∉ S), g a b) :=
        fun s g ↦ Finset.sum_congr rfl fun a _ ↦ by
          have hs := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
            (· ∈ S) (g a)).symm
          rwa [show Finset.univ.filter (· ∈ S) = S from by ext z; simp] at hs
      have hS_eq : Finset.univ.filter (· ∈ S) = S := by ext z; simp
      rw [← ha_part, hS_eq, hb_part S Δ, hb_part (Finset.univ.filter (· ∉ S)) Δ,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hcomm :
          ∑ a ∈ Finset.univ.filter (· ∉ S), ∑ b ∈ S, Δ a b =
            ∑ a ∈ S, ∑ b ∈ Finset.univ.filter (· ∉ S), Δ a b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hΔ_symm b a
      linarith
    have hcross_term :
        ∑ a ∈ S, ∑ b ∈ Finset.univ.filter (· ∉ S), Δ a b =
          ∑ a ∈ S, x a * ((x u' + x u'') - ∑ b ∈ (G.neighborFinset a).filter (· ∉ S), x b) := by
      refine Finset.sum_congr rfl fun a haS ↦ ?_
      have haS_set : a ∈ S_set := (Finset.mem_filter.mp haS).2
      have hG2_adj : ∀ b ∉ S, G₂.Adj a b ↔ b = u' ∨ b = u'' := fun b hb_nS ↦ by
        simp only [G₂, claim5Graph_adj]
        constructor
        · rintro ⟨_, ⟨_, hb'⟩ | ⟨hbS, _⟩ | ⟨ha_nS, _⟩⟩
          · exact hb'
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS⟩) hb_nS
          · exact absurd haS_set ha_nS
        · rintro (rfl | rfl)
          · refine ⟨fun h ↦ by simp [S_set, h] at haS_set, Or.inl ⟨haS_set, Or.inl rfl⟩⟩
          · refine ⟨fun h ↦ by simp [S_set, h] at haS_set, Or.inl ⟨haS_set, Or.inr rfl⟩⟩
      have hu'_nS : u' ∈ Finset.univ.filter (· ∉ S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [S, S_set]⟩
      have hu''_nS : u'' ∈ Finset.univ.filter (· ∉ S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [S, S_set]⟩
      have h1 : ∑ b ∈ Finset.univ.filter (· ∉ S), (if G₂.Adj a b then x a * x b else 0) =
          x a * (x u' + x u'') := by
        have heq : ∀ b ∈ Finset.univ.filter (· ∉ S),
            (if G₂.Adj a b then x a * x b else 0) =
              (if b = u' then x a * x u' else 0) + (if b = u'' then x a * x u'' else 0) := by
          intro b hb
          rw [hG2_adj b (Finset.mem_filter.mp hb).2]
          by_cases h1 : b = u' <;> by_cases h2 : b = u''
          · exact absurd (h1.symm.trans h2) hu
          · subst h1; simp [h2]
          · subst h2; simp [h1]
          · simp [h1, h2]
        rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib]
        have he1 : ∑ b ∈ Finset.univ.filter (· ∉ S), (if b = u' then x a * x u' else 0) =
            x a * x u' := by
          simp [hu'_nS]
        have he2 : ∑ b ∈ Finset.univ.filter (· ∉ S), (if b = u'' then x a * x u'' else 0) =
            x a * x u'' := by
          simp [hu''_nS]
        rw [he1, he2]; ring
      have h2 : ∑ b ∈ Finset.univ.filter (· ∉ S), (if G.Adj a b then x a * x b else 0) =
          x a * ∑ b ∈ (G.neighborFinset a).filter (· ∉ S), x b := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (Finset.univ.filter (· ∉ S)).filter (G.Adj a) =
            (G.neighborFinset a).filter (· ∉ S) := by
          ext b; simp [G.mem_neighborFinset, and_comm]
        rw [hfilt]
      simp only [Δ, Finset.sum_sub_distrib, h1, h2, mul_sub]
    have hS_term :
        ∑ a ∈ S, ∑ b ∈ S, Δ a b =
          -2 * ∑ a ∈ S, x a *
            ∑ b ∈ (G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b), x b := by
      have hno_G2 : ∀ a ∈ S, ∀ b ∈ S, ¬ G₂.Adj a b := fun a ha b hb hadj ↦ by
        rcases (claim5Graph_adj).mp hadj with ⟨_, ⟨_, hb'⟩ | ⟨_, ha'⟩ | ⟨haS, _⟩⟩
        · rcases hb' with rfl | rfl <;> simp [S, S_set] at hb
        · rcases ha' with rfl | rfl <;> simp [S, S_set] at ha
        · exact haS (Finset.mem_filter.mp ha).2
      have hleft : ∑ a ∈ S, ∑ b ∈ S, Δ a b =
          -(∑ a ∈ S, ∑ b ∈ S, if G.Adj a b then x a * x b else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        simp [Δ, hno_G2 a ha b hb]
      have hdouble :
          (∑ a ∈ S, ∑ b ∈ S, if G.Adj a b then x a * x b else 0) =
            2 * ∑ a ∈ S, x a *
              ∑ b ∈ (G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b), x b := by
        have hsplit_rk : ∀ a ∈ S, ∀ b ∈ S,
            (if G.Adj a b then x a * x b else 0) =
              (if G.Adj a b ∧ rkS a < rkS b then x a * x b else 0) +
              (if G.Adj b a ∧ rkS b < rkS a then x b * x a else 0) := by
          intro a ha b hb
          by_cases hab : G.Adj a b
          · have hne : a ≠ b := hab.ne
            have hrk_ne := hrkS_inj ha hb hne
            rcases lt_or_gt_of_ne hrk_ne with hlt | hgt
            · simp [hab, hab.symm, hlt, hlt.not_gt]
            · simp [hab, hab.symm, hgt, hgt.not_gt, mul_comm]
          · have hba : ¬ G.Adj b a := fun h ↦ hab h.symm
            simp [hab, hba]
        have hsum_split :
            (∑ a ∈ S, ∑ b ∈ S, if G.Adj a b then x a * x b else 0) =
              (∑ a ∈ S, ∑ b ∈ S, if G.Adj a b ∧ rkS a < rkS b then x a * x b else 0) +
              (∑ a ∈ S, ∑ b ∈ S, if G.Adj b a ∧ rkS b < rkS a then x b * x a else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b hb ↦ hsplit_rk a ha b hb
        have hswap_rk :
            (∑ a ∈ S, ∑ b ∈ S, if G.Adj b a ∧ rkS b < rkS a then x b * x a else 0) =
              ∑ b ∈ S, ∑ a ∈ S, if G.Adj b a ∧ rkS b < rkS a then x b * x a else 0 :=
          Finset.sum_comm
        have heach : ∀ a ∈ S,
            (∑ b ∈ S, if G.Adj a b ∧ rkS a < rkS b then x a * x b else 0) =
              x a * ∑ b ∈ (G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b), x b := by
          intro a _
          rw [Finset.mul_sum, ← Finset.sum_filter]
          congr 1
          ext b
          simp only [Finset.mem_filter, G.mem_neighborFinset]
          tauto
        rw [hsum_split, hswap_rk]
        have hsum1 := Finset.sum_congr rfl heach
        linarith
      rw [hleft, hdouble]; ring
    have hnonS_term :
        -2 * ∑ b ∈ R.filter (G.Adj u₃), x u₃ * x b ≤
          ∑ a ∈ Finset.univ.filter (· ∉ S), ∑ b ∈ Finset.univ.filter (· ∉ S), Δ a b := by
      have hpt : ∀ a ∉ S, ∀ b ∉ S,
          -(if (a = u₃ ∧ b ∈ R) ∨ (b = u₃ ∧ a ∈ R) then
              if G.Adj a b then x a * x b else 0 else 0) ≤ Δ a b := by
        intro a ha b hb
        have ha' : a ∉ S_set := fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hb' : b ∉ S_set := fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        by_cases hcond : (a = u₃ ∧ b ∈ R) ∨ (b = u₃ ∧ a ∈ R)
        · have hG2_no : ¬ G₂.Adj a b := fun hadj ↦ by
            rcases (claim5Graph_adj).mp hadj with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, hnu1, hnu2⟩⟩
            · exact ha' h1
            · exact hb' h1
            · rcases hcond with ⟨rfl, hbR⟩ | ⟨rfl, haR⟩
              · exact hnu1 ⟨rfl, (Finset.mem_filter.mp hbR).2⟩
              · exact hnu2 ⟨rfl, (Finset.mem_filter.mp haR).2⟩
          simp only [hcond, ite_true, Δ, hG2_no, ite_false, zero_sub]
          split_ifs <;> linarith
        · have heqv : G₂.Adj a b ↔ G.Adj a b := by
            rw [claim5Graph_adj]
            constructor
            · rintro ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, hGadj, _, _⟩⟩
              · exact absurd h1 ha'
              · exact absurd h1 hb'
              · exact hGadj
            · intro hGadj
              refine ⟨hGadj.ne, Or.inr (Or.inr ⟨ha', hb', hGadj, ?_, ?_⟩)⟩
              · rintro ⟨rfl, hbR⟩
                exact hcond (Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbR⟩⟩)
              · rintro ⟨rfl, haR⟩
                exact hcond (Or.inr ⟨rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haR⟩⟩)
          simp only [hcond, ite_false, Δ, neg_zero]
          by_cases hGadj : G.Adj a b
          · have h2 : G₂.Adj a b := heqv.mpr hGadj
            simp [h2, hGadj]
          · have h2 : ¬ G₂.Adj a b := fun h ↦ hGadj (heqv.mp h)
            simp [h2, hGadj]
      have hsum_le :
          -(∑ a ∈ Finset.univ.filter (· ∉ S), ∑ b ∈ Finset.univ.filter (· ∉ S),
              if (a = u₃ ∧ b ∈ R) ∨ (b = u₃ ∧ a ∈ R) then
                if G.Adj a b then x a * x b else 0 else 0) ≤
            ∑ a ∈ Finset.univ.filter (· ∉ S), ∑ b ∈ Finset.univ.filter (· ∉ S), Δ a b := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun b hb ↦ hpt a (Finset.mem_filter.mp ha).2
          b (Finset.mem_filter.mp hb).2
      have hupper :
          (∑ a ∈ Finset.univ.filter (· ∉ S), ∑ b ∈ Finset.univ.filter (· ∉ S),
              if (a = u₃ ∧ b ∈ R) ∨ (b = u₃ ∧ a ∈ R) then
                if G.Adj a b then x a * x b else 0 else 0) ≤
            2 * ∑ b ∈ R.filter (G.Adj u₃), x u₃ * x b := by
        have hsplit_or : ∀ a b : V,
            (if (a = u₃ ∧ b ∈ R) ∨ (b = u₃ ∧ a ∈ R) then
                if G.Adj a b then x a * x b else 0 else 0) ≤
              (if a = u₃ ∧ b ∈ R ∧ G.Adj u₃ b then x u₃ * x b else 0) +
              (if b = u₃ ∧ a ∈ R ∧ G.Adj u₃ a then x u₃ * x a else 0) := by
          intro a b
          by_cases h1 : a = u₃ ∧ b ∈ R ∧ G.Adj u₃ b
          · rcases h1 with ⟨rfl, hbR, hGadj⟩
            simp [hbR, hGadj]
          · by_cases h2 : b = u₃ ∧ a ∈ R ∧ G.Adj u₃ a
            · rcases h2 with ⟨rfl, haR, hGadj⟩
              simp [haR, hGadj, hGadj.symm, mul_comm]
            · have hnot : ¬ (((a = u₃ ∧ b ∈ R) ∨ (b = u₃ ∧ a ∈ R)) ∧ G.Adj a b) := by
                rintro ⟨hc1 | hc2, hGadj⟩
                · exact h1 ⟨hc1.1, hc1.2, hc1.1 ▸ hGadj⟩
                · exact h2 ⟨hc2.1, hc2.2, (hc2.1 ▸ hGadj).symm⟩
              have hGnn : 0 ≤ (if a = u₃ ∧ b ∈ R ∧ G.Adj u₃ b then x u₃ * x b else 0) +
                  if b = u₃ ∧ a ∈ R ∧ G.Adj u₃ a then x u₃ * x a else 0 := by
                have ha0 : 0 ≤ (if a = u₃ ∧ b ∈ R ∧ G.Adj u₃ b then x u₃ * x b else 0) := by
                  split_ifs; positivity
                have hb0 : 0 ≤ (if b = u₃ ∧ a ∈ R ∧ G.Adj u₃ a then x u₃ * x a else 0) := by
                  split_ifs; positivity
                exact add_nonneg ha0 hb0
              by_cases hc : (a = u₃ ∧ b ∈ R) ∨ (b = u₃ ∧ a ∈ R) <;>
                by_cases ha : G.Adj a b
              · exact absurd ⟨hc, ha⟩ hnot
              · simpa [hc, ha] using hGnn
              · simpa [hc] using hGnn
              · simpa [hc] using hGnn
        have hu₃_nS : u₃ ∈ Finset.univ.filter (· ∉ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ by
            have := (Finset.mem_filter.mp h).2
            simp [S_set, hu₃R_set] at this⟩
        let f₁ : V → V → ℝ := fun a b ↦
          if a = u₃ then if b ∈ R ∧ G.Adj u₃ b then x u₃ * x b else 0 else 0
        let f₂ : V → V → ℝ := fun a b ↦
          if b = u₃ then if a ∈ R ∧ G.Adj u₃ a then x u₃ * x a else 0 else 0
        have hf₁_eq : ∀ a b : V,
            (if a = u₃ ∧ b ∈ R ∧ G.Adj u₃ b then x u₃ * x b else 0) = f₁ a b := fun a b ↦ by
          dsimp only [f₁]
          by_cases ha : a = u₃ <;> simp [ha]
        have hf₂_eq : ∀ a b : V,
            (if b = u₃ ∧ a ∈ R ∧ G.Adj u₃ a then x u₃ * x a else 0) = f₂ a b := fun a b ↦ by
          dsimp only [f₂]
          by_cases hb : b = u₃ <;> simp [hb]
        have hs1 :
            (∑ a ∈ Finset.univ.filter (· ∉ S), ∑ b ∈ Finset.univ.filter (· ∉ S), f₁ a b) =
              ∑ b ∈ R.filter (G.Adj u₃), x u₃ * x b := by
          have ha_eq : ∀ a : V,
              (∑ b ∈ Finset.univ.filter (· ∉ S), f₁ a b) =
                if a = u₃ then ∑ b ∈ Finset.univ.filter (· ∉ S),
                  if b ∈ R ∧ G.Adj u₃ b then x u₃ * x b else 0 else 0 := fun a ↦ by
            by_cases ha : a = u₃ <;> simp [f₁, ha]
          rw [Finset.sum_congr rfl fun a _ ↦ ha_eq a, Finset.sum_ite_eq']
          simp only [hu₃_nS, ite_true, ← Finset.sum_filter]
          congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h2⟩ ↦ h2, fun ⟨hbR, hadj⟩ ↦ ⟨fun h ↦ by
            have := (Finset.mem_filter.mp h).2
            simp [S_set, (Finset.mem_filter.mp hbR).2] at this, hbR, hadj⟩⟩
        have hs2 :
            (∑ a ∈ Finset.univ.filter (· ∉ S), ∑ b ∈ Finset.univ.filter (· ∉ S), f₂ a b) =
              ∑ b ∈ R.filter (G.Adj u₃), x u₃ * x b := by
          rw [Finset.sum_comm]
          have hb_eq : ∀ b : V,
              (∑ a ∈ Finset.univ.filter (· ∉ S), f₂ a b) =
                if b = u₃ then ∑ a ∈ Finset.univ.filter (· ∉ S),
                  if a ∈ R ∧ G.Adj u₃ a then x u₃ * x a else 0 else 0 := fun b ↦ by
            by_cases hb : b = u₃ <;> simp [f₂, hb]
          rw [Finset.sum_congr rfl fun b _ ↦ hb_eq b, Finset.sum_ite_eq']
          simp only [hu₃_nS, ite_true, ← Finset.sum_filter]
          congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h2⟩ ↦ h2, fun ⟨haR, hadj⟩ ↦ ⟨fun h ↦ by
            have := (Finset.mem_filter.mp h).2
            simp [S_set, (Finset.mem_filter.mp haR).2] at this, haR, hadj⟩⟩
        have hstep1 :
            (∑ a ∈ Finset.univ.filter (· ∉ S), ∑ b ∈ Finset.univ.filter (· ∉ S),
                if (a = u₃ ∧ b ∈ R) ∨ (b = u₃ ∧ a ∈ R) then
                  if G.Adj a b then x a * x b else 0 else 0) ≤
              ∑ a ∈ Finset.univ.filter (· ∉ S), ∑ b ∈ Finset.univ.filter (· ∉ S),
                (f₁ a b + f₂ a b) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
            rw [← hf₁_eq a b, ← hf₂_eq a b]
            exact hsplit_or a b
        have hadd := Finset.sum_add_distrib (s := Finset.univ.filter (· ∉ S))
          (f := fun a ↦ ∑ b ∈ Finset.univ.filter (· ∉ S), f₁ a b)
          (g := fun a ↦ ∑ b ∈ Finset.univ.filter (· ∉ S), f₂ a b)
        have hinner : ∀ a ∈ Finset.univ.filter (· ∉ S),
            ∑ b ∈ Finset.univ.filter (· ∉ S), (f₁ a b + f₂ a b) =
              (∑ b ∈ Finset.univ.filter (· ∉ S), f₁ a b) +
              (∑ b ∈ Finset.univ.filter (· ∉ S), f₂ a b) := fun a _ ↦
          Finset.sum_add_distrib
        have hsum_eq :
            (∑ a ∈ Finset.univ.filter (· ∉ S), ∑ b ∈ Finset.univ.filter (· ∉ S),
                (f₁ a b + f₂ a b)) = 2 * ∑ b ∈ R.filter (G.Adj u₃), x u₃ * x b := by
          rw [Finset.sum_congr rfl hinner, hadd, hs1, hs2]; ring
        exact hstep1.trans_eq hsum_eq
      linarith
    have hcomb :=
      calc 2 * ∑ a ∈ S, x a * (7 / 10 : ℝ)
          ≤ 2 * ∑ a ∈ S, x a * ((x u' + x u'') -
              ∑ b ∈ (G.neighborFinset a).filter (· ∉ S), x b -
              ∑ b ∈ (G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b), x b) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha ↦ ?_) (by norm_num)
            exact mul_le_mul_of_nonneg_left (hS_bound a ha) (hx_pos a).le
        _ = 2 * ∑ a ∈ S, x a * ((x u' + x u'') - ∑ b ∈ (G.neighborFinset a).filter (· ∉ S), x b) +
            (-2 * ∑ a ∈ S, x a *
              ∑ b ∈ (G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b), x b) := by
            have hlin : ∀ a ∈ S,
                x a * ((x u' + x u'') - ∑ b ∈ (G.neighborFinset a).filter (· ∉ S), x b -
                  ∑ b ∈ (G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b), x b) =
                x a * ((x u' + x u'') - ∑ b ∈ (G.neighborFinset a).filter (· ∉ S), x b) -
                x a * ∑ b ∈ (G.neighborFinset a).filter (fun b ↦ b ∈ S ∧ rkS a < rkS b), x b :=
              fun a _ ↦ by ring
            rw [Finset.sum_congr rfl hlin, Finset.sum_sub_distrib]; ring
    linarith
  have hS_lower : (7 / (10 * ρ) : ℝ) ≤ ∑ a ∈ S, x a * (7 / 10 : ℝ) := by
    have hpt : ∀ a ∈ S, 1 / ρ ≤ x a := fun a ha ↦ by
      have haS := (Finset.mem_filter.mp ha).2
      simp only [S_set, Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at haS
      exact hx_c4 a haS.1.1 haS.1.2
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_pos
    calc (7 / (10 * ρ) : ℝ) = (1 : ℝ) * (7 / (10 * ρ)) := by ring
      _ ≤ (S.card : ℝ) * (7 / (10 * ρ)) := mul_le_mul_of_nonneg_right hS1 (by positivity)
      _ = ((S.card : ℝ) * (1 / ρ)) * (7 / 10 : ℝ) := by ring
      _ = ∑ _a ∈ S, (1 / ρ) * (7 / 10 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ a ∈ S, x a * (7 / 10 : ℝ) :=
          Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_right (hpt a ha) (by norm_num)
  have hR_upper : ∑ b ∈ R.filter (G.Adj u₃), x u₃ * x b ≤ 24 / (100 * ρ) := by
    have hR3 : (R.filter (G.Adj u₃)).card ≤ 2 := by
      have hsub' : R.filter (G.Adj u₃) ⊆
          Finset.univ.filter fun r : V ↦ G.Adj u' r ∧ G.Adj u'' r ∧ G.Adj u₃ r := by
        intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrR, h3r⟩
        have hrR' := (Finset.mem_filter.mp hrR).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrR'.1, hrR'.2, h3r⟩
      exact (Finset.card_le_card hsub').trans
        (card_neighbors_inter_common_le_two hG_pl hu hu₃_ne.1 hu₃_ne.2)
    calc ∑ b ∈ R.filter (G.Adj u₃), x u₃ * x b
        ≤ ∑ _b ∈ R.filter (G.Adj u₃), (4 / ρ) * (3 / 100 : ℝ) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          have hbR := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          exact mul_le_mul hu₃_x (hx_c3 b hbR.1.ne.symm hbR.2.ne.symm)
            (hx_pos b).le (by positivity)
      _ = ((R.filter (G.Adj u₃)).card : ℝ) * ((4 / ρ) * (3 / 100 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((4 / ρ) * (3 / 100 : ℝ)) := by gcongr; exact_mod_cast hR3
      _ = 24 / (100 * ρ) := by ring
  have hdiff_pos : 0 < x ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
    have hgap : (0 : ℝ) < 2 * (7 / (10 * ρ)) - 2 * (24 / (100 * ρ)) := by
      rw [show 2 * (7 / (10 * ρ)) - 2 * (24 / (100 * ρ)) = 92 / (100 * ρ) by ring]
      positivity
    linarith
  have hG_dot : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ρ * (x ⬝ᵥ x) := by
    have heig_vec : G.adjMatrix ℝ *ᵥ x = ρ • x := by
      ext v
      simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
      have heq : (∑ w : V, (if G.Adj v w then (1 : ℝ) else 0) * x w) =
          ∑ w ∈ G.neighborFinset v, x w := by
        have h1 : (∑ w : V, (if G.Adj v w then (1 : ℝ) else 0) * x w) =
            ∑ w : V, if w ∈ G.neighborFinset v then x w else 0 :=
          Finset.sum_congr rfl fun w _ ↦ by
            by_cases h : G.Adj v w
            · have hm : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr h
              simp [h, hm]
            · have hm : w ∉ G.neighborFinset v := fun h' ↦ h ((G.mem_neighborFinset v w).mp h')
              simp [h, hm]
        rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
      rw [heq, ← hx_eig v]
    rw [heig_vec, dotProduct_smul, smul_eq_mul]
  have hG₂_dot : x ⬝ᵥ (G₂.adjMatrix ℝ *ᵥ x) ≤ graphSpectralRadius G₂ * (x ⬝ᵥ x) := by
    rw [graphSpectralRadius_eq_adjSpectralRadius G₂]
    exact G₂.adjSpectralRadius_dotProduct_mulVec_le x
  have hxx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx_ne
  have hlt_ρ : ρ < graphSpectralRadius G₂ := by nlinarith
  linarith

end ClaimFive

/-! ### 2. Public Lemma 4.1 (`\label{spanning}`) and Linear-Forest Join Decomposition -/

section SpanningTheorems

/-- **Lemma 4.1 (`\label{spanning}`), dominating-pair form**: for `n ≥ 1.8 × 10^{17}` and
`5 ≤ ℓ ≤ n`, any extremal graph `G ∈ spex (cycleFreePlanarFamily V ℓ)` has two adjacent vertices
`u' ≠ u''` adjacent to every other vertex in `V`. -/
theorem exists_adj_dominating_pair_of_mem_spex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ℓ : ℕ} (hn : 18 * 10 ^ 16 ≤ Fintype.card V) (hℓ : 5 ≤ ℓ) (hℓn : ℓ ≤ Fintype.card V)
    (hG : G ∈ spex (cycleFreePlanarFamily V ℓ)) :
    ∃ u' u'' : V, u' ≠ u'' ∧ G.Adj u' u'' ∧
      ∀ v : V, v ≠ u' → v ≠ u'' → G.Adj u' v ∧ G.Adj u'' v := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hG_mem := mem_spex_iff.mp hG
  have hG_cfp : IsCycleFreePlanar ℓ G := mem_cycleFreePlanarFamily_iff.mp hG_mem.1
  have hG_pl : G.IsTopologicallyPlanar := (isCycleFreePlanar_iff.mp hG_cfp).1
  have hconn := connected_of_mem_spex_cycleFreePlanar hℓ hG
  have hρ_lb := sqrt_two_mul_sub_two_le_graphSpectralRadius_of_mem_spex (by omega) hℓ hG
  obtain ⟨x, u', hx_pos, hx_le, hx_u', hx_eig⟩ := exists_max_one_pos_eigenvector hconn
  obtain ⟨hM_card, hdeg_M⟩ := claim1_bounds hG_pl hn hρ_lb hx_pos hx_le hx_eig
  obtain ⟨u'', hu, _, hx_u''⟩ :=
    claim2_second_max_ge hG_pl hn hρ_lb hx_pos hx_le hx_u' hx_eig hM_card
  have hc3 := claim3_off_pair_le hG_pl hn hu.symm
    (fun v hv ↦ hdeg_M v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)) hx_u' hx_u''
  have hc4 := claim4_off_pair_ge_inv_rho hℓ hG (u'' := u'') hx_pos hx_u' hx_eig
  have hd_u' : 999 * (Fintype.card V : ℝ) / 1000 ≤ (G.degree u' : ℝ) := by
    have h1 := hdeg_M u' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx_u']; norm_num⟩)
    rw [hx_u'] at h1
    linarith
  have hd_u'' : 996 * (Fintype.card V : ℝ) / 1000 ≤ (G.degree u'' : ℝ) := by
    have h2 := hdeg_M u'' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
    have hmul : (997 / 1000 - 8 / 10 ^ 4 : ℝ) * (Fintype.card V : ℝ) ≤
        (x u'' - 8 / 10 ^ 4) * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have hdom := claim5_common_exhausts hℓ hn hG hu.symm hx_pos hx_le hx_u' hx_u'' hx_eig
    (fun u h1 h2 ↦ hc3 u h1 h2) (fun u h1 h2 ↦ hc4 u h1 h2) hd_u' hd_u''
  have hadj : G.Adj u' u'' := by
    by_contra hnadj
    let G₃ := G ⊔ fromEdgeSet {s(u', u'')}
    have hG₃_mem : G₃ ∈ cycleFreePlanarFamily V ℓ :=
      mem_cycleFreePlanarFamily_iff.mpr
        (sup_dom_edge_isCycleFreePlanar (by omega) hℓ hℓn hu.symm hdom hG_cfp)
    have hlt : graphSpectralRadius G < graphSpectralRadius G₃ := by
      rw [graphSpectralRadius_eq_adjSpectralRadius G, graphSpectralRadius_eq_adjSpectralRadius G₃]
      exact hconn.adjSpectralRadius_lt_sup_edge hu.symm hnadj
    have hle := hG_mem.2 G₃ hG₃_mem
    linarith
  exact ⟨u', u'', hu.symm, hadj, hdom⟩

/-- **Lemma 4.1 (`\label{spanning}`)**: for `n ≥ 1.8 × 10^{17}` and `5 ≤ ℓ ≤ n`, every extremal
graph `G ∈ spex (cycleFreePlanarFamily V ℓ)` contains a spanning subgraph isomorphic to
$K_2 \vee \overline{K_{n-2}}$. -/
theorem nonempty_copy_joinK2_bot_of_mem_spex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ℓ : ℕ} (hn : 18 * 10 ^ 16 ≤ Fintype.card V) (hℓ : 5 ≤ ℓ) (hℓn : ℓ ≤ Fintype.card V)
    (hG : G ∈ spex (cycleFreePlanarFamily V ℓ)) :
    Nonempty (Copy (joinK2 (⊥ : SimpleGraph (Fin (Fintype.card V - 2)))) G) := by
  classical
  obtain ⟨u', u'', hu, hadj, hdom⟩ := exists_adj_dominating_pair_of_mem_spex hn hℓ hℓn hG
  have hcard : Fintype.card (Fin (Fintype.card V - 2)) = Fintype.card ↥({u', u''}ᶜ : Set V) := by
    rw [Fintype.card_compl_set ({u', u''} : Set V), Fintype.card_fin]
    have h2 : Fintype.card ↥({u', u''} : Set V) = 2 := by
      simpa using Finset.card_pair hu
    rw [h2]
  let eqv := Fintype.equivOfCardEq hcard
  let emb : (⊥ : SimpleGraph (Fin (Fintype.card V - 2))).Copy (G.induce ({u', u''}ᶜ : Set V)) :=
    { toHom :=
        { toFun := eqv
          map_rel' := fun {a b} h ↦ by simp at h }
      injective' := eqv.injective }
  exact ⟨(isoJoinK2InduceCompl G hadj hdom).symm.toCopy.comp (copyJoinK2 emb)⟩

private def mapEquivIso {W V : Type*} (H : SimpleGraph W) (e : W ≃ V) :
    H ≃g H.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := fun {a b} ↦ by
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a', b', hab', ha', hb'⟩
      rw [e.toEmbedding.injective ha', e.toEmbedding.injective hb'] at hab'
      exact hab'
    · intro hab
      exact ⟨a, b, hab, rfl, rfl⟩

/-- **Lemma 4.1 (`\label{spanning}`), spanning-subgraph form**: for `n ≥ 1.8 × 10^{17}` and
`5 ≤ ℓ ≤ n`, every extremal graph `G ∈ spex (cycleFreePlanarFamily V ℓ)` contains a spanning
subgraph `H ≤ G` isomorphic to $K_2 \vee \overline{K_{n-2}}$. -/
theorem exists_spanning_le_iso_joinK2_bot_of_mem_spex {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ℓ : ℕ} (hn : 18 * 10 ^ 16 ≤ Fintype.card V) (hℓ : 5 ≤ ℓ)
    (hℓn : ℓ ≤ Fintype.card V) (hG : G ∈ spex (cycleFreePlanarFamily V ℓ)) :
    ∃ H : SimpleGraph V,
      H ≤ G ∧ Nonempty (H ≃g joinK2 (⊥ : SimpleGraph (Fin (Fintype.card V - 2)))) := by
  classical
  obtain ⟨f⟩ := nonempty_copy_joinK2_bot_of_mem_spex hn hℓ hℓn hG
  let K := joinK2 (⊥ : SimpleGraph (Fin (Fintype.card V - 2)))
  have hcard : Fintype.card (Fin 2 ⊕ Fin (Fintype.card V - 2)) = Fintype.card V := by
    simp; omega
  let e : (Fin 2 ⊕ Fin (Fintype.card V - 2)) ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩)
  refine ⟨K.map e.toEmbedding, ?_, ⟨(mapEquivIso K e).symm⟩⟩
  intro x y hxy
  rw [SimpleGraph.map_adj] at hxy
  rcases hxy with ⟨u, v, huv, rfl, rfl⟩
  exact f.toHom.map_adj huv

/-- Decomposition of any `G ∈ spex (cycleFreePlanarFamily V ℓ)` (`n ≥ 1.8 × 10^{17}`, `5 ≤ ℓ ≤ n`)
as `joinK2 (disjointPaths m)` with `3 ≤ t` antitone positive paths summing to `n - 2` and
satisfying `m 0 + m 1 ≤ ℓ - 3`. -/
theorem exists_iso_joinK2_disjointPaths_of_mem_spex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ℓ : ℕ} (hn : 18 * 10 ^ 16 ≤ Fintype.card V) (hℓ : 5 ≤ ℓ) (hℓn : ℓ ≤ Fintype.card V)
    (hG : G ∈ spex (cycleFreePlanarFamily V ℓ)) :
    ∃ (t : ℕ) (m : Fin t → ℕ) (_ : G ≃g joinK2 (disjointPaths m)),
      ∃ (ht : 3 ≤ t), Antitone m ∧ (∀ i : Fin t, 1 ≤ m i) ∧
        m ⟨0, by omega⟩ + m ⟨1, by omega⟩ ≤ ℓ - 3 ∧ ∑ i : Fin t, m i = Fintype.card V - 2 := by
  classical
  obtain ⟨u', u'', hu, hadj, hdom⟩ := exists_adj_dominating_pair_of_mem_spex hn hℓ hℓn hG
  have hG_cfp : IsCycleFreePlanar ℓ G :=
    mem_cycleFreePlanarFamily_iff.mp (mem_spex_iff.mp hG).1
  obtain ⟨hG_pl, hG_fr⟩ := isCycleFreePlanar_iff.mp hG_cfp
  let R : Set V := ({u', u''}ᶜ : Set V)
  have hR_eq : R = {v : V | G.Adj u' v ∧ G.Adj u'' v} := by
    ext v
    simp only [R, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ hdom v h1 h2, fun ⟨h1, h2⟩ ↦ ⟨h1.ne.symm, h2.ne.symm⟩⟩
  have hR_acyc : (G.induce R).IsAcyclic :=
    hR_eq ▸ isAcyclic_induce_common_of_adj hG_pl hadj
  have hR_deg : ∀ x : R, (G.induce R).degree x ≤ 2 :=
    degree_induce_common_le_two hG_pl hu (fun v hv ↦ by
      simp only [R, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
      exact hdom v hv.1 hv.2)
  obtain ⟨t, m, eR, hanti, hpos, hsum⟩ :=
    exists_iso_disjointPaths_of_isAcyclic_degree_le_two (G.induce R) hR_acyc hR_deg
  have hR_card : Fintype.card R = Fintype.card V - 2 := by
    rw [Fintype.card_compl_set ({u', u''} : Set V)]
    simp [Finset.card_pair hu]
  have hsum_n2 : ∑ i : Fin t, m i = Fintype.card V - 2 := hsum.trans hR_card
  let eG : G ≃g joinK2 (disjointPaths m) :=
    (isoJoinK2InduceCompl G hadj hdom).trans (isoJoinK2 eR)
  have hfree : (cycleGraph ℓ).Free (joinK2 (disjointPaths m)) :=
    (isCycleFreePlanar_iff.mp ((Iso.isCycleFreePlanar_iff eG).mp hG_cfp)).2
  have ht2 : 2 ≤ t := by
    by_contra ht_lt
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · simp at hsum_n2; omega
    · have hm0 : m (0 : Fin 1) = Fintype.card V - 2 := by simpa using hsum_n2
      have hℓm : ℓ - 2 ≤ m (0 : Fin 1) := by omega
      let φ : ℕ → Fin 2 ⊕ (Σ i : Fin 1, Fin (m i)) := fun r ↦
        if hr0 : r = 0 then Sum.inl 0
        else if hr1 : r ≤ ℓ - 2 then Sum.inr ⟨(0 : Fin 1), ⟨r - 1, by omega⟩⟩
        else Sum.inl 1
      have hφ_0 : φ 0 = Sum.inl 0 := by simp [φ]
      have hφ_mid : ∀ r (hr1 : 1 ≤ r) (hr2 : r ≤ ℓ - 2),
          φ r = Sum.inr ⟨(0 : Fin 1), ⟨r - 1, by omega⟩⟩ := fun r hr1 hr2 ↦ by
        dsimp [φ]; split_ifs <;> first | omega | rfl
      have hφ_end : φ (ℓ - 1) = Sum.inl 1 := by
        dsimp [φ]; split_ifs <;> first | omega | rfl
      have hstep : ∀ r, r + 1 < ℓ →
          (joinK2 (disjointPaths m)).Adj (φ r) (φ (r + 1)) := fun r hr ↦ by
        by_cases hr0 : r = 0
        · rw [hr0, hφ_0, hφ_mid 1 le_rfl (by omega)]
          exact joinK2_adj_inl_inr _ _ _
        · by_cases hr1 : r + 1 ≤ ℓ - 2
          · rw [hφ_mid r (by omega) (by omega), hφ_mid (r + 1) (by omega) hr1,
              joinK2_adj_inr, disjointPaths_adj_mk_same, pathGraph_adj]
            dsimp only; omega
          · have hreq : r = ℓ - 2 := by omega
            rw [hreq, hφ_mid (ℓ - 2) (by omega) le_rfl, show ℓ - 2 + 1 = ℓ - 1 by omega, hφ_end]
            exact joinK2_adj_inr_inl _ _ _
      have hwrap : (joinK2 (disjointPaths m)).Adj (φ (ℓ - 1)) (φ 0) := by
        rw [hφ_end, hφ_0]; exact joinK2_adj_inl.mpr (by decide)
      have hinj : ∀ {x y : Fin ℓ}, φ x.val = φ y.val → x = y := fun {x y} hxy ↦ by
        have hcases : ∀ z : Fin ℓ,
            (z.val = 0 ∧ φ z.val = Sum.inl 0) ∨
            (∃ (h1 : 1 ≤ z.val) (h2 : z.val ≤ ℓ - 2) (h3 : z.val - 1 < m (0 : Fin 1)),
              φ z.val = Sum.inr ⟨(0 : Fin 1), ⟨z.val - 1, h3⟩⟩) ∨
            (z.val = ℓ - 1 ∧ φ z.val = Sum.inl 1) := fun z ↦ by
          by_cases h0 : z.val = 0
          · exact Or.inl ⟨h0, h0 ▸ hφ_0⟩
          · by_cases h1 : z.val ≤ ℓ - 2
            · exact Or.inr (Or.inl ⟨by omega, h1, by omega, hφ_mid z.val (by omega) h1⟩)
            · have hz_eq : z.val = ℓ - 1 := by have := z.isLt; omega
              exact Or.inr (Or.inr ⟨hz_eq, hz_eq ▸ hφ_end⟩)
        rcases hcases x with ⟨hx0, hfx⟩ | ⟨_, hx2, _, hfx⟩ | ⟨hx1, hfx⟩ <;>
        rcases hcases y with ⟨hy0, hfy⟩ | ⟨_, hy2, _, hfy⟩ | ⟨hy1, hfy⟩ <;>
        rw [hfx, hfy] at hxy
        all_goals try cases hxy
        · exact Fin.ext (hx0.trans hy0.symm)
        · have := Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj hxy)).2)
          exact Fin.ext (by omega)
        · exact Fin.ext (hx1.trans hy1.symm)
      refine hfree ⟨{
        toHom :=
          { toFun := fun x ↦ φ x.val
            map_rel' := fun {x y} hadj ↦ by
              rcases cycleGraph_adj_step_succ (by omega : 3 ≤ ℓ) hadj with
                (hy | ⟨hx, hy⟩) | (hx | ⟨hy, hx⟩)
              · rw [hy]; exact hstep x.val (by omega)
              · rw [hx, hy]; exact hwrap
              · rw [hx]; exact (hstep y.val (by omega)).symm
              · rw [hy, hx]; exact hwrap.symm },
        injective' := fun _ _ h ↦ hinj h }⟩
  have hm01 := (joinK2_disjointPaths_cycleGraph_free_iff_sub ht2 hanti hpos (by omega)).mp hfree
  have ht3 : 3 ≤ t := by
    by_contra ht_lt
    have ht_eq : t = 2 := by omega
    subst ht_eq
    rw [Fin.sum_univ_two] at hsum_n2
    change m ⟨0, by omega⟩ + m ⟨1, by omega⟩ = Fintype.card V - 2 at hsum_n2
    omega
  exact ⟨t, m, eG, ht3, hanti, hpos, hm01, hsum_n2⟩

end SpanningTheorems

end Papers.arxiv_2601_00621
