module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ilya Gorshkov, "On the order of a finite group with trivial centre and bounded conjugacy classes",
arXiv:2609.31387 (arXiv:2609.31387v1), https://arxiv.org/abs/2609.31387. Original paper copyright
(c) 2026 Ilya Gorshkov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.BoundedConjugacy.Basic
public import PaperLib.GroupTheory.BoundedConjugacy.GuralnickMaroti
public import PaperLib.GroupTheory.BoundedConjugacy.Neumann

import TauCeti.Algebra.Group.Conj

/-!
# Preliminaries for Centerless $n$-BFC Groups

This module formalizes the background results cited in Section 1 (Introduction) and all preliminary
lemmas in Section 2 (Preliminaries) of Ilya Gorshkov, *"On the order of a finite group with trivial
centre and bounded conjugacy classes"* (`arXiv:2609.31387v1`, `centerless-bfc-en_1.tex`), inside
`namespace Papers.arxiv_2609_31387`.

Note on axiom dependencies: `Papers.arxiv_2609_31387.guralnick_maroti_commutator_bound` and
`Papers.arxiv_2609_31387.neumann_vaughanLee_commutator_bound` rely on the imported external
pillar `Group.guralnick_maroti_commutator_bound` from
`PaperLib.GroupTheory.BoundedConjugacy.GuralnickMaroti`; every other declaration in this module
is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 1 background results**:
  `Papers.arxiv_2609_31387.isBFC_iff_finite_commutator`,
  `Papers.arxiv_2609_31387.centralizerIndex_top_eq_ncard`.
- **Poincaré's theorem and relative centralizer index (Lemmas 8–9)**:
  `Papers.arxiv_2609_31387.poincare_index_inf_le`,
  `Papers.arxiv_2609_31387.centralizerIndex_finiteIndex_and_le`,
  `Papers.arxiv_2609_31387.centralizerIndex_le`.
- **Logarithmic generator-rank, automorphism, and relative generation bounds (Lemmas 10–11)**:
  `Papers.arxiv_2609_31387.two_pow_rank_le_natCard`,
  `Papers.arxiv_2609_31387.rank_le_logb_natCard`,
  `Papers.arxiv_2609_31387.finite_mulAut`,
  `Papers.arxiv_2609_31387.natCard_mulAut_le_rpow_logb`,
  `Papers.arxiv_2609_31387.natCard_mulAut_lt_rpow_logb`,
  `Papers.arxiv_2609_31387.rank_le_logb_and_natCard_mulAut_le`,
  `Papers.arxiv_2609_31387.exists_fin_sup_closure_eq_top_and_le_logb_index`.
- **Center index in finite $n$-BFC groups (Lemma 12)**:
  `Papers.arxiv_2609_31387.index_center_le_pow_rank`,
  `Papers.arxiv_2609_31387.natCard_le_pow_rank_of_center_eq_bot`,
  `Papers.arxiv_2609_31387.index_center_le_pow_rank_and_natCard`.
- **Perfection and Grün's lemma (Lemma 13)**:
  `Papers.arxiv_2609_31387.isPerfect_iff_commutator_eq_top`,
  `Papers.arxiv_2609_31387.grun_center_quotient_center_eq_bot`.
- **Derived-subgroup cardinality bounds (Lemmas 14–15)**:
  `Papers.arxiv_2609_31387.neumann_vaughanLee_commutator_bound`,
  `Papers.arxiv_2609_31387.guralnick_maroti_commutator_bound`.

## Source correspondence

- `centerless-bfc-en_1.tex` (`arXiv:2609.31387v1`):
  - Section 1 (B. H. Neumann 1954):
    `Papers.arxiv_2609_31387.isBFC_iff_finite_commutator`.
  - Section 1 ($\mathrm{Ind}(G, g) = |g^G|$):
    `Papers.arxiv_2609_31387.centralizerIndex_top_eq_ncard`.
  - Lemma 8 (Poincaré's theorem):
    `Papers.arxiv_2609_31387.poincare_index_inf_le`.
  - Lemma 9 (relative centralizer index):
    `Papers.arxiv_2609_31387.centralizerIndex_finiteIndex_and_le`,
    `Papers.arxiv_2609_31387.centralizerIndex_le`.
  - Lemma 10 (generator-rank and automorphism bounds):
    `Papers.arxiv_2609_31387.two_pow_rank_le_natCard`,
    `Papers.arxiv_2609_31387.rank_le_logb_natCard`,
    `Papers.arxiv_2609_31387.finite_mulAut`,
    `Papers.arxiv_2609_31387.natCard_mulAut_le_rpow_logb`,
    `Papers.arxiv_2609_31387.natCard_mulAut_lt_rpow_logb`,
    `Papers.arxiv_2609_31387.rank_le_logb_and_natCard_mulAut_le`.
  - Lemma 11 (relative coset generation):
    `Papers.arxiv_2609_31387.exists_fin_sup_closure_eq_top_and_le_logb_index`.
  - Lemma 12 (center index vs. generator rank):
    `Papers.arxiv_2609_31387.index_center_le_pow_rank`,
    `Papers.arxiv_2609_31387.natCard_le_pow_rank_of_center_eq_bot`,
    `Papers.arxiv_2609_31387.index_center_le_pow_rank_and_natCard`.
  - Lemma 13 (Grün's lemma):
    `Papers.arxiv_2609_31387.isPerfect_iff_commutator_eq_top`,
    `Papers.arxiv_2609_31387.grun_center_quotient_center_eq_bot`.
  - Lemma 14 (Neumann–Vaughan-Lee 1977, Theorem 1):
    `Papers.arxiv_2609_31387.neumann_vaughanLee_commutator_bound`.
  - Lemma 15 (Guralnick–Maróti 2011, Theorem 1.8):
    `Papers.arxiv_2609_31387.guralnick_maroti_commutator_bound`.

## Formalization notes

- `neumann_vaughanLee_commutator_bound` (Lemma 14) wraps `PaperLib`'s
  `Group.neumann_vaughanLee_commutator_bound`, which deduces the Neumann–Vaughan-Lee bound from the
  stronger `@[megatheorem]` `Group.guralnick_maroti_commutator_bound` (Lemma 15).
-/

public section

namespace Papers.arxiv_2609_31387

open scoped commutatorElement

/-! ### 1. Introduction Background Characterizations -/

/-- B. H. Neumann's theorem (1954): a group $G$ is a BFC-group if and only if its derived subgroup
$[G, G]$ is finite. -/
theorem isBFC_iff_finite_commutator (G : Type*) [Group G] :
    Group.IsBFC G ↔ Finite ↥(_root_.commutator G) :=
  Group.isBFC_iff_finite_commutator G

/-- On the ambient group $G = \top$, the relative centralizer index $\mathrm{Ind}(G, g)$ equals the
cardinality $|g^G|$ of the conjugacy class of $g$. -/
theorem centralizerIndex_top_eq_ncard {G : Type*} [Group G] (g : G) :
    (⊤ : Subgroup G).centralizerIndex g = (ConjClasses.mk g).carrier.ncard := by
  rw [Subgroup.centralizerIndex_top, ConjClasses.ncard_carrier_mk]

/-! ### 2. Preliminary Group-Theoretic Lemmas -/

/-- Poincaré's theorem: if $A$ and $B$ are finite-index subgroups of a group $G$ with
$[G : A] = k$ and $[G : B] = m$, then $A \cap B$ has finite index in $G$ and
$[G : A \cap B] \le k m$. -/
theorem poincare_index_inf_le {G : Type*} [Group G] (A B : Subgroup G)
    [A.FiniteIndex] [B.FiniteIndex] {k m : ℕ} (hk : A.index = k) (hm : B.index = m) :
    (A ⊓ B).FiniteIndex ∧ (A ⊓ B).index ≤ k * m := by
  refine ⟨inferInstance, ?_⟩
  rw [← hk, ← hm]
  exact Subgroup.index_inf_le

/-- In an $n$-BFC group $G$, for any subgroup $H \le G$ and element $g \in G$, the centralizer
$C_H(g) = C_G(g) \cap H$ has finite index in $H$ and satisfies $\mathrm{Ind}(H, g) \le n$. -/
theorem centralizerIndex_finiteIndex_and_le {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n]
    (H : Subgroup G) (g : G) :
    ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).FiniteIndex ∧
      H.centralizerIndex g ≤ n :=
  ⟨Subgroup.instFiniteIndexCentralizerSubgroupOf (n := n) H g, Subgroup.centralizerIndex_le H g⟩

/-- In an $n$-BFC group $G$, for any subgroup $H \le G$ and element $g \in G$, the relative
centralizer index satisfies $\mathrm{Ind}(H, g) = [H : C_H(g)] \le n$. -/
theorem centralizerIndex_le {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n]
    (H : Subgroup G) (g : G) :
    H.centralizerIndex g ≤ n :=
  Subgroup.centralizerIndex_le H g

/-- Every finite group $G$ satisfies $2^{\mathrm{rank}(G)} \le |G|$. -/
theorem two_pow_rank_le_natCard (G : Type*) [Group G] [Finite G] :
    2 ^ Group.rank G ≤ Nat.card G :=
  Group.two_pow_rank_le_natCard G

/-- Every finite group $G$ satisfies $\mathrm{rank}(G) \le \log_2 |G|$. -/
theorem rank_le_logb_natCard (G : Type*) [Group G] [Finite G] :
    (Group.rank G : ℝ) ≤ Real.logb 2 (Nat.card G : ℝ) :=
  Group.rank_le_logb_natCard G

/-- Every finite group $G$ has a finite automorphism group $\mathrm{Aut}(G)$. -/
theorem finite_mulAut (G : Type*) [Group G] [Finite G] : Finite (MulAut G) :=
  MulAut.finite_of_finite G

/-- Every finite group $G$ satisfies $|\mathrm{Aut}(G)| \le |G|^{\log_2 |G|}$. -/
theorem natCard_mulAut_le_rpow_logb (G : Type*) [Group G] [Finite G] :
    (Nat.card (MulAut G) : ℝ) ≤ (Nat.card G : ℝ) ^ Real.logb 2 (Nat.card G : ℝ) :=
  MulAut.natCard_le_rpow_logb G

/-- Every nontrivial finite group $G$ satisfies $|\mathrm{Aut}(G)| < |G|^{\log_2 |G|}$. -/
theorem natCard_mulAut_lt_rpow_logb (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    (Nat.card (MulAut G) : ℝ) < (Nat.card G : ℝ) ^ Real.logb 2 (Nat.card G : ℝ) :=
  MulAut.natCard_lt_rpow_logb G

/-- For every finite group $G$, the minimal generator count satisfies
$\mathrm{rank}(G) \le \log_2 |G|$ and the automorphism group is finite of order
$|\mathrm{Aut}(G)| \le |G|^{\log_2 |G|}$. -/
theorem rank_le_logb_and_natCard_mulAut_le (G : Type*) [Group G] [Finite G] :
    (Group.rank G : ℝ) ≤ Real.logb 2 (Nat.card G : ℝ) ∧
      Finite (MulAut G) ∧
      (Nat.card (MulAut G) : ℝ) ≤ (Nat.card G : ℝ) ^ Real.logb 2 (Nat.card G : ℝ) :=
  ⟨Group.rank_le_logb_natCard G, MulAut.finite_of_finite G, MulAut.natCard_le_rpow_logb G⟩

/-- Relative coset generation: for any subgroup $H$ of finite index in a group $C$, there exist
$s \in \mathbb{N}$ and elements $c_1, \dots, c_s \in C$ with $s \le \log_2 [C : H]$ and
$C = \langle H, c_1, \dots, c_s \rangle$. -/
theorem exists_fin_sup_closure_eq_top_and_le_logb_index {C : Type*} [Group C]
    (H : Subgroup C) [H.FiniteIndex] :
    ∃ (s : ℕ) (c : Fin s → C),
      (s : ℝ) ≤ Real.logb 2 (H.index : ℝ) ∧ H ⊔ Subgroup.closure (Set.range c) = ⊤ :=
  Subgroup.exists_fin_sup_closure_eq_top_and_le_logb_index H

/-- For every finite $n$-BFC group $G$, the center has index
$[G : Z(G)] \le n^{\mathrm{rank}(G)}$. -/
theorem index_center_le_pow_rank {G : Type*} [Group G] [Finite G] {n : ℕ} [Group.IsNBFC G n] :
    (Subgroup.center G).index ≤ n ^ Group.rank G :=
  Group.IsNBFC.index_center_le_pow_rank

/-- For every finite centerless $n$-BFC group $G$, $|G| \le n^{\mathrm{rank}(G)}$. -/
theorem natCard_le_pow_rank_of_center_eq_bot {G : Type*} [Group G] [Finite G] {n : ℕ}
    [Group.IsNBFC G n] (hz : Subgroup.center G = ⊥) :
    Nat.card G ≤ n ^ Group.rank G :=
  Group.IsNBFC.natCard_le_pow_rank_of_center_eq_bot hz

/-- For every finite $n$-BFC group $G$, $[G : Z(G)] \le n^{\mathrm{rank}(G)}$, and if
$Z(G) = \bot$, then $|G| \le n^{\mathrm{rank}(G)}$. -/
theorem index_center_le_pow_rank_and_natCard {G : Type*} [Group G] [Finite G] {n : ℕ}
    [Group.IsNBFC G n] :
    (Subgroup.center G).index ≤ n ^ Group.rank G ∧
      (Subgroup.center G = ⊥ → Nat.card G ≤ n ^ Group.rank G) :=
  ⟨Group.IsNBFC.index_center_le_pow_rank,
    fun hz ↦ Group.IsNBFC.natCard_le_pow_rank_of_center_eq_bot hz⟩

/-- Characterization of perfection: a group $G$ is perfect if and only if $[G, G] = G$. -/
theorem isPerfect_iff_commutator_eq_top (G : Type*) [Group G] :
    Group.IsPerfect G ↔ _root_.commutator G = ⊤ :=
  Group.isPerfect_def

/-- Grün's lemma (1935), proved via the second center $Z_2(G)$ and the three-subgroup lemma: if $G$
is a perfect group, then the central quotient $G / Z(G)$ has trivial center. -/
theorem grun_center_quotient_center_eq_bot (G : Type*) [Group G] [Group.IsPerfect G] :
    Subgroup.center (G ⧸ Subgroup.center G) = ⊥ := by
  let Z₂ : Subgroup G := (Subgroup.center (G ⧸ Subgroup.center G)).comap
    (QuotientGroup.mk' (Subgroup.center G))
  have hZ₂_comm : ⁅Z₂, (⊤ : Subgroup G)⁆ ≤ Subgroup.center G := by
    rw [Subgroup.commutator_le]
    intro x hx y _
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply (Subgroup.center G),
      map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hx (QuotientGroup.mk' (Subgroup.center G) y)).symm
  have h1 : ⁅⁅Z₂, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ = ⊥ := by
    rw [eq_bot_iff]
    refine (Subgroup.commutator_mono hZ₂_comm le_rfl).trans ?_
    rw [Subgroup.commutator_le]
    intro z hz g _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hz g).symm
  have h2 : ⁅⁅(⊤ : Subgroup G), Z₂⁆, (⊤ : Subgroup G)⁆ = ⊥ := by
    rw [Subgroup.commutator_comm (⊤ : Subgroup G) Z₂]
    exact h1
  have h3 : ⁅⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆, Z₂⁆ = ⊥ :=
    Subgroup.commutator_commutator_eq_bot_of_rotate h2 h1
  have hperf : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤ := by
    rw [← _root_.commutator_def, ← Group.isPerfect_def]
    infer_instance
  rw [hperf] at h3
  have hZ₂_le : Z₂ ≤ Subgroup.center G := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro g
    have hcomm : ⁅g, x⁆ ∈ (⊥ : Subgroup G) :=
      h3 ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hx
    rwa [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm
  rw [Subgroup.eq_bot_iff_forall]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hZ₂_le hq

/-! ### 3. Derived-Subgroup Bounds -/

/-- Neumann–Vaughan-Lee derived-subgroup bound (1977): for every $n$-BFC group $G$, the derived
subgroup $[G, G]$ is finite and satisfies $|[G, G]| \le n^{(3 + 5 \log_2 n) / 2}$. -/
theorem neumann_vaughanLee_commutator_bound (G : Type*) [Group G] {n : ℕ} [Group.IsNBFC G n] :
    Finite ↥(_root_.commutator G) ∧
      (Nat.card ↥(_root_.commutator G) : ℝ) ≤
        (n : ℝ) ^ ((3 + 5 * Real.logb 2 (n : ℝ)) / 2) :=
  Group.neumann_vaughanLee_commutator_bound G n

/-- Guralnick–Maróti derived-subgroup bound (2011): for every $n$-BFC group $G$ with $n > 1$, the
derived subgroup $[G, G]$ is finite and satisfies $|[G, G]| < n^{(7 + \log_2 n) / 2}$. -/
theorem guralnick_maroti_commutator_bound (G : Type*) [Group G] {n : ℕ} (hn : 1 < n)
    [Group.IsNBFC G n] :
    Finite ↥(_root_.commutator G) ∧
      (Nat.card ↥(_root_.commutator G) : ℝ) <
        (n : ℝ) ^ ((7 + Real.logb 2 (n : ℝ)) / 2) :=
  Group.guralnick_maroti_commutator_bound G hn

end Papers.arxiv_2609_31387

end
