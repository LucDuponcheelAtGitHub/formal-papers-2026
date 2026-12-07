# Formalization of `arXiv:2609.03184` (*On uniquely colorable Cayley graphs*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milan Bašić, *"On uniquely colorable Cayley graphs"*, `arXiv:2609.03184v1` (`DML-Template.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized theorems or conjectures.

## Source & Attribution

- **Title**: *On uniquely colorable Cayley graphs*
- **Author(s)**: Milan Bašić
- **Copyright**: Copyright © 2026 Milan Bašić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.03184 (`arXiv:2609.03184v1`, `arXiv:2609.03184`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Coverage**: All definitions, structural constructions, spectral bounds, lemmas, main theorems, concrete witnesses (`p = 5` on `ZMod 60`, `S_3` on `K_{2,2,2}`), and Figure 3.1's extremal configuration in `DML-Template.tex` (`arXiv:2609.03184v1`) are formalized with zero `sorry`s under standard Lean axioms.
- **Discrepancies & sharp repairs**: Three minor statement discrepancies in Lemma 3.3 and Section 4 (Theorem 4.1) are formalized with explicit counterexample theorems, sharp repairs, and unconditional proofs of all downstream theorems (`α(G_p) = 4p`, maximum independent set uniqueness, Theorem 3.1, and Theorem 4.1); see `## Formalization Notes` below.

## Formalization Notes

1. **Three-class mixed independent-set bound in Lemma 3.3 (`DML-Template.tex:312, 334–353`, `arXiv:2609.03184v1`)**:
   - *Source statement*: Lemma 3.3 states that any independent set in $G_p = \mathrm{ICG}_{12p}(\{2, p\})$ ($p \ge 5$ prime) intersecting all three principal classes $C_0, C_1, C_2$ has cardinality at most $3p + 1$, and that this bound is sharp.
   - *Mathematical divergence*: The bound $3p + 1$ holds in the three-fiber product graph $K_3 \otimes (C_4 \square K_p)$ depicted in Figure 3.1 (`DML-Template.tex:355–413`), where all pairs of distinct principal classes share the same $C_4$-layer identification. Inside $G_p$ itself, however, the Chinese Remainder isomorphism `gpGraphCrtIso` (`ZMod (12 * p) ≃g gpCrtGraph p` on `ZMod 3 × ZMod 4 × ZMod p`) gives inter-class adjacency `r₁ ≠ r₂ ∧ a₁ - a₂ = 2` (`(C_4, +2)`-matching between fibers) rather than a simultaneous trivial projection across all three pairs (`2 + 2 ≡ 0 ≠ 2` in `ZMod 4`). Choosing `{b ≠ 0}` in layer `a = 0` across all three classes and `{b = 0}` in layers `a ∈ {1, 3}` across all three classes avoids every edge in `G_p` and produces a valid three-class independent set of cardinality `3(p - 1) + 3 · 2 = 3p + 3 > 3p + 1`.
   - *Lean witness & sharp repair (`Papers/arxiv-2609.03184/IndependenceNumber.lean`)*:
     - `Papers.arxiv_2609_03184.threeClassExtremalSet`: explicit independent set of `gpGraph p` meeting all three principal classes (`nonempty_inter_principalClass_threeClassExtremalSet`) with cardinality `3 * p + 3` (`card_threeClassExtremalSet`).
     - `Papers.arxiv_2609_03184.not_forall_threeClass_indep_card_le_three_mul_add_one`: disproof of the universal `3p + 1` bound in `gpGraph p` for every prime `p ≥ 5`.
     - `Papers.arxiv_2609_03184.gpGraph_five_threeClass_counterexample`: concrete witness on `gpGraph 5` (`ZMod 60`) with cardinality `18 > 16`.
     - `Papers.arxiv_2609_03184.gpGraph_indep_card_le_three_mul_add_three_of_mixed` and `Papers.arxiv_2609_03184.gpGraph_indep_card_le_three_mul_add_three_of_three_classes`: sharp upper bound `A.card ≤ 3 * p + 3` for every mixed / three-class independent set in `gpGraph p` (`p ≥ 5` prime).
     - `Papers.arxiv_2609_03184.figExtremalConfig` and `Papers.arxiv_2609_03184.tensorProd_fin_three_boxProd_indep_card_le`: verifies Figure 3.1's exact `3p + 1` extremum on `K_3 ⊗ (C_4 □ K_p)`.
   - *Downstream impact*: Since `3p + 3 < 4p` strictly for all `p ≥ 5`, every mixed independent set still has size strictly less than `4p` (`gpGraph_indep_card_lt_four_mul_of_mixed`), so `α(G_p) = 4p` (`gpGraph_indepNum`), uniqueness of `4p`-element independent sets (`gpGraph_indep_card_eq_four_mul_iff`), and Theorem 3.1 (`MainCirculant.lean`) hold unconditionally.

2. **Maximum-set containment phrasing in Lemma 3.3 (`DML-Template.tex:312`, `arXiv:2609.03184v1`)**:
   - *Source statement*: *"An independent set attains this maximum size if and only if it is entirely contained within a single principal class."*
   - *Mathematical divergence*: Read literally as an equivalence between `|A| = 4p` and `A ⊆ C_i` for arbitrary independent sets `A`, sufficiency fails for proper subsets such as `{0} ⊆ C_0` (size `1 ≠ 4p`). The intended statement is either equality `A = C_i` (as used in the proof at `DML-Template.tex:316, 420`) or containment restricted to inclusion-maximal independent sets.
   - *Lean witness & sharp formulations (`Papers/arxiv-2609.03184/IndependenceNumber.lean`)*:
     - `Papers.arxiv_2609_03184.gpGraph_singleton_zero_subset_principalClass_card_ne` and `Papers.arxiv_2609_03184.not_forall_indep_card_eq_four_mul_iff_subset`: refutation of literal containment sufficiency via `{0} ⊆ C_0`.
     - `Papers.arxiv_2609_03184.gpGraph_indep_card_eq_four_mul_iff` and `Papers.arxiv_2609_03184.gpGraph_indep_set_card_eq_four_mul_iff`: equality characterizations `A.card = 4 * p ↔ ∃ i : Fin 3, (A : Set (ZMod (12 * p))) = principalClass p i` and `Nat.card S = 4 * p ↔ ∃ i : Fin 3, S = principalClass p i`.
     - `Papers.arxiv_2609_03184.gpGraph_maximal_indep_card_eq_four_mul_iff`: inclusion-maximal characterization for `Maximal (gpGraph p).IsIndepSet S`.

3. **Existential vs. pairwise subgroup distinctness in Section 4 (`DML-Template.tex:440–442, 465`, `arXiv:2609.03184v1`)**:
   - *Source statement*: The Section 4 theorem (`DML-Template.tex:441–442`) states that for any nonabelian group `Γ` and non-normal subgroup `U ≤ Γ`, *"the undirected Cayley graph $G = \mathrm{Cay}(\Gamma, \Gamma \setminus U)$ is uniquely colorable, and its optimal color classes are left cosets of strictly distinct subgroups"*, whereas the concluding sentence of the proof (`DML-Template.tex:465`) states that *"at least two color classes (specifically the identity class $C_1 = U$ and the class $C_k = d_k U_{d_k}$) are left cosets of strictly distinct subgroups"*.
   - *Mathematical divergence*: Under the existential reading (*at least two* optimal color classes have distinct generating subgroups), the theorem holds unconditionally for every finite group `Γ` with a non-normal subgroup `U` and resolves Klotz–Sander Problem 2.4. Under a stronger pairwise reading (*all pairs* of distinct optimal color classes have distinct generating subgroups), the property holds if and only if `U` is self-normalizing (`N_Γ(U) = U`), and fails when `N_Γ(U) \ U` is nonempty (since `d⁻¹ U d = U` for every `d ∈ N_Γ(U)`).
   - *Lean theorems & counterexample (`Papers/arxiv-2609.03184/NonabelianCayley.lean`)*:
     - `Papers.arxiv_2609_03184.cayleyComplSubgroup_uniquelyColorable_and_distinct_leftCoset_subgroups`, `Papers.arxiv_2609_03184.cayleyComplSubgroup_uniquelyColorable_and_distinct_leftCoset_subgroups_of_card_eq`, and `Papers.arxiv_2609_03184.exists_nonabelian_uniquelyColorable_cayley_distinct_subgroups`: full formalization of Section 4's theorem under the existential reading, resolving Problem 2.4.
     - `Papers.arxiv_2609_03184.forall_colorClasses_pairwise_distinct_subgroups_iff_normalizer_eq` and `Papers.arxiv_2609_03184.forall_colorClasses_pairwise_distinct_subgroups_of_card_eq_iff_normalizer_eq`: exact equivalence between pairwise distinctness across all distinct optimal color classes and `Subgroup.normalizer (U : Set Γ) = U`.
     - `Papers.arxiv_2609_03184.s3_cayleyComplSubgroup_witness` and `Papers.arxiv_2609_03184.s3_smallest_nonabelian_cayley_witness`: verifies `S_3` (`U = ⟨(0 1)⟩`) is self-normalizing and minimal (`|Γ| = 6`) and gives pairwise distinct subgroups `{⟨(0 1)⟩, ⟨(0 2)⟩, ⟨(1 2)⟩}` for `K_{2,2,2}`.
     - `Papers.arxiv_2609_03184.s3ProdZMod2_distinct_colorClasses_same_subgroup` and `Papers.arxiv_2609_03184.not_forall_nonnormal_pairwise_distinct_leftCoset_subgroups`: counterexample on the order-`12` nonabelian group `Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)` with non-normal subgroup `U = ⟨(0 1)⟩ × ⊥`, where the two distinct color classes `U` and `U · (1, 1)` are both left cosets of `U`.

## Modules

### Paper Modules (`Papers/arxiv-2609.03184/`)

- [`Papers/arxiv-2609.03184.lean`](Papers/arxiv_2609_03184/): Umbrella export for all paper modules.
- [`Defs.lean`](Papers/arxiv_2609_03184/Defs.lean): Ramanujan-sum Hölder and reflection identities (Eq. (1), Eq. (2)), `gpGraph p = ICG_{12p}({2, p})`, principal mod-`3` classes `principalClass`, canonical coloring `gpPrincipalColoring`, connectedness, non-bipartiteness, `χ(G_p) = 3`, `cayleyComplSubgroup U`, and `IsLeftCosetOf` uniqueness.
- [`SpectralBounds.lean`](Papers/arxiv_2609_03184/SpectralBounds.lean): Hoffman ratio bound and spread trade-off (Eq. (3)) on canonical `SimpleGraph.adjSpectralRadius`, `SimpleGraph.adjMinEigenvalue`, and `SimpleGraph.graphSpread`, motivating minimal-spread family `G_min = ICG_{12p}({3p, 4p, 12})` (`p = 5` invariants `α = 12, ω = 5, χ = 5`), and Lemma 3.1 (`λ_min(G_p) = 2 - 2p` at `j = 3p`, `S(G_p) = 4p`, Hoffman bound `6(p - 1)`).
- [`InducedStructure.lean`](Papers/arxiv_2609_03184/InducedStructure.lean): Lemma 3.2, CRT isomorphism `gpCrtGraph`, `ICG_{4p}({4, p}) ≃g C_4 □ K_p`, and `G_p[C_i ∪ C_j] ≃g K_2 ⊗ (C_4 □ K_p)`.
- [`IndependenceNumber.lean`](Papers/arxiv_2609_03184/IndependenceNumber.lean): Lemma 3.3 and Figure 3.1, `3p` two-class bound and witness, `figExtremalConfig` (`3p + 1` on `K_3 ⊗ (C_4 □ K_p)`), `threeClassExtremalSet` (`3p + 3` counterexample and sharp bound on `G_p`), `α(G_p) = 4p`, `A.card = 4p ↔ ∃ i, A = C_i`, and inclusion-maximal repair.
- [`MainCirculant.lean`](Papers/arxiv_2609_03184/MainCirculant.lean): Theorem 3.1, unique `3`-colorability of `G_p`, `ω(G_p) = 2`, infinite pairwise non-isomorphic circulant family with `χ = 3 ≠ 2 = ω` resolving Problem 3.6, and `p = 5` witness (`ZMod 60`).
- [`NonabelianCayley.lean`](Papers/arxiv_2609_03184/NonabelianCayley.lean): Section 4 construction `Cay(Γ, Γ \ U)` for non-normal `U ≤ Γ`, multipartite/equipartite isomorphisms, unique colorability, conjugate left-coset subgroups resolving Problem 2.4, abelian single-subgroup contrast, normalizer characterization `N_Γ(U) = U`, `S_3` (`K_{2,2,2}`) witness, and `S_3 × C_2` counterexample.

### Supporting Library Modules (`PaperLib/`)

- [`PaperLib/Combinatorics/SimpleGraph/UniqueColoring.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/UniqueColoring.lean): `SimpleGraph.IsUniquelyKColorable`, `SimpleGraph.IsUniquelyColorable`, color-type transfer, isomorphism invariance, maximum-independent-set unique colorability criterion, and unique colorability of `completeMultipartiteGraph` and `completeEquipartiteGraph`.
- [`PaperLib/Combinatorics/SpectralGraph/CirculantSpectrum.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SpectralGraph/CirculantSpectrum.lean): Circulant DFT eigenvalues, Fourier diagonalization, complex/real characteristic polynomial factorizations, `SimpleGraph.IsAdjIntegral`, `ICG_n(D)` Ramanujan-sum eigenvalues, and Wasin So's characterization.
- [`PaperLib/Combinatorics/SimpleGraph/IntegralCirculant.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/IntegralCirculant.lean): Divisor scaling embeddings, Hwang's connectedness criterion, Saxena–Severini–Shparlinski's bipartiteness criterion, Klotz–Sander's unitary Cayley clique formula, and Bašić–Ilić's incomparable two-divisor clique-number formula.

## Source-to-Lean Result Map

| Source item (`DML-Template.tex`) | Lean declaration(s) |
| :--- | :--- |
| Circulant graph, DFT spectrum, Wasin So (`sec:1`, L166–188) | `SimpleGraph.circulantEigenvalue`, `adjMatrix_circulantGraph_mulVec_stdAddChar`, `isAdjIntegral_circulantGraph_iff`, `connected_icgGraph_iff`, `isRegularOfDegree_icgGraph` |
| Ramanujan sum & ICG eigenvalues (Eq. (1), Eq. (2), L189–209) | `intRamanujanSum_holder_nat`, `intRamanujanSum_symm_sub`, `SimpleGraph.circulantEigenvalue_icgGraph_eq_intRamanujanSum` |
| Hoffman ratio / spread trade-off (Eq. (3), L217–220) | `graphSpread_eq_adjSpectralRadius_sub_adjMinEigenvalue`, `hoffman_tradeoff_eq`, `indepNum_le_hoffman_ratio`, `indepNum_le_hoffman_spread` |
| Minimal-spread family `G_min` & `p = 5` invariants (L224–236) | `gMinGraph`, `isRegularOfDegree_gMinGraph`, `connected_gMinGraph`, `adjSpectralRadius_gMinGraph`, `adjMinEigenvalue_gMinGraph`, `graphSpread_gMinGraph`, `indepNum_gMinGraph_le_hoffman`, `hoffman_gMinGraph_five`, `indepNum_gMinGraph_five`, `cliqueNum_gMinGraph_five`, `chromaticNumber_gMinGraph_five` |
| `G_p` degree & Lemma 3.1 (L239–270) | `isRegularOfDegree_gpGraph`, `adjSpectralRadius_gpGraph`, `circulantEigenvalue_gpGraph_three_mul`, `two_sub_two_mul_le_ramanujan_gpGraph`, `adjMinEigenvalue_gpGraph`, `adjMatrix_gpGraph_mulVec_three_mul`, `adjMatrix_real_gpGraph_mulVec_three_mul`, `graphSpread_gpGraph`, `indepNum_gpGraph_le_hoffman` |
| Principal classes & `χ(G_p) = 3` (L274–277) | `principalClass`, `gpPrincipalColoring`, `connected_gpGraph`, `not_isBipartite_gpGraph`, `chromaticNumber_gpGraph` |
| Lemma 3.2 (L278–303) | `gpGraphCrtIso`, `icgFourMulIsoBoxProd`, `existsUnique_mul_three_add_eq_two_mul`, `gpGraphInducePrincipalClassIso`, `gpGraph_induce_principalClass_union_iso` |
| Lemma 3.3 & Figure 3.1 (L311–413) | `gpGraph_indep_card_le_three_mul_of_two_classes`, `gpGraph_indep_card_le_three_mul_of_filter_card_eq_two`, `exists_gpGraph_indep_card_eq_three_mul_two_classes`, `figExtremalConfig`, `tensorProd_fin_three_boxProd_indep_card_le`, `tensorProd_boxProd_indep_card_eq_iff`, `threeClassExtremalSet`, `not_forall_threeClass_indep_card_le_three_mul_add_one`, `gpGraph_indep_card_le_three_mul_add_three_of_mixed`, `gpGraph_indep_card_lt_four_mul_of_mixed`, `gpGraph_indepNum`, `gpGraph_indep_card_eq_four_mul_iff`, `gpGraph_indep_set_card_eq_four_mul_iff`, `gpGraph_maximal_indep_card_eq_four_mul_iff` |
| Theorem 3.1 & Problem 3.6 (L415–432) | `isUniquelyKColorable_gpGraph`, `cliqueNum_gpGraph`, `chromaticNumber_ne_cliqueNum_gpGraph`, `infinite_uniquelyColorable_circulant_chromaticNumber_ne_cliqueNum`, `infinite_uniquelyThreeColorable_circulant_cliqueNum_two`, `gpGraph_five_summary` |
| Section 4 Theorem & Problem 2.4 (L434–466) | `cayleyComplSubgroupIsoCompleteMultipartite`, `nonempty_cayleyComplSubgroup_iso_completeEquipartiteGraph`, `rightCosetSet_eq_leftCoset_conjRightSubgroup`, `abelian_cayleyComplSubgroup_colorClasses_leftCoset_self`, `cayleyComplSubgroup_uniquelyColorable_and_distinct_leftCoset_subgroups`, `exists_nonabelian_uniquelyColorable_cayley_distinct_subgroups`, `forall_colorClasses_pairwise_distinct_subgroups_iff_normalizer_eq` |
| `S_3` example (`K_{2,2,2}`, L468) & `S_3 × C_2` boundary | `s3_cayleyComplSubgroup_witness`, `s3_smallest_nonabelian_cayley_witness`, `s3ProdZMod2_distinct_colorClasses_same_subgroup`, `not_forall_nonnormal_pairwise_distinct_leftCoset_subgroups` |
