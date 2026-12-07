# Formalization of `arXiv:2607.23113` — *Linear relations modulo meager sets*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Marek Balcerzak and Paolo Leonetti, *Linear relations modulo meager sets* (`arXiv:2607.23113`). Every compiled definition, lemma, proposition, theorem, corollary, remark, and example in `main8.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero open-conjecture assumptions.

## Formalization Notes

Formalization notes for Marek Balcerzak and Paolo Leonetti, *Linear relations modulo meager sets*, `arXiv:2607.23113` (`main8.tex`, dated 2026-07-25; no explicit version suffix `vN` is recorded in `SOURCE_LICENSE.txt`).

All main theorems, propositions, lemmas, and corollaries of the paper hold as stated (or in greater generality). One statement discrepancy was identified in an illustrative periodic example in Section 2.2.

---

### 1. Section 2.2, Example 2.9 (label `example:3A`, `main8.tex`, lines 373–383)

- **Source statement (`arXiv:2607.23113`, `main8.tex`, lines 374–382)**:
  For $R_1 := \{0\}$, $R_2 := \{1, 2\}$, and $R_3 := \{0, 1\}$, define
  $$A_i := \left\{x \in \mathbb{R} : \lfloor x \rfloor \in R_i + 3\mathbb{Z}\right\} \qquad (i \in \{1, 2, 3\}).$$
  Line 380 states that
  $$\mathcal{D}(A_1, A_2, A_3) = (3\mathbb{Z})^3 \cup \left((3\mathbb{Z} + 1) \times (3\mathbb{Z} - 1) \times 3\mathbb{Z}\right),$$
  and line 382 concludes in particular that $(0, 0, 0) \notin \mathcal{D}(A_1, A_2, A_3)'$.

- **Note**:
  1. The coset $((3\mathbb{Z} + 1) \times (3\mathbb{Z} - 1) \times 3\mathbb{Z})$ is not contained in $\mathcal{D}(A_1, A_2, A_3)$. For $(x_1, x_2, x_3) = (1, -1, 0)$ and every $z \in (1, 2)$, one has $\lfloor z - 1 \rfloor = 0 \in R_1$, $\lfloor z + 1 \rfloor = 2 \in R_2$, and $\lfloor z \rfloor = 1 \in R_3$, so
     $$\mathbf{1}_{A_1 + 1}(z) + \mathbf{1}_{A_2 - 1}(z) + \mathbf{1}_{A_3}(z) = 3,$$
     whereas $\mathbf{1}_{A_1}(z) + \mathbf{1}_{A_2}(z) + \mathbf{1}_{A_3}(z) = 0 + 1 + 1 = 2$. Since $(1, 2)$ is nonempty and open in $\mathbb{R}$, it is not meager, so $(1, -1, 0) \notin \mathcal{D}(A_1, A_2, A_3)$.
  2. Because $R_1 \sqcup R_2 = \{0, 1, 2\}$, the sets $A_1$ and $A_2$ partition $\mathbb{R}$ ($A_2 = \mathbb{R} \setminus A_1$). Consequently, $\mathbf{1}_{A_1 + t} + \mathbf{1}_{A_2 + t} = 1 = \mathbf{1}_{A_1} + \mathbf{1}_{A_2}$ identically on $\mathbb{R}$ for every $t \in \mathbb{R}$, which implies $(t, t, 0) \in \mathcal{D}(A_1, A_2, A_3)$ for all $t \in \mathbb{R}$. Taking $t \to 0$ with $t \neq 0$ shows that $(0, 0, 0) \in \mathcal{D}(A_1, A_2, A_3)'$.

- **Lean counterexamples (`Papers/arxiv_2607_23113/PeriodicExamples.lean`)**:
  - `Papers.arxiv_2607_23113.one_neg_one_zero_notMem_meagreRelSet_example3AFamily` and `Papers.arxiv_2607_23113.meagreRelSet_example3AFamily_ne_union_cosets` (disproving the displayed equality on line 380 for `example3AFamily`).
  - `Papers.arxiv_2607_23113.pair_zero_mem_meagreRelSet_example3AFamily`, `Papers.arxiv_2607_23113.zero_mem_derivedSet_meagreRelSet_example3AFamily`, and `Papers.arxiv_2607_23113.not_zero_notMem_derivedSet_meagreRelSet_example3AFamily` (disproving $(0, 0, 0) \notin \mathcal{D}(A_1, A_2, A_3)'$ on line 382).

- **Amended statement (`Papers/arxiv_2607_23113/PeriodicExamples.lean`)**:
  Using $A_2 = A_1^c$ and $A_3 = (A_1 - 1)^c$, membership $(x_1, x_2, x_3) \in \mathcal{D}(A_1, A_2, A_3)$ reduces to $\mathbf{1}_{A_1 + x_1} + \mathbf{1}_{A_1 - 1} = \mathbf{1}_{A_1 + x_2} + \mathbf{1}_{A_1 + x_3 - 1}$ modulo meager sets, yielding the exact characterization (`Papers.arxiv_2607_23113.meagreRelSet_example3AFamily_eq`):
  $$\mathcal{D}(A_1, A_2, A_3) = \left\{(x_1, x_2, x_3) \in \mathbb{R}^3 : (x_2 - x_1 \in 3\mathbb{Z} \text{ and } x_3 \in 3\mathbb{Z}) \text{ or } (x_2 + 1 \in 3\mathbb{Z} \text{ and } x_3 - x_1 - 1 \in 3\mathbb{Z})\right\}.$$
  Moreover, on the open unit ball around the origin (`Papers.arxiv_2607_23113.meagreRelSet_example3AFamily_inter_ball_zero_one` and `Papers.arxiv_2607_23113.apply_two_eq_zero_of_mem_meagreRelSet_example3AFamily_of_mem_ball`),
  $$\mathcal{D}(A_1, A_2, A_3) \cap (-1, 1)^3 = \{(t, t, 0) : t \in (-1, 1)\},$$
  so $(0, 0, 0)$ admits no accumulation in $\mathcal{D}(A_1, A_2, A_3)$ by vectors with *all three* coordinates nonzero (consistent with Theorem 2.11), and $\Delta_3 \not\subseteq \mathcal{D}(A_1, A_2, A_3)$ (`Papers.arxiv_2607_23113.not_principalDiag_subset_meagreRelSet_example3AFamily`), while $A_1 \cup A_2 \cup A_3 = \mathbb{R}$ and $A_1 \cap A_2 \cap A_3 = \emptyset$ hold as stated (`Papers.arxiv_2607_23113.iUnion_example3AFamily`, `Papers.arxiv_2607_23113.iInter_example3AFamily`).

## Source & Attribution

- **Title**: *Linear relations modulo meager sets*
- **Authors**: Marek Balcerzak and Paolo Leonetti
- **Source**: [https://arxiv.org/abs/2607.23113](https://arxiv.org/abs/2607.23113) (`arXiv:2607.23113v1`, `arXiv math.GN`, dated 2026-07-25; no explicit version suffix `vN` is recorded in `SOURCE_LICENSE.txt`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the CC0 1.0 Universal Public Domain Dedication (`SOURCE_LICENSE.txt`; no separate copyright reservation line appears in `main8.tex`).
- **Source Paper License**: CC0 1.0 Universal (`CC0 1.0`) Public Domain Dedication — [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) (full text: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties or representations of any kind, as set forth in Section 4(b) of the CC0 1.0 legal code ([https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2607.23113/` (exported via `Papers/arxiv-2607.23113.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2607.23113`. No endorsement by, or affiliation with, the original authors is implied.

## Mathematical Scope & Highlights

1. **Stabilizers and Linear Relations Modulo Meager Sets (`Defs.lean`)**:
   - Models the single-set translation stabilizer $\mathcal{D}(A) = \{x \in X : A + x \sim A\}$ (`Papers.arxiv_2607_23113.meagreStabilizer`) and the multi-set indicator relation loci $\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k)$ (`Papers.arxiv_2607_23113.meagreLinearRelSet`) and $\mathcal{D}(A_1,\dots,A_k)$ (`Papers.arxiv_2607_23113.meagreRelSet`) on arbitrary topological additive groups `[TopologicalSpace X] [AddGroup X] [IsTopologicalAddGroup X]`.
   - Proves that the diagonal slice $\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k) \cap \Delta_k$ and $\mathcal{D}(A)$ are additive subgroups (`Papers.arxiv_2607_23113.meagreDiagStabilizerAddSubgroup`, `Papers.arxiv_2607_23113.meagreStabilizerAddSubgroup`) without assuming commutativity or nonzero weights, and proves closedness of $\mathcal{D}_{\alpha_1,\dots,\alpha_k}(A_1,\dots,A_k)$ (`Papers.arxiv_2607_23113.isClosed_meagreLinearRelSet`) for sets with the Baire property in every topological group (removing the sequential-space and Hausdorff assumptions via Banach's category theorem from `PaperLib.Topology.Baire.BanachCategory`).
   - Establishes the closed additive subgroup dichotomy on $\mathbb{R}$ (`Papers.arxiv_2607_23113.exists_eq_zmultiples_or_eq_top_of_isClosed`, via `PaperLib.Topology.Instances.Real`), coordinate elimination for meager/comeager factors, modulo-meager partitions (`Papers.arxiv_2607_23113.IsModMeagrePartition`), and distinct finite-sum equivalence $|\mathrm{FS}(\alpha_1,\dots,\alpha_k)| = 2^k$ (`Papers.arxiv_2607_23113.hasDistinctFiniteSums_iff_ncard_finiteSums`).

2. **Topological Zero-One Laws in Banach Spaces and on $\mathbb{R}$ (`BanachZeroOne.lean`)**:
   - Proves the equivalence `(A1) ↔ (A2) ↔ (A3)` and the nowhere-dense dichotomy for Baire-measurable subsets of any normed real vector space that is a Baire space (`Papers.arxiv_2607_23113.meagreStabilizer_normed_baire_tfae`) and hence any real Banach space (`Papers.arxiv_2607_23113.meagreStabilizer_banach_tfae`, `Papers.arxiv_2607_23113.meagreStabilizer_eq_univ_or_isNowhereDense`).
   - Proves the six-way equivalence `(A1)–(A6)` in one-dimensional real Banach spaces (`Papers.arxiv_2607_23113.meagreStabilizer_one_dim_tfae`) and on $\mathbb{R}$ (`Papers.arxiv_2607_23113.meagreStabilizer_real_six_tfae`), the sequential six-way equivalence `(B1)–(B6)` and isolated-zero dichotomy (`Papers.arxiv_2607_23113.meagreStabilizer_real_seq_tfae`, `Papers.arxiv_2607_23113.meagreStabilizer_eq_univ_or_isolated_zero`), and the $\mathbb{Q}$-linear-independence corollary (`Papers.arxiv_2607_23113.residualEq_empty_or_univ_of_linearIndependent_rat`).
   - Formalizes both sharpness counterexamples from Section 2.1: the clopen cylinder $\{x \in 2^\omega : x_0 = 0\}$ in the Cantor Polish group `ℕ → ZMod 2` (`Papers.arxiv_2607_23113.cantorZeroCylinder_counterexample`) and the open slab $\mathbb{R}^{d-1} \times (0, 1)$ in `EuclideanSpace ℝ (Fin d)` for $d \ge 2$ (`Papers.arxiv_2607_23113.euclideanSlab_counterexample`).

3. **Shifted Intersections & Connected-Component Endpoint Calculus (`ShiftedIntersections.lean`)**:
   - Proves the normed-space boundary-ball inclusion (`Papers.arxiv_2607_23113.iInter_add_singleton_subset_iUnion_ball_frontier`), the isolated-boundary non-frontier lemma (`Papers.arxiv_2607_23113.not_mem_frontier_iInter_add_singleton_of_derivedSet_frontier_eq_empty`), the local shifted left-endpoint formula (`Papers.arxiv_2607_23113.exists_sInf_connectedComponentIn_iInter_add_singleton_eq`), meagerness of intersections invariant modulo $\mathscr{M}$ under small nonzero shifts (`Papers.arxiv_2607_23113.isMeagre_iInter_of_tendsto_zero_iInter_add_singleton_residualEq`, via regular-open representatives from `PaperLib.Topology.Baire.RegularOpen`), and the union-of-intersections meager/comeager dichotomy (`Papers.arxiv_2607_23113.isMeagre_or_mem_residual_iUnion_biInter_of_tendsto_zero`, `Papers.arxiv_2607_23113.isMeagre_or_mem_residual_biUnion_finpartition_of_tendsto_zero`).

4. **Distinct Finite Sums, Two-Set Partitions, and General Equal Weights (`DistinctSums.lean`, `TwoSets.lean`, `PeriodicExamples.lean`, `EqualWeights.lean`)**:
   - Proves the four-way equivalence `(C1)–(C4)` and local coordinate-vanishing dichotomy under distinct finite sums (`Papers.arxiv_2607_23113.meagreLinearRelSet_distinctFiniteSums_tfae`, `Papers.arxiv_2607_23113.meagreLinearRelSet_eq_univ_or_exists_nhds_zero_forall_exists_coord_eq_zero`), verified on dyadic powers $\alpha_i = 2^i$.
   - Proves the two-set equal-weight characterization `(D1)–(D4)` (`Papers.arxiv_2607_23113.meagreRelSet_fin_two_tfae`) together with the $\Delta_2 + (\{0\} \times r\mathbb{Z})$ coset identity and concrete witnesses for $r = 0$, $r = 3 > 0$, and non-partition pairs.
   - Formalizes the general $k \ge 2$ equal-weight equivalences `(E1) ↔ (E2) ↔ (E3) ↔ (E5)` without boundary restrictions (`Papers.arxiv_2607_23113.meagreRelSet_general_four_tfae`) and the full six-way equivalence `(E1)–(E6)` under isolated boundaries (`Papers.arxiv_2607_23113.meagreRelSet_isolated_frontier_tfae`) and its modulo-meager boundary relaxation (`Papers.arxiv_2607_23113.meagreRelSet_exists_isolated_frontier_tfae`), together with the Cantor-complement example, the dyadic oscillating set $A_\star$ whose boundary accumulates at $\{0, 1\}$ for every modulo-meager representative (`Papers.arxiv_2607_23113.zero_one_subset_derivedSet_frontier_of_residualEq_dyadicOscillatingSet`), both $k = 3$ and $k = 4$ local sharpness examples, and the periodic floor-residue families of Examples 2.9–2.10 (including the repaired characterization of Example 2.9).

## Module Overview

| Module | Lines | Source Coverage (`main8.tex`) |
|:--- | ---: |:--- |
| [`Papers/arxiv-2607.23113/Defs.lean`](Papers/arxiv_2607_23113/Defs.lean) | 1,442 | Sec. 2 definitions, Remark 2.6, Sec. 3.1 Lemmas 3.1–3.3 |
| [`Papers/arxiv-2607.23113/ShiftedIntersections.lean`](Papers/arxiv_2607_23113/ShiftedIntersections.lean) | 771 | Sec. 3.2 Lemmas 3.4 & 3.6 (Remark 3.5), Sec. 3.3 Lemma 3.7, Remark 3.8, Prop. 3.9 |
| [`Papers/arxiv-2607.23113/BanachZeroOne.lean`](Papers/arxiv_2607_23113/BanachZeroOne.lean) | 1,074 | Sec. 2.1 & Sec. 4 Theorem 2.1, Remarks 2.2, 2.3, 4.1, Corollaries 2.4–2.5 |
| [`Papers/arxiv-2607.23113/DistinctSums.lean`](Papers/arxiv_2607_23113/DistinctSums.lean) | 554 | Sec. 2.2 & Sec. 4 Theorem 2.7 and dyadic/sharpness witnesses |
| [`Papers/arxiv-2607.23113/PeriodicExamples.lean`](Papers/arxiv_2607_23113/PeriodicExamples.lean) | 1,409 | Sec. 2.2 Examples 2.9–2.10 (disproofs, amended formula, and $k = 3$ partition) |
| [`Papers/arxiv-2607.23113/TwoSets.lean`](Papers/arxiv_2607_23113/TwoSets.lean) | 822 | Sec. 2.2 & Sec. 4 Theorem 2.8 and $r = 0$, $r = 3$, non-partition witnesses |
| [`Papers/arxiv-2607.23113/EqualWeights.lean`](Papers/arxiv_2607_23113/EqualWeights.lean) | 1,459 | Sec. 2.2 & Sec. 4 Theorem 2.11, Remark 2.12 ($A_\star$), Prop. 2.13, sharpness examples |
| [`Papers/arxiv-2607.23113.lean`](Papers/arxiv_2607_23113/) | 125 | Root paper umbrella re-exporting all 7 modules |

## Source-to-Lean Correspondence

| Source Item (`main8.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1, Theorem 2.1 (label `thm:maincategorycaseone`, lines 180–200) | `BanachZeroOne.lean` | `meagreStabilizer_banach_tfae`, `meagreStabilizer_eq_univ_or_isNowhereDense`, `meagreStabilizer_one_dim_tfae`, `meagreStabilizer_real_six_tfae` |
| Sec. 2.1, Remark 2.2 (label `rmk:notalltopgroups`, lines 204–206) | `BanachZeroOne.lean` | `cantorZeroCylinder`, `meagreStabilizer_cantorZeroCylinder`, `cantorZeroCylinder_counterexample` |
| Sec. 2.1, Remark 2.3 (label `rmk:notdimensiongreaterone`, lines 208–210) | `BanachZeroOne.lean` | `euclideanSlab`, `meagreStabilizer_euclideanSlab`, `euclideanSlab_counterexample` |
| Sec. 2.1, Corollary 2.4 (label `cor:onedimensional`, lines 217–250) | `BanachZeroOne.lean` | `distinctPairDistInf`, `meagreStabilizer_real_seq_tfae`, `meagreStabilizer_eq_univ_or_isolated_zero`, `meagreStabilizer_eq_univ_or_exists_nhds_inter_eq_singleton_zero` |
| Sec. 2.1, Corollary 2.5 (label `cor:Qlinearlyindependent`, lines 268–275) | `BanachZeroOne.lean` | `residualEq_empty_or_univ_of_linearIndependent_rat`, `residualEq_empty_or_univ_of_linearIndepOn_rat`, `linearIndependent_rat_one_sqrt_two` |
| Sec. 2.2, Remark 2.6 (label `rmk:atleastonemeagercomeager`, lines 292–299) | `Defs.lean` | `mem_meagreLinearRelSet_succ_iff_init`, `meagreLinearRelSet_succ_eq_preimage_init`, `meagreLinearRelSet_eq_univ_of_forall_isMeagre_or_mem_residual` |
| Sec. 2.2, Theorem 2.7 (label `thm:distinctFS`, lines 319–338) | `DistinctSums.lean` | `meagreLinearRelSet_distinctFiniteSums_tfae`, `meagreLinearRelSet_eq_univ_or_exists_nhds_zero_forall_exists_coord_eq_zero`, `hasDistinctFiniteSums_two_pow` |
| Sec. 2.2, Theorem 2.8 (label `thm:twodimensional`, lines 348–370) | `TwoSets.lean` | `meagreRelSet_fin_two_tfae`, `meagreRelSet_fin_two_compl_tfae`, `setOf_fin_two_add_mul_int_eq_principalDiag_add_prependZero` |
| Sec. 2.2, Example 2.9 (label `example:3A`, lines 373–383) | `PeriodicExamples.lean` | `example3AFamily`, `one_neg_one_zero_notMem_meagreRelSet_example3AFamily`, `zero_mem_derivedSet_meagreRelSet_example3AFamily`, `meagreRelSet_example3AFamily_eq` |
| Sec. 2.2, Example 2.10 (label `example:3B`, lines 385–392) | `PeriodicExamples.lean` | `example3BFamily`, `meagreRelSet_example3BFamily_eq`, `not_isModMeagrePartition_example3BFamily`, `exists_isModMeagrePartition_example3BFamily` |
| Sec. 2.2, Theorem 2.11 (label `thm:generalcase`, lines 399–444) | `EqualWeights.lean` | `meagreRelSet_isolated_frontier_tfae`, `principalDiag_subset_meagreRelSet_or_exists_nhds_exists_coord_eq_zero`, `meagreRelSet_three_sets_isolated_frontier_iff` |
| Sec. 2.2, Remark 2.12 (label `rmk:nonemptyaccboundary`, equation `eq:Astar`, lines 446–463) | `EqualWeights.lean` | `meagreRelSet_exists_isolated_frontier_tfae`, `cantorSet_compl_isolated_frontier_rep`, `dyadicOscillatingSet`, `zero_one_subset_derivedSet_frontier_of_residualEq_dyadicOscillatingSet` |
| Sec. 2.2, Proposition 2.13 (label `prop:equivalentE1E5`, lines 482–484) | `EqualWeights.lean` | `meagreRelSet_general_four_tfae` |
| Sec. 2.2, Sharpness examples (lines 466–479 and 486–501) | `EqualWeights.lean` | `zeroCoordAccumulationFamily_sharpness`, `fourHalfLinesFamily_sharpness` |
| Sec. 3.1, Lemma 3.1 (label `lem:DAsubgroup`, lines 523–536) | `Defs.lean` | `meagreDiagStabilizerAddSubgroup`, `meagreStabilizerAddSubgroup`, `meagreLinearRelSet_inter_principalDiag_eq` |
| Sec. 3.1, Lemma 3.2 (label `lem:DAclosed`, lines 564–574) | `Defs.lean` | `isClosed_setOf_sum_indicator_add_singleton_residualEq_zero`, `isClosed_meagreLinearRelSet`, `isClosed_meagreRelSet`, `isClosed_meagreStabilizer` |
| Sec. 3.1, Lemma 3.3 (label `lem:closedadditivesubgroup`, lines 615–617) | `Defs.lean` | `exists_eq_zmultiples_or_eq_top_of_isClosed`, `exists_coe_eq_range_zsmul_or_eq_univ_of_isClosed` |
| Sec. 3.2, Lemma 3.4 & Remark 3.5 (label `lem:intersection`, lines 624–647) | `ShiftedIntersections.lean` | `iInter_add_singleton_subset_iUnion_ball_frontier`, `iInter_add_singleton_subset_iUnion_ball_frontier_sup'` |
| Sec. 3.2, Lemma 3.6 (label `lem:mainideaintersections`, lines 650–658) | `ShiftedIntersections.lean` | `not_mem_frontier_iInter_add_singleton_of_derivedSet_frontier_eq_empty` |
| Sec. 3.3, Lemma 3.7 & Remark 3.8 (labels `lem:twodimensionalcase`, `rmk:lemmaonedimension`, lines 792–915) | `ShiftedIntersections.lean` | `isMeagre_iInter_of_tendsto_zero_iInter_add_singleton_residualEq`, `exists_sInf_connectedComponentIn_iInter_add_singleton_eq` |
| Sec. 3.3, Proposition 3.9 (label `prop:generaldimensionalcasenew`, lines 918–936) | `ShiftedIntersections.lean` | `isMeagre_or_mem_residual_iUnion_biInter_of_tendsto_zero`, `isMeagre_or_mem_residual_biUnion_finpartition_of_tendsto_zero` |
| Sec. 4, Remark 4.1 (label `rmk:noncomplete`, lines 1242–1248) | `BanachZeroOne.lean` | `meagreStabilizer_normed_baire_tfae`, `meagreStabilizer_eq_univ_or_isNowhereDense_of_baireSpace` |

## Source Statement Notes

All main theorems, propositions, lemmas, and corollaries hold as stated (or in strictly greater generality). One statement discrepancy in Section 2.2, Example 2.9 (label `example:3A`), together with compiling Lean counterexamples and the exact amended formula, is documented in `## Formalization Notes`.
