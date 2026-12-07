# Annihilating-Ideal Graphs and Orthogonality Graphs over $\mathbb{F}_2$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. Nikandish, *"Annihilating-Ideal Graphs and Orthogonality Graphs over
$\mathbb{F}_2$"* (`arXiv:2609.22769v2`), with all declarations placed in
`namespace Papers.arxiv_2609_22769` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Annihilating-Ideal Graphs and Orthogonality Graphs over $\mathbb{F}_2$*
- **Author**: R. Nikandish
- **Copyright**: Copyright © 2026 R. Nikandish (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2609.22769 (`arXiv:2609.22769v2`, `arXiv math.CO`, September 26, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as
  set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2609_22769/`
  (re-exported by `Papers/arxiv_2609_22769.lean`), together with `README.md`,
  constitute an AI-generated Lean 4 formalization adapted from `arXiv:2609.22769v2` by translating
  and formalizing its mathematical definitions, statements, computational tables, and proofs in
  Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, equations, lemmas, propositions, theorems,
and computational tables across Sections 1–4 of `arXiv:2609.22769v2` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction & Weak Perfection)**: The Behboodi–Rakeei annihilating-ideal graph
  $\mathbb{AG}(R)$ of a commutative ring (reusing `CommRing.annihilatingIdealGraph` from
  `PaperLib.RingTheory.Ideal.Annihilating`), weakly perfect graphs ($\chi(G) = \omega(G)$,
  formalized in `ℕ∞` as `G.chromaticNumber = G.ecliqueNum`), the reduced-ring product benchmarks
  $\mathbb{AG}(F_1 \times F_2) \cong K_2$ for fields $F_1, F_2$ and
  $\mathbb{AG}(\prod_{i \in \iota} F_i)$ (`ℕ → ZMod 2`) for infinite families of fields, and the
  refutation of Behboodi and Rakeei's weak-perfection conjecture for non-reduced commutative rings
  via the explicit $64$-element local ring $R_4$.
- **Section 2 (A Local Ring over $\mathbb{F}_2$ and Its Annihilating-Ideal Graph)**: The finite
  commutative local ring
  $$R_n = \frac{\mathbb{F}_2[x_1, \ldots, x_n, z]}{(z^2,\, z x_i,\, x_i x_j\ (i \neq j),\, x_i^2 - z)}$$
  constructed as a multivariate polynomial quotient over $\mathbb{F}_2$, its normal form and order
  $|R_n| = 2^{n+2}$, maximal ideal $\mathfrak{m} = (x_1, \ldots, x_n, z)$ with $\mathfrak{m}^2 = (z)$
  ($n \ge 1$) and $\mathfrak{m}^3 = 0$, the dot-product multiplication formula, containment
  $z \in I$ for every nonzero proper ideal $I$, the bijection $U \mapsto I_U = (z) + U$ between
  subspaces of $\mathbb{F}_2^n$ and nonzero proper (equivalently nonzero annihilating) ideals of
  $R_n$, the graph isomorphism $\mathbb{AG}(R_n) \cong \mathcal{O}_n$ onto the subspace
  orthogonality graph, the universal socle vertex $(z)$ and reduction formulas to
  $\mathcal{O}_n^* = \mathcal{O}_n - \{0\}$, and the lower bound
  $$\omega(\mathcal{O}_n^*) \ge \max\left(n,\, \sum_{k=1}^{\lfloor n/2 \rfloor} \binom{\lfloor n/2 \rfloor}{k}_2\right).$$
- **Section 3 (The Case $n = 4$: A Counterexample of Order $64$)**: Exact cardinalities
  $|R_4| = 64$, $|V(\mathcal{O}_4^*)| = 66$, and $|V(\mathbb{AG}(R_4))| = 67$; the bound $|S| \le 4$
  for pairwise orthogonal nonzero vectors in $\mathbb{F}_2^4$; the bound $|\mathcal{C}| \le 4$ (with
  totally isotropic equality characterization) for cliques in $\mathcal{O}_4^*$ containing a
  $2$-dimensional subspace, yielding $\omega(\mathcal{O}_4^*) = 4$ and
  $\omega(\mathbb{AG}(R_4)) = 5$; the $13$-vertex induced line subgraph $H \le \mathcal{O}_4^*$ with
  $36$ edges, $\omega(H) = 3$, and $\chi(H) = 5$ (proved via the paper's fractional vertex-weight
  bound); and the exact $5$-coloring of $\mathcal{O}_4^*$ from Table 1 (`nikandishFiveColoring`,
  with color classes of sizes $29, 20, 9, 6, 2$ in `nikandishFiveColoring_class_cards`), proving
  $\chi(\mathcal{O}_4^*) = 5$ and
  $$\omega(\mathbb{AG}(R_4)) = 5 < 6 = \chi(\mathbb{AG}(R_4)).$$
- **Section 4 (Further Computations and Structural Bounds)**: All verified entries of Tables 2 and 3
  for $n \in \{1, \ldots, 7\}$, including weak perfection of $\mathcal{O}_n^*$ and $\mathbb{AG}(R_n)$
  for $n \in \{1, 2, 3\}$, the second counterexample at $n = 5$
  ($\omega(\mathcal{O}_5^*) = 5 < 8 = \chi(\Gamma_5) = \chi(\mathcal{O}_5^*)$ and
  $\omega(\mathbb{AG}(R_5)) = 6 < 9 = \chi(\mathbb{AG}(R_5))$), the isotropic $3$-space $T$ giving
  exact clique numbers $\omega(\mathcal{O}_6^*) = 15$ ($\omega(\mathbb{AG}(R_6)) = 16$) and
  $\omega(\mathcal{O}_7^*) = 16$ ($\omega(\mathbb{AG}(R_7)) = 17$), the Euclidean-dual clique size
  bound $|\mathcal{C}| \le 1 + \sum_{j=1}^{n-r} \binom{n-r}{j}_2$ (Proposition 4.1), and the line
  graph embedding $\Gamma_n \hookrightarrow \mathcal{O}_n^*$ with $\chi(\Gamma_n) \le \chi(\mathcal{O}_n^*)$
  and $\chi(\Gamma_4) = 5$. Problems 4.2–4.4 at the end of Section 4 (along with $\chi(\mathcal{O}_6^*)$
  and $\chi(\mathcal{O}_7^*)$, listed as `"not determined"` in Tables 2 and 3) are open questions
  posed by the author and are not claimed as theorems.

## Module Structure

| Module | Lines | Mathematical Contents |
|:--- | ---: |:--- |
| `Papers/arxiv_2609_22769.lean` | 146 | Root re-export umbrella and documentation |
| `Papers/arxiv_2609_22769/AnnihilatingIdealGraph.lean` | 659 | Section 1 $\mathbb{AG}(R)$ (recalling `CommRing.annihilatingIdealGraph`) and `IsWeaklyPerfect` (via `G.ecliqueNum` in `ℕ∞`), $\mathbb{AG}(F_1 \times F_2) \cong K_2$ and infinite product benchmarks $\mathbb{AG}(\prod_i F_i)$, Section 2 universal-vertex join formulas, Section 3 weighted independent-set chromatic bound |
| `Papers/arxiv_2609_22769/NikandishRing.lean` | 1,281 | Section 2 multivariate polynomial quotient $R_n$, normal form, $|R_n| = 2^{n+2}$, local ring structure, Proposition 2.1, Theorem 2.2, and orthogonality criterion $I_U I_W = 0 \iff U \le W^\perp$ |
| `Papers/arxiv_2609_22769/OrthogonalityGraph.lean` | 1,212 | Section 2 $\mathcal{O}_n, \mathcal{O}_n^*$, Gaussian $2$-binomial counts, Eq. (5) clique lower bound, Section 3 Lemmas 3.1–3.2 and $\omega(\mathcal{O}_4^*) = 4$, Section 4 Proposition 4.1 and vector orthogonality graph $\Gamma_n$ |
| `Papers/arxiv_2609_22769/SubgraphH.lean` | 552 | Section 3 Proposition 3.4: $13$-vertex induced line subgraph $H \le \mathcal{O}_4^*$ with $36$ edges, $\omega(H) = 3$, $\chi(H) = 5$, and $5 \le \chi(\Gamma_4) \le \chi(\mathcal{O}_4^*)$ |
| `Papers/arxiv_2609_22769/Table1Coloring.lean` | 352 | Section 3 Table 1 explicit proper $5$-coloring of $\mathcal{O}_4^*$ (`nikandishSubspaceColor`, `nikandishFiveColoring`, class sizes $(29, 20, 9, 6, 2)$) |
| `Papers/arxiv_2609_22769/CounterexampleFour.lean` | 345 | Section 2 Theorem 2.4 ($\mathbb{AG}(R_n) \simeq_g \mathcal{O}_n$) and Eqs. (2)–(4), Section 3 Theorem 3.3, $\chi(\Gamma_4) = \chi(\mathcal{O}_4^*) = 5$, Theorem 3.5 ($\omega(\mathbb{AG}(R_4)) = 5 < 6 = \chi(\mathbb{AG}(R_4))$), and refutation of Conjecture 1.1 |
| `Papers/arxiv_2609_22769/SmallDimensions.lean` | 720 | Section 4 Tables 2 and 3: ring orders and vertex counts for $n \in \{1, 2, 3, 5, 6, 7\}$, weak perfection for $n \in \{1, 2, 3\}$, and exact clique numbers $\omega(\mathcal{O}_6^*) = 15$, $\omega(\mathcal{O}_7^*) = 16$ |
| `Papers/arxiv_2609_22769/DimensionFive.lean` | 814 | Section 4 Tables 2 and 3: second counterexample at $n = 5$ ($\omega(\mathcal{O}_5^*) = 5 < 8 = \chi(\Gamma_5) = \chi(\mathcal{O}_5^*)$ and $\omega(\mathbb{AG}(R_5)) = 6 < 9 = \chi(\mathbb{AG}(R_5))$) |

## Source-to-Lean Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2609_22769`:

| Paper Item (`arXiv:2609.22769v2`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1: $\mathbb{AG}(R)$ and domain emptiness | `annihilatingIdealGraph`, `ringEquivAnnihilatingIdealGraphIso`, `isEmpty_annihilatingIdeal_of_isDomain` | `AnnihilatingIdealGraph.lean` |
| Section 1: Weakly perfect graphs, $\mathbb{AG}(F_1 \times F_2)$, and $\mathbb{AG}(\prod_i F_i)$ | `IsWeaklyPerfect`, `isWeaklyPerfect_iff_eq_cliqueNum`, `isWeaklyPerfect_of_isPerfect`, `isWeaklyPerfect_annihilatingIdealGraph_prod_field`, `isWeaklyPerfect_annihilatingIdealGraph_pi_field`, `isWeaklyPerfect_annihilatingIdealGraph_nat_arrow_zmod2` | `AnnihilatingIdealGraph.lean` |
| Section 1: Refutation of Conjecture 1.1 | `exists_commRing_not_isWeaklyPerfect_annihilatingIdealGraph`, `not_forall_commRing_isWeaklyPerfect_annihilatingIdealGraph` | `CounterexampleFour.lean` |
| Section 2: Ring $R_n$, normal form, $|R_n| = 2^{n+2}$, local ring $\mathfrak{m}$ | `NikandishRing`, `NikandishRing.reprLinearEquiv`, `NikandishRing.card_eq`, `NikandishRing.instIsLocalRing`, `NikandishRing.maxIdeal_sq_eq_span_z`, `NikandishRing.maxIdeal_cube_eq_bot` | `NikandishRing.lean` |
| Section 2, Eq. (1): Dot-product multiplication in $R_n$ | `NikandishRing.vecEmb`, `NikandishRing.vecEmb_mul_vecEmb` | `NikandishRing.lean` |
| Section 2, Proposition 2.1: $z \in I$ for nonzero proper ideals $I$ | `NikandishRing.z_mem_of_ne_bot_of_ne_top` | `NikandishRing.lean` |
| Section 2, Theorem 2.2 & Eq. (2): Subspace-ideal bijection and vertex count | `NikandishRing.idealOfSubspaceEquiv`, `NikandishRing.idealOfSubspaceAnnEquiv`, `natCard_submodule_f2`, `NikandishRing.natCard_annihilatingIdeal_eq_sum_qBinom` | `NikandishRing.lean`, `OrthogonalityGraph.lean`, `CounterexampleFour.lean` |
| Section 2, Definition 2.3 & Theorem 2.4: Graphs $\mathcal{O}_n, \mathcal{O}_n^*$ and $\mathbb{AG}(R_n) \cong \mathcal{O}_n$ | `subspaceOrthogGraph`, `nonzeroSubspaceOrthogGraph`, `NikandishRing.idealOfSubspace_mul_eq_bot_iff`, `NikandishRing.annihilatingIdealGraphIso` | `NikandishRing.lean`, `OrthogonalityGraph.lean`, `CounterexampleFour.lean` |
| Section 2, Eqs. (3)–(4): Universal socle vertex $(z)$ | `isUniversal_chromaticNumber_eq_induce_ne_add_one`, `isUniversal_ecliqueNum_eq_induce_ne_add_one`, `isUniversal_cliqueNum_eq_induce_ne_add_one`, `NikandishRing.isUniversal_spanZVertex`, `NikandishRing.chromaticNumber_annihilatingIdealGraph`, `NikandishRing.cliqueNum_annihilatingIdealGraph` | `AnnihilatingIdealGraph.lean`, `CounterexampleFour.lean` |
| Section 2, Eq. (5): General clique lower bound for $\mathcal{O}_n^*$ | `pairedIsotropicSubspace`, `max_le_cliqueNum_nonzeroSubspaceOrthogGraph` | `OrthogonalityGraph.lean` |
| Section 3, Lemma 3.1: At most $4$ pairwise orthogonal nonzero vectors in $\mathbb{F}_2^4$ | `card_le_four_of_pairwise_dotProduct_eq_zero`, `ncard_le_four_of_pairwise_dotProduct_eq_zero` | `OrthogonalityGraph.lean` |
| Section 3, Lemma 3.2: Cliques containing a plane in $\mathcal{O}_4^*$ | `card_le_four_of_isClique_of_mem_finrank_two`, `isSelfOrthogonal_of_isClique_of_mem_finrank_two_of_card_eq_four`, `exists_isNClique_four_of_finrank_two_of_isSelfOrthogonal` | `OrthogonalityGraph.lean` |
| Section 3, Theorem 3.3: $\omega(\mathcal{O}_4^*) = 4$ and $\omega(\mathbb{AG}(R_4)) = 5$ | `cliqueNum_nonzeroSubspaceOrthogGraph_four`, `NikandishRing.cliqueNum_annihilatingIdealGraph_four` | `OrthogonalityGraph.lean`, `CounterexampleFour.lean` |
| Section 3, Proposition 3.4: $13$-vertex subgraph $H$ with $36$ edges, $\omega(H) = 3$, $\chi(H) = 5$ | `le_chromaticNumber_of_indep_weight_le`, `nikandishSubgraphH`, `natCard_edgeSet_nikandishSubgraphH`, `cliqueNum_nikandishSubgraphH`, `chromaticNumber_nikandishSubgraphH`, `five_le_chromaticNumber_nonzeroSubspaceOrthogGraph_four` | `AnnihilatingIdealGraph.lean`, `SubgraphH.lean` |
| Section 3, Table 1 & Theorem 3.5: Exact Table 1 $5$-coloring of $\mathcal{O}_4^*$ (class sizes $29, 20, 9, 6, 2$) and $\omega(\mathbb{AG}(R_4)) = 5 < 6 = \chi(\mathbb{AG}(R_4))$ | `nikandishSubspaceColor`, `nikandishFiveColoring`, `nikandishFiveColoring_class_cards`, `chromaticNumber_nonzeroSubspaceOrthogGraph_four`, `NikandishRing.chromaticNumber_annihilatingIdealGraph_four`, `NikandishRing.cliqueNum_lt_chromaticNumber_annihilatingIdealGraph_four`, `NikandishRing.not_isWeaklyPerfect_annihilatingIdealGraph_four`, `NikandishRing.nikandishRing_four_summary` | `Table1Coloring.lean`, `CounterexampleFour.lean` |
| Section 4, Tables 2 & 3, $n \in \{1, 2, 3\}$ | `isWeaklyPerfect_nonzeroSubspaceOrthogGraph_{one,two,three}`, `NikandishRing.isWeaklyPerfect_annihilatingIdealGraph_{one,two,three}` | `SmallDimensions.lean` |
| Section 4: Second counterexample at $n = 5$ ($\omega(\mathcal{O}_5^*) = 5$, $\chi(\mathcal{O}_5^*) = 8$) | `cliqueNum_nonzeroSubspaceOrthogGraph_five`, `chromaticNumber_vectorOrthogGraph_five`, `chromaticNumber_nonzeroSubspaceOrthogGraph_five`, `NikandishRing.cliqueNum_annihilatingIdealGraph_five`, `NikandishRing.chromaticNumber_annihilatingIdealGraph_five`, `NikandishRing.not_isWeaklyPerfect_annihilatingIdealGraph_five` | `DimensionFive.lean` |
| Section 4: Exact clique numbers $\omega(\mathcal{O}_6^*) = 15$ and $\omega(\mathcal{O}_7^*) = 16$ | `isSelfDual_pairedIsotropicSubspace_six`, `cliqueNum_nonzeroSubspaceOrthogGraph_six`, `NikandishRing.cliqueNum_annihilatingIdealGraph_six`, `finrank_euclideanDual_pairedIsotropicSubspace_seven`, `cliqueNum_nonzeroSubspaceOrthogGraph_seven`, `NikandishRing.cliqueNum_annihilatingIdealGraph_seven` | `SmallDimensions.lean` |
| Section 4, Proposition 4.1: Dual-subspace clique upper bound | `mem_clique_erase_le_euclideanDual`, `card_le_one_add_sum_qBinom_of_isClique_nonzeroSubspaceOrthogGraph`, `exists_le_half_and_card_le_of_isClique_nonzeroSubspaceOrthogGraph` | `OrthogonalityGraph.lean` |
| Section 4: Nonzero vector orthogonality graph $\Gamma_n$ | `vectorOrthogGraph`, `vectorOrthogGraphEmbedding`, `chromaticNumber_vectorOrthogGraph_le`, `chromaticNumber_vectorOrthogGraph_four`, `chromaticNumber_vectorOrthogGraph_five` | `OrthogonalityGraph.lean`, `CounterexampleFour.lean`, `DimensionFive.lean` |

## Formalization Notes

None.

## Building & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_22769'
lake exe axioms --module 'Papers.arxiv_2609_22769'
```
