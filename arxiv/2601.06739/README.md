# Probabilities of Random Monomial Ideals Associated to Large Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Probabilities of random monomial ideals associated to large graphs*
(`arXiv:2601.06739v1`) by Daniel Munoz George, Humberto Muñoz-George, and Kevin Muñoz George.

## Source & Attribution

- **Title**: *Probabilities of random monomial ideals associated to large graphs*
- **Author(s)**: Daniel Munoz George, Humberto Muñoz-George, Kevin Muñoz George
- **Copyright**: Copyright © 2026 Daniel Munoz George, Humberto Muñoz-George, Kevin Muñoz George (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06739v1 (`arXiv:2601.06739v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, corollary, and concrete example in the compiled source
`Random_monomial_ideals.tex` (`arXiv:2601.06739v1`) is formalized and proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or
unproved assumptions. All cited background results in combinatorial commutative algebra—the
Simis–Vasconcelos–Villarreal / Gitler–Villarreal edge-ideal normality criterion, Villarreal's
bipartite cover-ideal normality theorem, the Dupont–Muñoz George–Villarreal duality criterion for
$\beta_0(G) \le 2$, Villarreal's minimal vertex cover / associated prime characterization, and
both Jaramillo–Villarreal bounds ($\mathrm{reg}(S/I) \le \dim(S/I)$ and
$\mathrm{v}(I(\mathcal{C})) \le \beta_0(\mathcal{C})$)—are proved from scratch under standard Lean
axioms in reusable `PaperLib` modules.

Two minor source discrepancies (an edge typo `(6,3)` vs `(6,4)` in Notation 4.1(1) and a factor-of-$2$
symmetry overcount in the expectation formula for $Y_T(n, p)$) are documented with formal
counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper section / result | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 2: Random edge-ideal distribution | `Papers.arxiv_2601_06739.Basic` | `erdosRenyiMeasure_real_edgeIdeal_eq`, `erdosRenyiMeasure_real_edgeIdeal_eq_of_pairs` |
| Section 2: Main theorem on $I(\mathcal{G})$ normality & remark | `Papers.arxiv_2601_06739.MainResults` | `tendsto_prob_isNormalIdeal_edgeIdeal_one`, `tendsto_prob_isNormalIdeal_edgeIdeal_zero`, `mul_one_sub_rpow_three_halves_le` |
| Section 2: Main theorems on $I_c(\mathcal{G})$ normality | `Papers.arxiv_2601_06739.MainResults` | `tendsto_prob_isNormalIdeal_coverIdeal_one`, `tendsto_prob_not_isNormalIdeal_coverIdeal_and_indepNum_le_two_zero` |
| Section 2: Krull dimension threshold & concentration | `Papers.arxiv_2601_06739.MainResults` | `tendsto_prob_le_ringKrullDim_edgeIdeal_zero`, `tendsto_prob_le_ringKrullDim_edgeIdeal_one`, `tendsto_prob_ringKrullDim_edgeIdeal_eq_one` |
| Section 2: Jaramillo–Villarreal regularity bound | `PaperLib.RingTheory.GradedResolution.VNumber` | `Ideal.polyReg_quotientIdealObj_le_ringKrullDim`, `SimpleGraph.polyReg_quotientIdealObj_edgeIdeal_le_indepNum` |
| Section 2: Regularity asymptotic upper bound | `Papers.arxiv_2601_06739.MainResults` | `tendsto_prob_polyReg_edgeIdeal_le_sub_one` |
| Section 2: $v$-number & Jaramillo–Villarreal bound | `PaperLib.RingTheory.GradedResolution.VNumber` | `Ideal.vNumber`, `Ideal.vNumberAt`, `Hypergraph.vNumber_edgeIdeal_le_of_isIndepSet_ncard_le`, `SimpleGraph.vNumber_edgeIdeal_le_indepNum` |
| Section 2: $v$-number asymptotic upper bound | `Papers.arxiv_2601_06739.MainResults` | `tendsto_prob_vNumber_edgeIdeal_le_sub_one`, `tendsto_prob_vNumberNat_edgeIdeal_le_sub_one` |
| Section 3: Five-vertex edge/cover ideal example (Fig. 6) | `Papers.arxiv_2601_06739.Basic` | `exampleFig6Graph`, `exampleFig6Graph_edgeIdeal`, `exampleFig6Graph_coverIdeal` |
| Section 3: Minimal vertex covers & associated primes | `PaperLib.RingTheory.StanleyReisner.EdgeIdealNormality` | `Hypergraph.isMinimalVertexCover_iff_mem_associatedPrimes`, `SimpleGraph.isMinimalVertexCover_iff_mem_associatedPrimes` |
| Section 3: Hochster configurations & normality criteria | `PaperLib.RingTheory.StanleyReisner.HochsterConfig`, `PaperLib.RingTheory.StanleyReisner.EdgeIdealNormality` | `SimpleGraph.HochsterConfig`, `SimpleGraph.HasHochsterConfig`, `SimpleGraph.isNormalIdeal_edgeIdeal_iff`, `SimpleGraph.IsBipartite.isNormalIdeal_coverIdeal`, `SimpleGraph.isNormalIdeal_coverIdeal_iff_compl_edgeIdeal`, `SimpleGraph.isNormalIdeal_coverIdeal_iff_not_compl_hasHochsterConfig` |
| Section 4: Model graphs $T$, $E_t$ and $Y_G(n, p)$ | `Papers.arxiv_2601_06739.Basic` | `graphT`, `graphEt`, `inducedSubgraphCount`, `paperGraphT` |
| Section 4: Moments, Chebyshev bound, and threshold for $T$ | `Papers.arxiv_2601_06739.TrianglePairMoments` | `expectation_inducedSubgraphCount_graphT`, `variance_inducedSubgraphCount_graphT_quarter_le`, `variance_inducedSubgraphCount_graphT`, `prob_zero_lt_inducedSubgraphCount_graphT_ge`, `tendsto_prob_inducedSubgraphCount_graphT_zero`, `tendsto_prob_inducedSubgraphCount_graphT_one` |
| Section 4: Moments, Chebyshev bound, and threshold for $E_t$ | `Papers.arxiv_2601_06739.EmptyAndCycleMoments` | `expectation_inducedSubgraphCount_graphEt`, `variance_inducedSubgraphCount_graphEt`, `prob_zero_lt_inducedSubgraphCount_graphEt_ge`, `tendsto_prob_inducedSubgraphCount_graphEt_zero`, `tendsto_prob_inducedSubgraphCount_graphEt_one` |
| Section 4: Cycle threshold for $p = o(1/n)$ | `Papers.arxiv_2601_06739.EmptyAndCycleMoments` | `tendsto_erdosRenyiMeasure_not_isAcyclic`, `tendsto_erdosRenyiMeasure_isAcyclic` |
| Section 5: Structural bridges & regime witnesses | `Papers.arxiv_2601_06739.Basic`, `Papers.arxiv_2601_06739.MainResults` | `le_ringKrullDim_quotient_edgeIdeal_iff`, `ringKrullDim_quotient_edgeIdeal_eq_iff`, `exists_regime_subcritical_inv_n`, `exists_regime_supercritical_pq_three_halves`, `exists_regime_krull_window` |

## Formalization Notes

This section records two minor discrepancies and one Lean-specific domain-guard clarification
identified during the formalization of `Random_monomial_ideals.tex` (`arXiv:2601.06739v1`,
submitted 2026-01-11). None of these items affects any of the main asymptotic theorems or
corollaries in Section 2.

### 1. Edge list typo in the definition of $T$ (Section 4, Notation 4.1)

- **Source location**: `Random_monomial_ideals.tex`, line 606 (Notation 4.1, item (1)).
- **Discrepancy**: The text lists the edges of $T$ on $V = \{1, \dots, 6\}$ as
  $E = \{(1,2), (2,3), (3,1), (4,5), (5,6), (6,3)\}$, with final edge $(6,3)$ rather than $(6,4)$.
  The literal edge list produces a connected graph consisting of a triangle $\{1, 2, 3\}$ with an
  attached path $3 - 6 - 5 - 4$, which admits no Hochster configuration. By contrast, Figure 4
  (line 626) draws the edge $(6, 4)$, and the proof strategy (Section 2, line 300),
  Remark after Theorem 3.4 (line 498), and the proof of Theorem 2.3 (line 863) all treat $T$ as
  the disconnected disjoint union of two triangles $K_3 \sqcup K_3$.
- **Lean witness**: In `Papers.arxiv_2601_06739.Basic`, `paperGraphT` models the literal edge
  list (under 0-based indexing on `Fin 6`, `{0,1}, {1,2}, {2,0}, {3,4}, {4,5}, {5,2}`), and
  `paperGraphT_connected` and `not_hasHochsterConfig_paperGraphT` prove that `paperGraphT` is
  connected and admits no Hochster configuration.
- **Repaired statement**: `graphT` (`SimpleGraph.k3DisjUnion`, edges `{0,1}, {1,2}, {2,0}, {3,4},
  {4,5}, {5,3}`) matches Figure 4 and satisfies `not_connected_graphT` and
  `hasHochsterConfig_graphT`.

### 2. Factor-of-$2$ symmetry overcount in $\mathbb{E}(Y_T(n, p))$ (Section 4, Proposition 4.3)

- **Source location**: `Random_monomial_ideals.tex`, line 651
  (Proposition 4.3, Equations (4.1)–(4.2)).
- **Discrepancy**: Equation (4.1) states
  $\mathbb{E}(Y_T(n, p)) = \binom{n}{6}\binom{6}{3} p^6 (1 - p)^9 = 20 \binom{n}{6} p^6 (1 - p)^9$.
  In the proof (line 662), choosing a $3$-element subset $A \subset V$ ($|V| = 6$) to form one
  triangle of $T = K_3 \sqcup K_3$ counts each unordered partition $\{A, V \setminus A\}$ twice
  because swapping $A$ and $V \setminus A$ yields the exact same graph on $V$. Consequently, there
  are $\frac{1}{2}\binom{6}{3} = 10$ distinct labelings of $K_3 \sqcup K_3$ on a fixed $6$-element
  vertex set $V$, so the exact expectation is
  \[
    \mathbb{E}(Y_T(n, p)) = 10 \binom{n}{6} p^6 (1 - p)^9.
  \]
- **Lean witness**: In `Papers.arxiv_2601_06739.TrianglePairMoments`,
  `erratum_expectation_T_counterexample` evaluates $n = 6$ and $p = 1/2$ under
  `ProbabilityTheory.erdosRenyiMeasure (Fin 6) ⟨1/2, _⟩`, proving
  $\mathbb{E}[Y_T(6, 1/2)] = 10 / 2^{15} \neq 20 / 2^{15}$.
- **Repaired statement and downstream impact**: `expectation_inducedSubgraphCount_graphT` proves
  $\mathbb{E}[Y_T(n, p)] = 10 \binom{n}{6} p^6 (1 - p)^9$. In the second-moment proof
  (lines 716–736), the overlap coefficients for $|V \cap W| \in \{2, 3, 5\}$ ($16, 36; 27, 1; 10$)
  have no overcount while the first $|V \cap W| = 4$ term ($24$ vs $12$) and the $|V \cap W| = 6$
  term ($20$ vs $10$) overcount by $2$. Because the binomial prefactors satisfy
  $\binom{n}{6}\binom{6}{k}\binom{n-6}{6-k} \le \frac{\binom{6}{k}}{6!\,(6-k)!}\, n^{12-k}$, the
  true leading coefficients across the eight terms are $(1/72, 1/32, 1/8, 1/216, 1/8, 1/24, 1/12,
  1/72)$, all at most $1/8 \le 1/4$ (`variance_inducedSubgraphCount_graphT_quarter_le`). Hence the
  eight-term inequality in Equation (4.2) (`variance_inducedSubgraphCount_graphT`) holds as stated,
  and since $(1/4)/10^2 = 1/400$, Corollary 4.4 (`prob_zero_lt_inducedSubgraphCount_graphT_ge`)
  and all subsequent threshold and normality results remain valid verbatim as stated.

### 3. Explicit nonzero-denominator domain guards (Section 4, Corollary 4.4, Proposition 4.6, Corollary 4.7)

- Because Lean's division on `ℝ` is total (with `x / 0 = 0`), the finite-volume inequalities that
  divide by powers of $p$ or $1 - p$ make explicit the nonzero-denominator hypotheses implicitly
  assumed by the fractions in the paper:
  - `prob_zero_lt_inducedSubgraphCount_graphT_ge` (Corollary 4.4) assumes `0 < (p : ℝ)` and
    `(p : ℝ) < 1`.
  - `variance_inducedSubgraphCount_graphEt` (Proposition 4.6) and
    `prob_zero_lt_inducedSubgraphCount_graphEt_ge` (Corollary 4.7) assume `(p : ℝ) < 1`.
- These guards are automatically satisfied eventually in all downstream asymptotic theorems, so the
  threshold and main results require no additional hypotheses.
