# Rota–Baxter Operators on Truncated Polynomial Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Azhar Farooq, *Rota–Baxter Operators on Truncated Polynomial Algebras* (`arXiv:2605.15670`).

## Source & Attribution

- **Title**: *Rota–Baxter Operators on Truncated Polynomial Algebras*
- **Author(s)**: Azhar Farooq
- **Copyright**: Copyright © 2026 Azhar Farooq (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15670 (`arXiv:2605.15670v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, corollary, matrix parameterisation, and example in the compiled source `arXiv:2605.15670` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external axiom pillars or conditional hypotheses. While the preprint states standing dimension $n \ge 1$, all results hold uniformly for every $n \in \mathbb{N}$ and are formalized at that generality alongside concrete non-degenerate witnesses at $n = 2$ and $n = 3$.

## Module Structure & Source Mapping

All paper-specific declarations live inside `namespace Papers.arxiv_2605_15670` and are re-exported by [`Papers/arxiv_2605_15670.lean`](Papers/arxiv_2605_15670/):

| Source section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 1 & Section 2 | [`Preliminaries.lean`](Papers/arxiv_2605_15670/Preliminaries.lean) | Homogeneous ideal $\mathfrak{m} = (x_1, \dots, x_n)$ (`maxIdeal`), truncated polynomial algebra $R = K[x_1, \dots, x_n] / \mathfrak{m}^2$ (`TruncPolyAlg`), cotangent ideal $V = \mathfrak{m} / \mathfrak{m}^2 \subseteq R$ (`linPart`, `cotangentEquivLinPart`), direct-sum decomposition $R = K \oplus V$ (`isCompl_scalarRange_linPart`, `existsUnique_eq_algebraMap_add_linPart`), multiplication formula $(a + u)(b + v) = a b + a v + b u$ and $V \cdot V = 0$ (`algebraMap_add_mul_algebraMap_add`, `mul_eq_zero_of_mem_linPart`), canonical bases (`barXBasis`, `stdBasis`, `finBasis`), and dimension formulas $\dim_K V = n$, $\dim_K R = n + 1$. |
| Section 3 | [`WeightZero.lean`](Papers/arxiv_2605_15670/WeightZero.lean) | Lemma 3.2 (`range_le_linPart_of_isRotaBaxterOperator_zero`, `apply_one_mem_linPart_of_isRotaBaxterOperator_zero`, `map_linPart_le_of_isRotaBaxterOperator_zero`), Lemma 3.3 (`sq_eq_zero_of_isRotaBaxterOperator_zero`), Theorem 3.4 (`isRotaBaxterOperator_zero_iff`: weight-$0$ Rota–Baxter iff $\mathrm{im}(P) \subseteq V$ and $P^2 = 0$), Subsection 3.1 block-matrix form and $\mathcal{RB}_0$ parameterisation (`isRotaBaxterOperator_zero_iff_exists_wtZeroBlockMatrix`, `rotaBaxterZeroEquivParam`, `rotaBaxterZeroEquivMatrixParam`), and Example 3.5 for $n = 3$ (`isRotaBaxterOperator_zero_three_iff_exists_wtZeroFinFourMatrix`, `wtZeroNThreeSampleOp`). |
| Section 4 | [`WeightOne.lean`](Papers/arxiv_2605_15670/WeightOne.lean) | Lemma 4.1 nonzero-weight rescaling (`isRotaBaxterOperator_inv_smul_of_ne_zero`, `rotaBaxterRescaleEquiv`), Lemma 4.2 structural form (`wtOne_form_of_isRotaBaxterOperator_one`: $P(V) \subseteq V$, $P(1) \in \{0, -1\}$, and $L^2 + L = 0$ on $V$), Theorem 4.3 weight-$1$ classification (`isRotaBaxterOperator_one_iff`: $P(a + u) = \alpha a - Q(u)$ with $\alpha \in \{0, -1\}$ and $Q^2 = Q$), nonzero-weight classification (`isRotaBaxterOperator_of_ne_zero_iff`), Corollary 4.4 disjoint-union bijection $\mathcal{RB}_1 \simeq (\{0\} \times \mathcal{P}) \sqcup (\{-1\} \times \mathcal{P})$ (`rotaBaxterOneEquivDisjointIdempotents`), affine Zariski closedness, polynomial coordinate maps, and Zariski homeomorphism onto two disjoint copies of the variety of idempotent $n \times n$ matrices (`isClosed_affineZariski_idempotentMatrixCoordSet`, `isClosed_affineZariski_wtOneMatrixCoordSet`, `wtOneMatrixCoordHomeomorph`, `wtOneMatrixCoordHomeomorphSum`), plus non-scalar $n = 2$ witnesses (`wtOneAlphaZeroSampleOp`, `wtOneAlphaNegOneSampleOp`). |
