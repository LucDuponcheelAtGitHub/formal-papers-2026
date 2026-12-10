# Unit Fractions with Semiprime Denominators (Erdős Problem #306)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Shisheng Li's paper *Unit fractions with semiprime denominators: an elementary proof of Erdős Problem #306* (`arXiv:2609.32140`, version `v1`, submitted 2026-09-26, updated 2026-09-29).

## Formalization Notes

All 12 numbered statements in the source paper (Theorems 1.1 and 3.1, Lemmas 2.1, 4.1, and 8.1–8.4, Corollary 2.2, and Propositions 4.2, 7.1, and 9.1) are faithfully formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. No mathematical errata or substantive divergences from the paper's statements were required.

Minor formalization clarifications:
- **Unconditional Chebyshev bound (Lemma 2.1)**: In Section 2, the paper deduces the dyadic prime-counting bound $\pi(x) - \pi(x / 2) \ge x / (7 \log x)$ from Ramanujan's inequality. The formalization proves both that implication (`chebyshev_dyadic_of_ramanujan`) and an unconditional elementary proof via central binomial factorizations (`chebyshev_bounds`, `exists_primeCounting_sub_half_ge`), so Theorems 1.1 and 3.1 hold unconditionally under standard Lean axioms.
- **Scale parameter domain (Corollary 2.2)**: In `exists_sum_primes_Ioc_pow_eight_pow_nine_ge`, the scale parameter `y` is formalized as `y : ℕ`, matching its use in Theorem 3.1 and Lemma 4.1.
- **Reduced-fraction assumption (Lemma 4.1)**: `exists_tuning_prime` proves the existence of the tuning prime `Y ∈ (y^8, y^9]` directly without requiring the paper's WLOG assumption `gcd(a, b) = 1`.

## Source & Attribution

- **Title**: *Unit fractions with semiprime denominators: an elementary proof of Erdős Problem #306*
- **Author(s)**: Shisheng Li
- **Copyright**: Copyright © 2026 Shisheng Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.32140 (`arXiv:2609.32140v1`, version `v1`, submitted 2026-09-26, updated 2026-09-29); arXiv math.NT, math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in `erdos306.tex` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) under the module root `Papers.arxiv_2609_32140`.

In Section 2, the paper deduces the dyadic prime-counting lower bound
$$\pi(x) - \pi(x / 2) \ge \frac{x}{7 \log x}$$
for sufficiently large $x$ from Ramanujan's prime-counting inequality. Our formalization proves both that implication (`chebyshev_dyadic_of_ramanujan`) and an unconditional elementary proof of the same Chebyshev bound via central binomial factorizations (`chebyshev_bounds` and `exists_primeCounting_sub_half_ge`), so the main theorems `erdos_306`, `erdos_306_rat`, and `erdos_306_small_target` hold unconditionally under standard Lean axioms.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| Sections 1 & 3 | Main theorem (Theorem 1.1) & small-target theorem (Theorem 3.1) | `Papers/arxiv_2609_32140/MainTheorem.lean` | `erdos_306`, `erdos_306_rat`, `erdos_306_small_target` |
| Section 2 | Chebyshev primorial & dyadic bounds (Lemma 2.1), Mertens dyadic sum (Corollary 2.2) | `Papers/arxiv_2609_32140/PrimeBounds.lean` | `primorial_le_four_pow_nat`, `primorial_floor_le_four_rpow`, `chebyshev_bounds`, `exists_sum_primes_Ioc_pow_eight_pow_nine_ge` |
| Section 4 | Bipartite semiprime graph, greedy tuning (Lemma 4.1), congruence-to-equality, modular subgraph existence (Proposition 4.2) | `Papers/arxiv_2609_32140/GraphDefs.lean`, `Papers/arxiv_2609_32140/MajorArcs.lean` | `smallSide`, `largeSide`, `edgeSet`, `exists_tuning_prime`, `sum_inv_eq_of_modEq_int`, `exists_subset_modEq_int` |
| Section 5 | Finite-Fourier counting formula (Equation (2)) | `Papers/arxiv_2609_32140/FourierTable.lean` | `graphMod`, `fourierCoeff`, `validSubgraphCount`, `validSubgraphCount_div_pow_eq` |
| Section 6 | Chinese remainder table factorization (Equation (4)) & Case I/II/III partition | `Papers/arxiv_2609_32140/FourierTable.lean` | `RowLabels`, `ColLabels`, `freqCrtEquiv`, `sum_norm_fourierCoeff_eq`, `sum_freqRange_split_cases` |
| Section 7 | Major-arc cosine product, $\pm M$ pairing, positivity (Proposition 7.1) | `Papers/arxiv_2609_32140/MajorArcs.lean` | `majorArcCosProd`, `majorArcSum`, `majorArcSum_eq_real`, `majorArcSum_ge_inv_graphMod` |
| Section 8 | Cosine Gaussian bound (Lemma 8.1), invisible-prime spacing (Lemma 8.2), single-column separation (Lemma 8.3), no wrap-around (Lemma 8.4) | `Papers/arxiv_2609_32140/ElementaryTools.lean`, `Papers/arxiv_2609_32140/SeparationCount.lean`, `Papers/arxiv_2609_32140/MinorArcs.lean` | `abs_cos_pi_mul_le_exp`, `card_invisible_testPrimes_le`, `colWeight_mul_le_eps_sq`, `colWeight_le_eps_of_forall_nint_testPrimes_le`, `exists_int_abs_le_of_forall_nint_edgePhase_le` |
| Section 9 | Minor-arc bounds for Cases II & III (Proposition 9.1) | `Papers/arxiv_2609_32140/MinorArcs.lean` | `sum_caseII_le_quarter`, `sum_caseIII_le_quarter`, `sum_minor_arcs_le_half` |

## Related formalizations

- **Companion Lean 4 formalization (Shisheng Li, arXiv ancillary files)** ([https://arxiv.org/src/2609.32140v1/anc](https://arxiv.org/src/2609.32140v1/anc)) — Authors' original Lean 4 formalization bundled as arXiv ancillary files with arXiv:2609.32140v1; this Lean 4 package is an independent AI-generated formalization from the paper.
- [https://github.com/daizisheng/erdos-306](https://github.com/daizisheng/erdos-306) — Independent Lean 4 formalization referencing arXiv:2609.32140.
