# Perfect matchings in hypergraphs and Feige's inequality (`arXiv:2610.10380`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, lemmas, and proofs in Aleksa Milojević and Benny Sudakov, *Perfect matchings in hypergraphs and Feige's inequality* (`arXiv:2610.10380v1`, `Feige-short-with-applications.tex`, submitted 2026-10-07, updated 2026-10-08). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Perfect matchings in hypergraphs and Feige's inequality*
- **Author(s)**: Aleksa Milojević, Benny Sudakov
- **Copyright**: Copyright © 2026 Aleksa Milojević, Benny Sudakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.10380 (`arXiv:2610.10380v1`); arXiv math.CO / math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Section | Content |
| --- | --- | --- |
| `Papers.arxiv_2610_10380.Defs` | Introduction, Sections 1–2 | `minCodegree`, `IsFracMatching`, `IsPerfectFracMatching`, `IsFracVertexCover`, LP strong duality bridge on `TauCeti.UniformHypergraph`, `condExpBelow`, `slackRadius` ($r(S)$), `condGap` ($b(S)$), real-power Bernoulli inequalities, and Weierstrass product bound. |
| `Papers.arxiv_2610_10380.TwoValueReduction` | Section 2 (Lemma 3) | `twoPointMeasure`, `IsTwoPointUnitMeasure`, supporting-line 1D reduction (`exists_twoPoint_integral_le_of_prob`), single-variable replacement (`lemma_two_values`, `lemma_two_values_finite`), and mean-1 product replacement (`exists_pi_twoPointUnitMeasure_le`). |
| `Papers.arxiv_2610_10380.SafeMoves` | Section 2 (Lemmas 1–2) | Move lower bound (`lemma_lower_bound`), gap bounds $0 \le b(S) - b(S_i) \le 1$, conditional covariance identity (`cond_covariance_eq`), and safe move existence (`lemma_safe_move`). |
| `Papers.arxiv_2610_10380.FeigeInequality` | Introduction (Theorem 2), Section 2 | Inductive safe-move product lower bound (`feige_twoPoint_prod_bound`), Feige's inequality for $\delta \ge 1$ (`thm_feige`), tight general $\delta > 0$ bound (`thm_feige_general`), and both extremal sharpness constructions (`feige_sharpness_iid`, `feige_sharpness_single`). |
| `Papers.arxiv_2610_10380.SpaceBarrier` | Section 1 (space-barrier remark and Footnote 1) | `spaceBarrierHypergraph`, fractional matching bound (`spaceBarrierHypergraph_fracMatchingWeight_le`), absence of perfect fractional/integral matchings, exact codegree and $\delta_d$ formulas, and asymptotic sharpness (`spaceBarrierHypergraph_asymptotic_sharpness`). |
| `Papers.arxiv_2610_10380.HypergraphMatching` | Introduction (Theorem 1), Section 1 | Integral vs. `{0, 1}` fractional matching equivalence, Markov lower bound with two-point tightness, Theorem 1 (`thm_fractional_matching`), asymptotic $\binom{n - d}{k - d}$ formulation (`fractional_matching_asymptotic`), and joint non-vacuity witnesses. |
| `Papers.arxiv_2610_10380` | Umbrella | Publicly re-exports all modules of the formalization. |

## Formalized Results

1. **Hypergraph Perfect Fractional Matchings** (`HypergraphMatching.lean`, Theorem 1): For integers $1 \le d \le k$ and any finite `k`-uniform hypergraph `H` on $n$ vertices with $\delta_d(\mathcal{H}) > \left(1 - \left(1 - \frac{1}{k}\right)^{k-d}\right)\frac{n^{k-d}}{(k-d)!}$, `thm_fractional_matching` proves that `H` admits a perfect fractional matching via LP duality, extremal $d$-set extraction, uniform sampling on `V`, and Feige's inequality. Also formalizes the asymptotic $\binom{n - d}{k - d}$ version (`fractional_matching_asymptotic`), the `{0, 1}` relaxation correspondence with integral matchings (`isPerfectFracMatching_zero_one_iff`), and Markov's lower bound with tightness (`markov_lt_lower_bound`, `markov_lt_lower_bound_tight`).
2. **Space-Barrier Tightness** (`SpaceBarrier.lean`, Section 1): Constructs `spaceBarrierHypergraph k A` for $|A| < |V| / k$, proves no perfect fractional matching exists (and any integral matching has size at most $|A|$), derives exact codegree and minimum $d$-degree formulas, and proves normalized $\delta_d$ convergence to $1 - (1 - 1 / k)^{k - d}$ (`spaceBarrierHypergraph_minCodegree_tendsto`, `spaceBarrierHypergraph_asymptotic_sharpness`).
3. **Two-Value Reduction** (`TwoValueReduction.lean`, Lemma 3): Proves `exists_twoPoint_integral_le_of_prob` via a supporting-line argument (avoiding finite-support approximation assumptions), yielding `lemma_two_values`, `lemma_two_values_finite`, and the full independent coordinate replacement `exists_pi_twoPointUnitMeasure_le`.
4. **Move Lower Bound and Safe Moves** (`SafeMoves.lean`, Lemmas 1–2): Establishes `lemma_lower_bound`, $0 \le b(S) - b(S_i) \le 1$ on safe moves, the conditional covariance formula `cond_covariance_eq`, and `lemma_safe_move`.
5. **Feige's Inequality and Extremal Sharpness** (`FeigeInequality.lean`, Theorem 2 and the tight general $\delta > 0$ bound): Iterates safe moves on independent two-point unit-mean variables (`feige_twoPoint_prod_bound`), derives `thm_feige` ($\delta \ge 1$) and `thm_feige_general` ($\delta > 0$), and verifies equality for the i.i.d. (`feige_sharpness_iid`) and single-coordinate (`feige_sharpness_single`) extremal measures.

## Scope Notes

- All definitions, theorems, lemmas, and remark constructions in `arXiv:2610.10380` are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Bibliographic background remarks in Sections 1–2 (mentioning the absorption method and divisibility barrier of Alon–Frankl–Huang–Rödl–Ruciński–Sudakov and earlier partial results toward Feige's and Samuels' conjectures) are historical context rather than proved claims in the source paper.
