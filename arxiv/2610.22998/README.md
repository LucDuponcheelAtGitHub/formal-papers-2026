# A Label Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, theorems, corollaries, counterexamples, and screening constructions from Pintu Kumar and Nandyala Hemachandra, *A Label Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution* (`arXiv:2610.22998v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Label Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution*
- **Author(s)**: Pintu Kumar, Nandyala Hemachandra
- **Copyright**: Copyright © 2026 Pintu Kumar, Nandyala Hemachandra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.22998 (`arXiv:2610.22998v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical vs. Empirical Content**: All mathematical statements and derivations in `arXiv:2610.22998v1` (Sections 2–4, 5.4, 6, and Appendices A–B, plus Figure 3) are formalized. Purely empirical GNN training benchmarks, runtime comparisons, hyperparameter tables, and related-works summaries (Sections 4.2, 5.1–5.3, 5.5–5.7, Appendices C–D) carry no formal proof obligations.

## Module Map

| Module | Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_22998/Defs.lean` | Sections 2.1–2.2, 4.2.1 | `classCount`, `nldVec`, `nldPMF`, `localHomophily`, `uniformMatrix`, `slnMatrix`, `pwnMatrix`, `noisyLabelMeasure`, `expectedNoisyNLDPMF`, `integral_nldVec_eq_vecMul` |
| `Papers/arxiv_2610_22998/NoiseEntropy.lean` | Section 3, Appendices A.1–A.4 (Theorems 1–3, Corollary 1.1, Remark 1) | `sln_expectedNLDVec`, `stayCount_hasLaw_binomial`, `influxCount_hasLaw_binomial`, `sln_integral_nldVec`, `sln_smoothing_factor`, `sln_contraction_lt_one`, `doubly_stochastic_entropy_le`, `sln_entropy_le`, `pwn_expectedNLDVec`, `pwn_entropy_le`, `counterexample_non_doubly_stochastic`, `counterexample_node_dependent`, `sln_pwn_joint_entropy_witness` |
| `Papers/arxiv_2610_22998/Concentration.lean` | Section 3.3, Appendix A.5 (Theorem 4) | `l1_eq_two_mul_sum_pos`, `bhc_subset_tail_le`, `bhc_l1_tail_bound`, `bhc_l1_high_prob`, `hpb_entropy_bound`, `doubly_stochastic_high_prob_entropy_ge`, `hpb_nonvacuity_witness`, `doubly_stochastic_gap_nonvacuity_witness` |
| `Papers/arxiv_2610_22998/Lens.lean` | Sections 4.1, 4.2.1, 4.3, 5.4 (Figure 3, Table 4) | `leaveOneOutClassCount`, `nodeEntropy`, `leaveOneOutEntropy`, `classCount_induce_ne_eq`, `lensSumScore`, `lensVoteScore`, `lensCleanSet`, `lensNoisySet`, `argmaxLabel`, `secondArgmaxLabel`, `lensRelabel`, `augmentedTrainSet`, `leaveOneOutEntropyDiff_pos_of_singleton_outlier`, `lens_boundary_false_positive_witness`, `lens_noisy_detection_witness` |
| `Papers/arxiv_2610_22998/SpectralDecomposition.lean` | Section 6 Steps 1–3, Appendix B Steps 1–2.4 | `sln_sandwich_eq`, `uniformMatrix_mul_centered_eq_zero`, `centered_mul_uniformMatrix_eq_zero`, `gram_uniform_add_smul_centered`, `singularValue_zero_uniform_add_smul_centered`, `singularValue_uniform_add_smul_centered`, `singularValue_sln_sandwich` |
| `Papers/arxiv_2610_22998/InterclassDistinguishability.lean` | Section 6, Appendix B (Theorem 5) | `classNLDMatrix`, `classNLDMatrix_mem_colStochastic`, `balanced_expectedClassNLD_eq_sln_sandwich`, `balanced_condExp_nldVec_eq_sln_sandwich`, `normalizedSingularValues`, `interClassDistinguishability`, `normalizedSingularValues_majorizedBy_sln`, `interClassDistinguishability_sln_le`, `interClassDistinguishability_sln_lt`, `interclass_nonvacuity_witness` |

## Formalization Notes

- **Explicit domain hypotheses (Theorems 1–5)**: Standard domain conditions left implicit in parts of the paper are stated explicitly as hypotheses across the formalization:
  - $K \ge 2$ classes (so $K - 1 > 0$ in the SLN off-diagonal rate $p / (K - 1)$ and $\ln(K - 1)$ is well-defined);
  - positive node degree $d_v > 0$ (so the empirical neighborhood label distribution $l_v = c_v / d_v$ sums to $1$ and defines a probability distribution on $\mathrm{Fin}\,K$);
  - noise rate $p \in [0, 1]$ for the SLN and PWN transition matrices (`slnMatrix`, `pwnMatrix`, Theorem 1, Corollary 1.1, Theorem 2), and $0 < p < (K - 1) / K$ for the interclass distinguishability decay results in Theorem 5 (ensuring the contraction factor $\alpha = 1 - pK/(K - 1) \in (0, 1)$).
  - For Corollary 1.1, `sln_entropy_le` establishes $H(\mathbb{E}[\hat{l}_v]) \ge H(l_v)$ for all $p \in [0, 1]$ via double stochasticity of $Q_{\mathrm{sln}}$ (Theorem 3, `doubly_stochastic_entropy_le`), while `sln_entropy_le_of_le_sub_one_div` also formalizes the paper's convex-combination argument for $0 \le p \le (K - 1) / K$.
- **Theorem 5 — Doubly stochastic Class NLD matrix and population-level modeling (`InterclassDistinguishability.lean`, `SpectralDecomposition.lean`)**:
  - In `interClassDistinguishability_sln_le` (and the strict inequality `interClassDistinguishability_sln_lt`), the clean Class NLD matrix $C$ is explicitly assumed doubly stochastic (`C ∈ doublyStochastic ℝ (Fin K)`), matching Theorem 5 of the paper. While the empirical `classNLDMatrix` is in general column-stochastic (`classNLDMatrix_mem_colStochastic`), double stochasticity is mathematically necessary for the orthogonal decomposition $C = U + C_0$ and the monotonicity of interclass distinguishability under SLN (non-doubly-stochastic matrices can exhibit strictly larger interclass distinguishability after applying SLN).
  - The noisy Class NLD matrix is modeled at the population level via $\tilde{C} = Q_{\mathrm{sln}}^\top C Q_{\mathrm{sln}}$ (`sln_sandwich_eq`), with `balanced_expectedClassNLD_eq_sln_sandwich` and `balanced_condExp_nldVec_eq_sln_sandwich` formally connecting this matrix product to the balanced-graph SLN expectation.
- **Theorem 4 — Natural logarithms and $K = 2$ behavior (`Concentration.lean`)**:
  - The high-probability entropy concentration bound (`hpb_entropy_bound`, Theorem 4) uses natural logarithms (`Real.log`), matching the paper's $\ln$ convention in both Shannon entropy and the Fannes–Audenaert / Bretagnolle–Huber–Carol bound:
    $$|H(\hat{l}_v) - H(\mathbb{E}[\hat{l}_v])| \le \sqrt{\frac{K \ln 2 + \ln(1/\delta)}{2 d_v}} \ln(K - 1) + \ln 2.$$
  - At $K = 2$, $\ln(K - 1) = \ln 1 = 0$, so the paper's bound reduces to $|H(\hat{l}_v) - H(\mathbb{E}[\hat{l}_v])| \le \ln 2$, which holds unconditionally for any two binary distributions since $H(\cdot) \in [0, \ln 2]$. The bound is nontrivial for $K \ge 3$ (see `hpb_nonvacuity_witness`).
