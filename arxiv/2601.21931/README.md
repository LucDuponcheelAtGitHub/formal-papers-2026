# Extremal conditional independence for Hüsler–Reiss distributions via modular functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

- **Authors**: Karel Devriendt, Ignacio Echave-Sustaeta Rodríguez, Frank Röttger
- **Title**: *Extremal conditional independence for Hüsler–Reiss distributions via modular functions*
- **Source version**: `arXiv:2601.21931v1` (`arxiv_v1.tex`)

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks,
and mathematical examples across Sections 2–5 of `arXiv:2601.21931v1`. Every declaration in
`Papers/arxiv_2601_21931/` resides in `namespace Papers.arxiv_2601_21931` and is proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms
and no open-conjecture hypotheses.

Three minor typographical/hypothesis discrepancies in the compiled source (`Lemma 4.3(iv)`,
`Theorem 4.4`, and `Corollary 4.5`) are documented in `## Formalization Notes`; for each, both a formal
counterexample to the literal statement and the sharp amended theorem are proved under standard
Lean axioms.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_2601_21931.Defs` | Section 2: variograms $\mathcal{D}^d$, Cayley–Menger matrix, Fiedler–Bapat identity, densities, Definition 1, Markov properties, $\mathrm{EMTP}_2$ | `IsVariogram`, `cayleyMenger`, `precisionMatrix`, `resistanceCurvature`, `resistanceRadius`, `inv_cayleyMenger_eq_blockBorder`, `hrExponentDensity`, `ExtremalCondIndep`, `HasExtremalGlobalMarkov`, `HasExtremalPairwiseMarkov`, `IsEMTP2` |
| `Papers.arxiv_2601_21931.Preliminaries` | Section 2: Eq. (4), conditional Gaussian density, Lemma 2.1, Example 1; Section 4.1: Proposition 4.1 (Kron reduction) | `hrExponentDensity_eq_precisionMatrix`, `hrConditionalDensity_eq_gaussian`, `hrConditionalDensity_eq_multivariateGaussianPDFReal`, `marginalPrecision_eq_schur`, `marginalCurvature_eq_schur`, `marginalSigmaSq_eq_schur`, `lemma_appendixCEGR_tfae`, `extremalCondIndep_pair_compl_iff`, `fourCycleGraph`, `fourCycleVariogram` |
| `Papers.arxiv_2601_21931.GaussianMultiinfo` | Section 3.1: Definitions 2–3, Theorem 3.1, Example 2; Section 3.2: Definition 4, Proposition 3.2, Remark 3.3, Lemma 3.4(i) | `klDiv_eq_integral_density_log_ratio`, `multiinformation`, `multiinformationReal_supermodular`, `multiinformationReal_modular_iff_condIndepFun`, `multiinformationReal_multivariateGaussian`, `gaussian_logDet_modular_iff_condIndepFun`, `mHR`, `mHR_singleton`, `mHR_pair`, `mHR_sub_erase`, `variogram_eq_exp_neg_two_mHR`, `mHR_eq_neg_half_log_neg_det_cayleyMenger` |
| `Papers.arxiv_2601_21931.Multiinformation` | Section 3.2: standardization remark, Lemma 3.4(ii)–(v), Theorem 3.5, Corollary 3.6, Example 3 | `mHR_standardized_eq_gaussianMultiinfo`, `mHR_eq_half_log_det_marginalPrecision_submatrix`, `mHR_eq_half_log_pseudoDet_sub_half_log_card`, `mHR_eq_neg_log_integral_halfspace`, `mHR_eq_half_log_sum_spanningTrees`, `mHR_supermodular`, `mHR_modular_iff_extremalCondIndep`, `extremalCondIndep_iff_det_cayleyMenger_sub_eq_zero`, `fourCycle_ci_13_tfae`, `fourCycle_ci_24_tfae`, `hasExtremalPairwiseMarkov_fourCycleVariogram` |
| `Papers.arxiv_2601_21931.ResistanceRadius` | Section 4.1: explicit $\mathbf{p}$/$\sigma^2$ formulas, Proposition 4.1 summary, Proposition 4.2, Lemma 4.3 (including the corrected $-1/8$ coefficient and counterexample for 4.3(iv)) | `resistanceRadius_eq_half_inv_quadForm`, `resistanceCurvature_eq_inv_variogram_mulVec_div`, `marginalSigmaSq_pair`, `prop_resistanceKron`, `isEMTP2_marginalVariogram`, `marginalCurvature_nonneg_of_isEMTP2`, `marginalCurvature_pos_of_isEMTP2`, `marginalSigmaSq_eq_neg_half_pow_mul_det_div`, `marginalSigmaSq_eq_neg_two_log_integral`, `marginalSigmaSq_isGreatest_half_quadForm`, `marginalSigmaSq_eq_neg_one_eighth_sum`, `lemma_sigmasqquotient_iv_literal_counterexample`, `marginalSigmaSq_eq_trace` |
| `Papers.arxiv_2601_21931.ResistanceModularity` | Section 4.2: Theorem 4.4 (with $\mathbf{p} > \mathbf{0}$ for the equivalence and counterexample for $\mathbf{p} \ge \mathbf{0}$), Example 4, Corollary 4.5 (with corrected index $AC$ and counterexample for $AB$) | `marginalSigmaSq_submodularity_eq`, `marginalSigmaSq_submodular`, `marginalSigmaSq_modular_iff_extremalCondIndep`, `theorem_sigmasq_nonneg_curvature_counterexample`, `fourCycle_sigmaSq_gap_13_eq`, `fourCycle_sigmaSq_gap_24_eq`, `extremalCondIndep_iff_marginalSigmaSq_modular_of_marginal`, `cor_ci_from_sigma_literal_counterexample` |
| `Papers.arxiv_2601_21931.Elliptope` | Section 5: Definitions 5–6, Proposition 5.2, Proposition 5.3, Example 5 ($d = 3$) | `gaussianElliptopeInterior`, `gaussianElliptopeBoundaryStar`, `hrElliptope`, `upperTriProj`, `corrOfVariogram_props`, `variogramOfCorr_props`, `hrElliptope_eq_image_union`, `hrElliptope_eq_iUnion_scaled`, `upperTriProj_image_hrElliptope_eq_union`, `upperTriProj_image_hrElliptope_eq_iUnion_scaled`, `isEMTP2_iff_resistanceCurvature_nonneg_fin3`, `extremalCondIndep_fin3_iff_add`, `equilateralVariogram3_witness`, `rightTriangleVariogram3_witness` |

## Formalization Notes

This note records minor discrepancies identified between literal compiled statements in
`arxiv_v1.tex` (`arXiv:2601.21931v1`) and what holds
mathematically under all standing assumptions, together with the formal counterexamples and
amended theorems proved under standard Lean axioms in `Papers/arxiv_2601_21931/`.

1. **Lemma 4.3(iv) (`arxiv_v1.tex:635`, `arXiv:2601.21931v1`) — factor of $1/2$ in the ordered double sum.**
   - **Compiled statement**: $\sigma^2(I) = -\frac{1}{4}\sum_{i,j \in I}\Theta(I)_{ij}(\Gamma_{ik} - \Gamma_{jk})^2$ for any $k \in I$.
   - **Note**: Expanding $(\Gamma_{ik} - \Gamma_{jk})^2$ and using $\Theta(I)\mathbf{1} = \mathbf{0}$, $\mathbf{1}^\top\Theta(I) = \mathbf{0}$, and $\Gamma_{I,I}\Theta(I)\Gamma_{I,I} = -2\Gamma_{I,I} + 4\sigma^2(I)\mathbf{1}\mathbf{1}^\top$ yields $\sum_{i,j \in I}\Theta(I)_{ij}(\Gamma_{ik} - \Gamma_{jk})^2 = -2(\Gamma_{I,I}\Theta(I)\Gamma_{I,I})_{kk} = -8\sigma^2(I)$. Thus $-\frac{1}{4}$ times the ordered double sum equals $2\sigma^2(I)$ rather than $\sigma^2(I)$, which differs from $\sigma^2(I)$ whenever $|I| \ge 2$ (since $\sigma^2(I) > 0$). The factor $-\frac{1}{4}$ corresponds to summing over unordered pairs $\{i, j\} \subseteq I$, whereas the ordered sum over $(i, j) \in I \times I$ requires $-\frac{1}{8}$.
   - **Formal counterexample**: `Papers.arxiv_2601_21931.lemma_sigmasqquotient_iv_literal_counterexample` (`Papers/arxiv_2601_21931/ResistanceRadius.lean`) constructs the $2 \times 2$ variogram $\Gamma_2 = \begin{pmatrix} 0 & 2 \\ 2 & 0 \end{pmatrix}$ where $\sigma^2 = 1/2$ while the literal right-hand side equals $1$.
   - **Formalization**: `Papers.arxiv_2601_21931.marginalSigmaSq_eq_neg_one_eighth_sum` proves $\sigma^2(I) = -\frac{1}{8}\sum_{i,j \in I}\Theta(I)_{ij}(\Gamma_{ik} - \Gamma_{jk})^2$ for every nonempty $I$ and $k \in I$.

2. **Theorem 4.4 (`arxiv_v1.tex:645-654`, `arXiv:2601.21931v1`) — $\mathbf{p} \ge \mathbf{0}$ versus $\mathbf{p} > \mathbf{0}$ for the modularity-to-independence direction.**
   - **Compiled statement**: Assumes $\mathrm{EMTP}_2$ and $\mathbf{p} \ge \mathbf{0}$ for both submodularity $\sigma^2(ABC) + \sigma^2(C) \le \sigma^2(AC) + \sigma^2(BC)$ and the equivalence $\sigma^2(ABC) + \sigma^2(C) = \sigma^2(AC) + \sigma^2(BC) \iff \mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C$. (The surrounding prose at `arxiv_v1.tex:580`, `644`, the proof at `arxiv_v1.tex:676`, and Corollary 4.5 at `arxiv_v1.tex:710` already state/assume strict positivity $\mathbf{p} > \mathbf{0}$ for the equivalence.)
   - **Note**: Under $\mathrm{EMTP}_2$ and $\mathbf{p} \ge \mathbf{0}$, submodularity (`marginalSigmaSq_submodular`) and the implication $\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C \implies \sigma^2(ABC) + \sigma^2(C) = \sigma^2(AC) + \sigma^2(BC)$ (`marginalSigmaSq_modular_of_extremalCondIndep`) hold, but modularity does not imply extremal conditional independence when $\mathbf{p}_A = \mathbf{0}$ and $\mathbf{p}_B = \mathbf{0}$.
   - **Formal counterexample**: `Papers.arxiv_2601_21931.theorem_sigmasq_nonneg_curvature_counterexample` (`Papers/arxiv_2601_21931/ResistanceModularity.lean`) uses the weight-$1/2$ (edge-resistance-$2$) $4$-vertex path variogram `path4Variogram` ($\Gamma_{ij} = 2|i - j|$ on `Fin 4`), which satisfies $\mathrm{EMTP}_2$ and $\mathbf{p} = (1/2, 0, 0, 1/2) \ge \mathbf{0}$: for $A = \{1\}$, $B = \{2\}$, $C = \{0, 3\}$, $\sigma^2$ is modular ($3/2 + 3/2 = 3/2 + 3/2$) while $Y_1 \not\perp_e Y_2 \mid \mathbf{Y}_{03}$ because $\Theta_{12} = -1/2 \neq 0$.
   - **Formalization**: `Papers.arxiv_2601_21931.marginalSigmaSq_modular_iff_extremalCondIndep` proves the full equivalence under $\mathrm{EMTP}_2$ and $\mathbf{p} > \mathbf{0}$.

3. **Corollary 4.5 (`arxiv_v1.tex:709-714`, `arXiv:2601.21931v1`) — index typo $\sigma^2(AB)$ in place of $\sigma^2(AC)$.**
   - **Compiled statement**: States $\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C \iff \sigma^2(ABC) + \sigma^2(C) = \sigma^2(AB) + \sigma^2(BC)$ (an analogous typographical swap appears in the informal overview sentence at `arxiv_v1.tex:150` for $m^{\mathrm{HR}}$, whereas Theorem 3.5 at `arxiv_v1.tex:446` and Theorem 4.4 at `arxiv_v1.tex:652` have $AC$).
   - **Note**: With $\sigma^2(AB)$ in place of $\sigma^2(AC)$, the equivalence fails even on the paper's own four-cycle running example.
   - **Formal counterexample**: `Papers.arxiv_2601_21931.cor_ci_from_sigma_literal_counterexample` (`Papers/arxiv_2601_21931/ResistanceModularity.lean`) evaluates `fourCycleVariogram` (which is $\mathrm{EMTP}_2$ with $\mathbf{p} = (1/4, 1/4, 1/4, 1/4) > \mathbf{0}$) at $A = \{0\}$, $B = \{2\}$, $C = \{1, 3\}$: $Y_0 \perp_e Y_2 \mid \mathbf{Y}_{13}$ holds, yet $\sigma^2(ABC) + \sigma^2(C) = 9/16 \neq 17/32 = \sigma^2(AB) + \sigma^2(BC)$.
   - **Formalization**: `Papers.arxiv_2601_21931.extremalCondIndep_iff_marginalSigmaSq_modular_of_marginal` proves $\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C \iff \sigma^2(ABC) + \sigma^2(C) = \sigma^2(AC) + \sigma^2(BC)$.

## Source & Attribution

- **Title**: *Extremal conditional independence for Hüsler-Reiss distributions via modular functions*
- **Author(s)**: Karel Devriendt, Ignacio Echave-Sustaeta Rodríguez, Frank Röttger
- **Copyright**: Copyright © 2026 Karel Devriendt, Ignacio Echave-Sustaeta Rodríguez, Frank Röttger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.21931 (`arXiv:2601.21931v1`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
