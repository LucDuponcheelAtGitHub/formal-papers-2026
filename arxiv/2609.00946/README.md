# Embedded Conditional Independence Tests for Large Language Model Generated Text (`arXiv:2609.00946v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **`arXiv:2609.00946v1`** inside
`namespace Papers.arxiv_2609_00946` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems.

## Scope

All mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, examples,
and remarks in `cit_for_llms.tex` (`arXiv:2609.00946v1`) are formalized under standard Lean axioms:

- **Section 2 (Conditional (In)dependence for LLM-Generated Summaries)**: LLM corpus-independence
  null criterion with stochastic decoding (L165) and Example 1 (L177–186) with an explicit jointly
  measurable $k$-nearest-neighbor regression predictor on $\mathbb{R}^{10}$, out-of-sample
  conditional independence (`TextNull`), and in-sample conditional dependence (`TextAlt`) under the
  Gaussian data-generating process $Z_i \sim \mathcal{N}(0_{10}, I_{10})$,
  $Y_i = Z_{i,1} + \varepsilon_i$.
- **Section 3 (Embedded Conditional Independence Tests)**: Sample embedding maps
  $\bar\omega, S^{\omega_X}, S^{\omega_Z}$, null and alternative classes ($\mathcal{P}_0$,
  $\mathcal{P}_1$, $\mathcal{P}_0^\omega$, $\mathcal{P}_0^{\omega_X}$,
  $\mathcal{P}_0^{\omega,\otimes}$, $\mathcal{P}_0^{\omega,\mathrm{mean}}$,
  $\mathcal{P}_0^{\omega_X,\mathrm{mean}}$, $\mathcal{P}_0^{\omega,\mathrm{mean},\otimes}$,
  $\mathcal{P}_0^{\mathrm{suff}}$, $\mathcal{P}_0^{\mathrm{suff,mean}}$), Markov estimation kernels
  on arbitrary measurable parameter spaces $(\mathcal{B}, \mathcal{F}_{\mathcal{B}})$ and
  $(\mathcal{C}, \mathcal{F}_{\mathcal{C}})$, randomized eCIT decision rules (Eq. (5), using
  `TauCeti.Probability.uniformMeasure 0 1`), and uniform level-$\alpha$ validity (Definition 2).
- **Subsection 3.1 (Sufficient Embedding Maps)**: Assumption 1 (`GammaNoCondDep`), the sample-level
  disintegration lemma for $H_0^\omega$ and $H_0^{\omega_X}$, the $Z$-text-to-$Z$-embedded null
  transfer theorem (all four `(a)/(b) × (i)/(ii)` branches), the eCIT validity theorem with an
  intended-domain joint non-vacuity witness, the Remark 3 marginal mixture counterexample, the
  independent-estimation validity corollary, Assumption 4 (`GammaConverse`), the embedded-to-text
  null converse theorem, the null-equivalence corollary, and the L505–510 order-of-embedding
  weakening.
- **Subsection 3.2 (Conditional Mean Independence)**: CI-to-CMI null class inclusion and strictness
  ($\mathcal{P}_0^{\omega,\mathrm{mean}} \setminus \mathcal{P}_0^\omega \neq \emptyset$,
  L538–539), Assumption 5 (`BetaMeanNoCondDep`), the text-to-$X$-embedded mean null transfer
  theorem, Assumption 6 (`MeanGammaNoCondDep`), Theorem 6 ($Z$-text-to-$Z$-embedded mean null
  transfer), regression coincidence and sufficient-statistic factorization criteria (L680–684),
  finite-sample mean eCIT validity (L697) with intended-domain joint non-vacuity, the
  independent-estimation mean validity corollary, uniform asymptotic $\limsup$ validity transfer
  (L741–743), and Remark 7 product-measure null-class and `(ii') ↔ (ii)` equivalences plus explicit
  non-product/non-i.i.d. $n = 2$ counterexamples.
- **Appendix A (Proofs)**: Dawid's semi-graphoid axioms (Table 1), regular-conditional-distribution
  disintegration of conditional independence (Lemma 8) and vector-valued conditional mean
  independence (Lemma 9) over arbitrary conditioning spaces $(\mathcal{W}, \mathcal{G})$ via
  martingale-limit conditional expectation kernels, and sample-level lifting Lemmas 10 and 11.
- **Appendix D (Categorical PCM)**: Reduced categorical covariance matrix
  $\Sigma(g) = \mathrm{diag}(g) - g g^\top$ (`catCovMatrix`), PSD/PD characterizations, probability
  flooring and uniform lower eigenvalue bound, conditional covariance identity, ridge-regularized
  projection direction and Remark 14, test statistic and null conditional mean-zero property,
  conditional variance `catPCMCondVar` via `ProbabilityTheory.condVar`, Assumption 12
  (`CatPCMAssumption`), Proposition 13 (SNR supremum and Cauchy–Schwarz chain), exact
  evaluation-half finite-sample orthogonality, conditional $L^1$/Markov bias bounds, and the
  evaluation-half bridge `evaluationHalf_condMeanZero_and_bias_tendstoInMeasure`.

**Empirical sections and deferred asymptotic verification**: Sections 4 and 5 and Appendices B and
C describe the German Parliament plenary-speech dataset, LLM prompt setups, and Monte Carlo
simulation results, and contain no mathematical theorems. In Appendix D.2 (L1373–1385), the authors
record Assumption 12 and explicitly leave vector-level asymptotic verification to future work;
accordingly, `CatPCMAssumption` is formalized as a faithful hypothesis bundle with canonical
`ProbabilityTheory.condVar`, non-vacuity and moment-reduction lemmas, alongside the finite-sample
orthogonality, Cauchy–Schwarz/Markov bias bounds, and evaluation-half bridge of Appendix D.4. Two
minor statement discrepancies in `arXiv:2609.00946v1` are documented with compiling counterexamples
in `## Formalization Notes`.

## Formalization Notes

The notes below record two minor statement discrepancies encountered while formalizing
`cit_for_llms.tex` (`arXiv:2609.00946v1`), together with the corresponding repaired Lean 4
statements and compiling non-degenerate counterexamples in `namespace Papers.arxiv_2609_00946`.

---

### 1. Sign-Invariant Attainment Scalar in Proposition 13 (L1391–1398)

- **Source version and location**: `arXiv:2609.00946v1`, `cit_for_llms.tex`, Appendix D.3,
  Proposition 13 (L1391–1399; proof at L1401–1410).
- **Source statement**: Suppose $\Sigma(X,Z)$ is almost surely positive definite with
  $0 < \mathbb{E}[h^\top \Sigma^{-1} h] < \infty$, and let $\mathcal{F}$ be the set of measurable
  $f : \mathcal{X} \times \mathcal{Z} \to \mathbb{R}^K$ with $0 < \mathbb{E}[f^\top \Sigma f] < \infty$.
  Then
  $$\sup_{f \in \mathcal{F}} \frac{(\mathbb{E}\langle h, f\rangle)^2}{\mathbb{E}[f^\top \Sigma f]}
    = \mathbb{E}[h^\top \Sigma^{-1} h],$$
  *"and the supremum is attained at $f \in \mathcal{F}$ if and only if $f = \kappa\,\Sigma^{-1} h$
  almost surely for some $\kappa > 0$."*
- **Observation**: Because the numerator $(\mathbb{E}\langle h, f\rangle)^2$ is squared, both the
  admissible set $\mathcal{F}$ and the signal-to-noise ratio functional are invariant under negation
  $f \mapsto -f$ (as noted in the proof at L1407). Consequently, for every instance satisfying the
  hypotheses of Proposition 13, every negative scalar multiple $f = \kappa\,\Sigma^{-1} h$ with
  $\kappa < 0$ (for example $\kappa = -1$, so $\mathbb{E}\langle h, f\rangle =
  -\mathbb{E}[h^\top \Sigma^{-1} h] < 0$) also belongs to $\mathcal{F}$ and attains the supremum
  $\mathbb{E}[h^\top \Sigma^{-1} h]$. In the necessity step at L1409, equality in
  $(\mathbb{E}\langle h, f\rangle)^2 = \mathbb{E}[\lVert u\rVert_2^2]\,\mathbb{E}[\lVert w\rVert_2^2]$
  yields $\lvert\mathbb{E}\langle u, w\rangle\rvert = \mathbb{E}[\lVert u\rVert_2 \lVert w\rVert_2]$
  (hence $w = \kappa u$ a.s. with $\kappa \neq 0$), whereas $\kappa > 0$ holds under the sign
  condition $\mathbb{E}\langle h, f\rangle \ge 0$ (which is satisfied by the positive-definite ridge
  construction in Remark 14).
- **Formalization and counterexamples (`CategoricalPCM.lean`)**:
  - Supremum identity: `Papers.arxiv_2609_00946.catPCMSNR_sSup_eq` and random-variable form
    `Papers.arxiv_2609_00946.catPCMSNR_eval_sSup`.
  - Exact attainment characterization ($\kappa \neq 0$):
    `Papers.arxiv_2609_00946.catPCMSNR_eq_sup_iff`.
  - Sign-restricted attainment characterization ($\kappa > 0$ under $\mathbb{E}\langle h, f\rangle \ge 0$):
    `Papers.arxiv_2609_00946.catPCMSNR_eq_sup_and_nonneg_iff`.
  - Universal and concrete non-constant counterexamples at $\kappa = -1$:
    `Papers.arxiv_2609_00946.neg_optCatPCMDirection_attains_and_not_pos_smul` and
    `Papers.arxiv_2609_00946.exists_neg_optimal_catPCMDirection`.

---

### 2. Role of $\mathbb{E}[Y_i \mid Z^n, \hat\theta] = m_i$ in the Regression-Coincidence Remark (Subsection 3.2, L680–681)

- **Source version and location**: `arXiv:2609.00946v1`, `cit_for_llms.tex`, Subsection 3.2,
  L680–681 (immediately following Theorem 6).
- **Source statement**: With $m_i := \mathbb{E}[Y_i \mid Z^n, \hat\beta]$, L680–681 remarks:
  *"The proof of Theorem 6 shows that $\mathbb{E}[Y_i \mid Z^{\omega_Z,n}, \hat\theta] =
  \mathbb{E}[m_i \mid Z^{\omega_Z,n}, \hat\theta]$, so (ii$'$) holds if and only if
  $m_i = \mathbb{E}[Y_i \mid Z^{\omega_Z,n}, \hat\theta]$ a.s. for all $i \le n$, that is, if and
  only if the regression of $Y_i$ on the embedded source texts coincides with its regression on the
  source texts."*
- **Observation**: In Step 3 of the proof of Theorem 6 (Eq. (16), L662–674), the identity
  $\mathbb{E}[Y_i \mid Z^{\omega_Z,n}, \hat\theta] = \mathbb{E}[m_i \mid Z^{\omega_Z,n}, \hat\theta]$
  is obtained by applying the tower property across
  $\sigma(Z^{\omega_Z,n}, \hat\theta) \subseteq \sigma(Z^n, \hat\theta)$ to Step 2's identity
  $\mathbb{E}[Y_i \mid Z^n, \hat\theta] = m_i$ (L658). In Theorem 6, Step 2 derives
  $\mathbb{E}[Y_i \mid Z^n, \hat\theta] = m_i$ using **both** Assumption 6 and the $X$-embedded
  mean null $H_0^{\omega_X,\mathrm{mean}}$ (Eq. (14)). Outside $H_0^{\omega_X,\mathrm{mean}}$ (or
  without assuming $\mathbb{E}[Y_i \mid Z^n, \hat\theta] = m_i$ directly, as holds when
  $\hat\gamma$ is estimated independently of $S$ or from $Z^n$ alone), an in-sample estimator
  $\hat\gamma$ constructed as a measurable function of $(X^{\omega_X}, Z)^n$ (L280, L608) satisfies
  both Assumptions 5 and 6 yet can depend on $Y_i$ through $X^{\omega_X,n}$ under an alternative
  such as $X^{\omega_X} = Y$, so $\mathbb{E}[Y_i \mid Z^{\omega_Z,n}, \hat\theta]$ need not equal
  $\mathbb{E}[m_i \mid Z^{\omega_Z,n}, \hat\theta]$.
- **Formalization and counterexample (`MeanValidity.lean`)**:
  - Step 2 identity under Assumption 6 and $H_0^{\omega_X,\mathrm{mean}}$:
    `Papers.arxiv_2609_00946.condExp_Z_theta_eq_condExp_Z_beta`.
  - Tower identity and regression-coincidence equivalence under
    $\mathbb{E}[Y_i \mid Z^n, \hat\theta] = m_i$ a.s.:
    `Papers.arxiv_2609_00946.condExp_embZ_eq_condExp_m` and
    `Papers.arxiv_2609_00946.meanSufficientZ_iff_condExp_eq`.
  - Non-degenerate Rademacher counterexample satisfying integrability, Assumption 5
    (`BetaMeanNoCondDep`), Assumption 6 (`MeanGammaNoCondDep`), and condition $(\mathrm{ii}')$
    (`MeanSufficientZ`) outside $H_0^{\omega_X,\mathrm{mean}}$:
    `Papers.arxiv_2609_00946.exists_condExp_embZ_ne_condExp_m`.

## Source & Attribution

- **Title**: *Embedded Conditional Independence Tests for Large Language Model Generated Text with an Application to German Parliament Speeches*
- **Author(s)**: Marco Simnacher, Georg Keilbar, Benjamin König, Christoph Lippert, Sonja Greven
- **Copyright**: Copyright © 2026 Marco Simnacher, Georg Keilbar, Benjamin König, Christoph Lippert, Sonja Greven (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.00946 (`arXiv:2609.00946v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Layout

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_00946.lean` | Top-level umbrella re-exporting all modules in `namespace Papers.arxiv_2609_00946`. |
| `Papers/arxiv_2609_00946/CondIndepTools.lean` | Dawid's semi-graphoid rules (Table 1), $\pi$-system extensions for `SubsigmaCondIndep`, conditional expectation invariance, and categorical indicator CI/CMI equivalence (`catIndicatorVec`). |
| `Papers/arxiv_2609_00946/Disintegration.lean` | Jointly measurable martingale-limit conditional expectation kernels (`condExpKernelVersion`) and Lemma 8 (`measurableSet_condIndepNullSet`, `disintCondIndepNull`). |
| `Papers/arxiv_2609_00946/MeanDisintegration.lean` | Lemma 9 (`measurableSet_condExpMeanNullSet`, `disintMeanNull`) and sample-space specializations (`disintMeanNull_sample`). |
| `Papers/arxiv_2609_00946/SampleLifting.lean` | Sample disintegration (`disintCondIndepNull_sample`), Lemma 10 (`isIIDSample_condIndep_sample_iff`, `pi_mem_sampleCondIndepNullSet_iff`), Lemma 11 (`isIIDSample_condExpMean_sample_iff`, `pi_mem_condExpMeanSampleNullSet_iff`), and categorical product equivalence (`pi_mem_sampleCondIndepNullSet_fin_iff_mean`). |
| `Papers/arxiv_2609_00946/ECITDefs.lean` | Section 3 sample embeddings (`embedSample`, `embedSampleX`, `embedSampleZ`), null/alternative classes, eCIT decision rules and statistics (`ecitTest`, `ecitStat` using `TauCeti.Probability.uniformMeasure 0 1`), uniform validity (`IsValidCIT`, `IsValidECIT`, Definition 2), Assumptions 1, 4, 5, and 6, and the class-parametric Step 3 validity bridge (`ecitRejectProb_le_of_ae_mem`). |
| `Papers/arxiv_2609_00946/ECITValidity.lean` | Section 2 corpus independence (`textNull_of_indep_corpus`) and Example 1 (`knnPredict`, `knn_outOfSample_textNull`, `knn_inSample_textAlt_gaussian`); Subsection 3.1 sample disintegration (`disint_embeddedNull_iff`, `disint_xEmbeddedNull_iff`), $Z$-text-to-$Z$-embedded null transfer, eCIT validity, Remark 3, independent-estimation validity, embedded-to-text null converse, null equivalence, and the L505–510 weakening. |
| `Papers/arxiv_2609_00946/MeanValidity.lean` | Subsection 3.2 CI/CMI inclusions and strictness, text-to-$X$-embedded mean null transfer, Theorem 6 ($Z$-text-to-$Z$-embedded mean null transfer), regression coincidence and factorization criteria (L680–684), mean eCIT validity (L697), independent-estimation mean validity, and uniform asymptotic $\limsup$ transfer (L741–743). |
| `Papers/arxiv_2609_00946/CategoricalEquiv.lean` | Subsection 3.2 Remark 7: categorical indicator embedding (`catSampleEmbed`), product null-class equivalence (`mem_embeddedProductNullClass_fin_iff_map_mem_embeddedMeanProductNullClass`), i.i.d. `(ii') ↔ (ii)` equivalence (`meanSufficientZ_cat_iff_condIndep_YZ`), and non-product/non-i.i.d. strictness counterexamples. |
| `Papers/arxiv_2609_00946/CategoricalPCMCov.lean` | Appendix D reduced categorical covariance (`catCovMatrix`), PSD/PD and eigenvalue bounds, probability flooring (`reducedFloorRenorm`), conditional covariance (`condExp_catIndicatorVec_cov`), ridge direction and Remark 14, test statistic (`catPCMStat`), null mean-zero property, canonical conditional variance `catPCMCondVar`, and Assumption 12 (`CatPCMAssumption`) with sample-split witness. |
| `Papers/arxiv_2609_00946/CategoricalPCM.lean` | Appendix D Proposition 13 (`catPCMSNR_sSup_eq`, `catPCMSNR_eq_sup_iff`, `catPCMSNR_eq_sup_and_nonneg_iff`, counterexamples), evaluation-half orthogonality (`sum_inner_residuals_eq_of_orth`), conditional $L^1$/Markov bias bounds, and `evaluationHalf_condMeanZero_and_bias_tendstoInMeasure`. |
