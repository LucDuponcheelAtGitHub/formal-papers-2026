# Which Question Is Your Attention Metric Answering? Attention Rows as Compositional Data (`arXiv:2608.14712v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marios Papamichalis and Regina Ruane, *Which Question Is Your Attention Metric Answering? Attention Rows as Compositional Data* (`arXiv:2608.14712v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Which Question Is Your Attention Metric Answering? Attention Rows as Compositional Data*
- **Author(s)**: Marios Papamichalis, Regina Ruane
- **Copyright**: Copyright © 2026 Marios Papamichalis, Regina Ruane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.14712 (`arXiv:2608.14712v1`); arXiv cs.CL (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Scope**: Formalizes every mathematical definition, construction, lemma, proposition, theorem, corollary, exact rational witness, and remark across `main.tex` (Sections 3–4, *Aitchison geometry of attention rows* through *Theory*) and `appendix.tex` (Appendices A–D, *Worked example and the geometry of the reversal* through *Proofs for Section 4.3*, through line 2893) under standard Lean axioms. Empirical evaluations, pretrained-model measurements, and experimental protocol sections (Section 5 *Experiments*, Section 6 *Conclusion*, and the experimental protocol appendix) contain no additional formal mathematical theorems.
- **Lemma 2 (Quotient characterization of the content distance, `appendix.tex:2886-2893`, `arXiv:2608.14712v1`)**:
  - *Attained quotient minimum and metric isometry*: The first assertion
    $$d_A^\perp(p, q) = \min_{p^* \sim p,\; q^* \sim q} d_A(p^*, q^*)$$
    and the compositional isometry between $(\mathcal{S}^D / {\sim}, \widetilde{d}_A^\perp)$ and $(\mathcal{S}^{D-1}, d_A)$ hold as stated for all $D \ge 2$ (`isLeast_dA_sameContent`, `sInf_dA_sameContent`, `quotientContentDist_eq_dA_equiv`, `isLeast_quotientContentDist`, `sInf_quotientContentDist`).
  - *Quotient uniqueness clause*: In the second assertion, invoking Theorem 2 (*Characterization of the Aitchison distance*, `main.tex:189-198`, `appendix.tex:1347-1529`) on the content simplex $\mathcal{S}^{D-1}$ omits two hypotheses of Theorem 2:
    1. **Content permutation invariance `(A5)` for $D \ge 4$**: When $D \ge 4$, the content CLR hyperplane $\mathcal{H}_{D-1}$ has dimension $D - 2 \ge 2$, so axioms `(A1)`–`(A4)` characterize arbitrary positive-definite inner-product norms on $\mathcal{H}_{D-1}$ rather than only isotropic multiples of the Euclidean CLR norm. In `QuotientCharacterization.lean`, `anisoQuotientDist` ($\sqrt{2 z_0^2 + z_1^2 + \cdots + z_{D-2}^2}$) is proved to satisfy `(A1)`–`(A4)` for all $D \ge 2$ (`anisoQuotientDist_satisfies_A1_to_A4`) while failing `(A5)` and failing to be a scalar multiple of $\widetilde{d}_A^\perp$ for all $D \ge 4$ (`anisoQuotientDist_not_scale_quotientContentDist`, `anisoQuotientDist_counterexample_dim_four`).
    2. **Positive scale factor $\kappa > 0$ for $D \ge 3$**: Even with `(A5)` restored (or at $D = 3$, where $\dim \mathcal{H}_2 = 1$), homogeneous axioms `(A1)`–`(A5)` determine the quotient metric up to a unique positive constant $\kappa > 0$ ($\widetilde{\delta} = \kappa \, \widetilde{d}_A^\perp$), as witnessed by $2 \, \widetilde{d}_A^\perp$ (`twice_quotientContentDist_counterexample`).
  - *Repaired characterization*: Theorems `quotient_characterization` and `quotient_characterization_iff` prove that for all $D \ge 3$, $\widetilde{\delta}$ satisfies `(A1)`–`(A5)` on $\mathcal{S}^D / {\sim}$ iff $\widetilde{\delta} = \kappa \, \widetilde{d}_A^\perp$ for a unique $\kappa > 0$; `quotient_characterization_unit` gives uniqueness once calibrated at one non-uniform content class; and `quotient_A1_to_A4_dim_three` / `quotient_A1_to_A4_unique_dim_three` prove that `(A1)`–`(A4)` suffice up to $\kappa > 0$ at $D = 3$.

## Module Directory

Umbrella entry point: `Papers/arxiv_2608_14712.lean` (`Papers.arxiv_2608_14712`). All declarations live inside `namespace Papers.arxiv_2608_14712`.

| Module | Formalized Content & Key Declarations | Source Correspondence |
| :--- | :--- | :--- |
| `SimplexCarriers.lean` | `OpenSimplex`, `ClosedSimplex`, `toPMF`, `sumZeroHyperplane`, `simplexAffineHull`, `isOpen_openSimplex_in_affineHull` (bridged to `Convexity.openSimplex` and `Convexity.zeroSumHyperplane`) | Section 3, Appendices B–C |
| `ClassicalMetrics.lean` | `cosineSim`, `cosineDist`, `euclidDist`, `shannonEntropy`, `jsDiv` (bridged to `pmfShannonEntropyReal` and `jensenShannonDiv`) | Section 3, Section 4.1, Appendix B |
| `SimplexGeometry.lean` | `closureVec`, `perturb`, `powering`, `aitchisonInv`, `geomMean`, `clr`, `closureExp`, `clrEquiv`, `ilr`, `dA`, `permuteComp`, `subcomp`, `sinkDrop`, `sinkEmbed` (bridged to `CompositionalSimplex` & `CenteredLogRatio`) | Section 3, Appendices B–C |
| `SinkDecomposition.lean` | `aitchisonCenter`, `aitchisonMetricSpace`, `rhoA`, `sinkBalance`, `dAc`, `CAc`, `aitchisonTotalVar`, `dA_sq_eq_dAc_sq_add_balance_sq`, `exists_sinkAdaptedBasis` | Definition 1, Lemma 1 |
| `TableOneWitness.lean` | `tableWitnessP`, `tableWitnessQ`, `tableWitnessR`, exact metric evaluations, JS mixture & Pinsker coarse-graining lemmas | Table 1, Appendices A–B |
| `TripleSimplexMeasure.lean` | `tripleSpace`, `tripleEmbed`, `tripleDir`, `pos_euclideanHausdorffMeasure_of_isOpen_triple` via `euclideanHausdorffMeasure` | Theorem 1 (iii), Proposition 3 (ii) |
| `Invariances.lean` | Softmax-logit shift & temperature scaling, `CAc_perturb_dim_three_value`, `sink_coherence_dAc_CAc`, `dA_subcomp_le`, `commonSupportSubcomp`, hard-mask scope | Proposition 2 (i)–(v), Appendix C invariance-scope remark |
| `Characterization.lean` | `IsSimplexMetric`, `IsPerturbInvariant`, `IsPowerHomog`, `IsParallelogramLaw`, `IsPermInvariant`, `permHyperplane_irreducible`, `aitchison_characterization`, `dAOne_not_isParallelogramLaw` | Theorem 2, Remark C.3 |
| `CharacterizationCorollaries.lean` | `calibratedDist`, `PosCone`, `calibrated_sink_pythagoras`, `exists_zeroedSinkClr_ne_projContent`, `cross_dim_subcomp_le`, scope counterexamples | Corollary 2 (i)–(iv), Remark C.2 |
| `Reversal.lean` | `reversal_part_one`, `reversal_part_two`, `pos_euclideanHausdorffMeasure_reversalTripleSet`, `quotientSimplex_reversal_isometry`, `aitchisonCutoff`, `dA_sinkEmbed_cutoff_trichotomy` | Theorem 1 (i)–(iv), Appendix B |
| `EntropyCollapse.lean` | `shannonEntropy_sinkEmbed`, `exists_entropy_inversion`, `checkpoint_const_content_entropy_lt`, `sSup_uniformSinkPath_collapse`, `schurWitnessQ_majorizedBy_schurWitnessP` | Proposition 1, Corollary 1, Appendix C majorization remark |
| `RangeCollapse.lean` | `sinkDominatedPairs`, `isPreconnected_sinkDominatedPairs`, `image_cosineDist_sinkDominatedPairs`, `isEquivalent_cosineRangeBound`, `sinkTransform_strict_strengthening` | Theorem 3 (i)–(ii) |
| `QuotientCharacterization.lean` | `SameContent`, `QuotientSimplex`, `isLeast_dA_sameContent`, `quotientContentDist`, `quotient_characterization`, `anisoQuotientDist_counterexample_dim_four`, `twice_quotientContentDist_counterexample` | Lemma 2 (verified + repaired) |
| `Taxonomy.lean` | `contentDistMatrix_eq_explicitDropDistMatrix`, `randomizedClustering_law_eq`, `commonRandomnessCoupling`, `taxonomyFlipSet`, `pos_hausdorffMeasure_taxonomyFlipSet`, `taxonomyWitness_mem_taxonomyFlipSet` | Proposition 3 (i)–(ii) |
