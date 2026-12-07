# Formalization of `arXiv:2610.33262v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Fangyuan Lin, Noah Krever, Jakub Černý, and Lily Xu, *"Not All Mislabels Are Equal: Efficient Task-Aware Auditing with Confidence Sequences"*, [`arXiv:2610.33262v2`](https://arxiv.org/abs/2610.33262) (`stat.ME`, 2026), constructed strictly inside `namespace Papers.arxiv_2610_33262` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Not All Mislabels Are Equal: Efficient Task-Aware Auditing with Confidence Sequences*
- **Author(s)**: Fangyuan Lin, Noah Krever, Jakub Černý, Lily Xu
- **Copyright**: Copyright © 2026 Fangyuan Lin, Noah Krever, Jakub Černý, Lily Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33262 (`arXiv:2610.33262v2`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All compiled definitions, constructions, lemmas, propositions, theorems (Lemmas 1, 4, and 6; Propositions 3, 5, 7, 9, and 10; Theorems 2 and 8), algorithm step properties, and appendix derivations in `arXiv:2610.33262v2` are formalized (including linear and ratio score auditing, Neyman priority-aware allocation with floors and coarsening/refinement monotonicity, concave linear-envelope upper/lower entropy confidence sequences, convex profile and supporting-plane bounds, cross-capped stakes, two-level Dirichlet–multinomial Bayesian posteriors, biodiversity multimetric and CIFAR-10N tail score reductions, Serfling benchmarks, and unseen-species support lower bounds).
- **Experimental artifacts**: Empirical dataset runs, synthetic simulation tables, Python/SciPy numerical scripts, and plotted curves in the experimental sections and appendices are empirical evaluations rather than deductive theorems; the underlying mathematical formulas, hyperparameters, and convergence/stopping properties are formalized where mathematical statements appear.

## Module Map

- [`Papers/arxiv_2610_33262.lean`](Papers/arxiv_2610_33262/) — Top-level umbrella re-exporting all 13 modules below.
- [`DatasetAndScores.lean`](Papers/arxiv_2610_33262/DatasetAndScores.lean) — Finite-population confusion matrices (`LabeledPopulation`, `confusionMatrix`, `correctedProp`), linear scores and `mislabelMatrix` (Sections 2 and 3), Plan Vivo biodiversity multimetric pillars `P₁`, `P₂`, `P₃`, CIFAR-10N worst-`k` precision and taxonomic risk, minimax harmonic point report and relative-error / `artanh` width equivalence (Proposition 5), ratio scores, Taylor remainder bounds, and unbounded Shannon second derivative.
- [`AuditProcess.lean`](Papers/arxiv_2610_33262/AuditProcess.lean) — Sequential without-replacement stratified audit process (`IsAdaptiveAudit`), remaining stratum statistics (`remSize`, `remMean`, `remVar`), finite-population score split identity, predicted full-data score, prediction-corrected IPW audit observations (`ipwObsAt`), conditional unbiasedness, and conditional variance (Lemma 1).
- [`LinearConfidenceSequence.lean`](Papers/arxiv_2610_33262/LinearConfidenceSequence.lean) — Ville's inequality (Lemma 4), predictable IPW range bounds (`ipwLowerBound`, `ipwUpperBound`), two-sided linear betting e-processes and anytime-valid confidence sequence (Theorem 2), running variance plug-in stakes and optimal horizon stake, grid monotonicity, and ratio score confidence sequences.
- [`PriorityAllocation.lean`](Papers/arxiv_2610_33262/PriorityAllocation.lean) — Exact-prediction variance minimization (Proposition 3), floorless Cauchy–Schwarz optimality, floored water-filling KKT optimality and unique normalizer `ν > 0`, stratum refinement / law-of-total-variance inequality, SRS-mixed PAS allocation, and Algorithm 1 step preservation.
- [`BayesianAndPredictions.lean`](Papers/arxiv_2610_33262/BayesianAndPredictions.lean) — Two-level shrinkage prediction hierarchy, hierarchical Dirichlet–multinomial posterior distributions (Section 6) built on `TauCeti.Probability.dirichletMeasure` and `dirichletMultinomialMeasure`, posterior mean and variance identities, concentration dominance, light-audit variance scaling, posterior imputation, empirical quantiles, and 95.5% Bayesian credible intervals.
- [`EntropyEnvelopes.lean`](Papers/arxiv_2610_33262/EntropyEnvelopes.lean) — Concave tangent-plane linear envelopes (Section 5), Gibbs' inequality and KL-divergence cross-entropy identity, smoothed reference composition, and smoothed candidate composition bounds.
- [`EntropyObservations.lean`](Papers/arxiv_2610_33262/EntropyObservations.lean) — Plug-in compositions (`plugInProp`), upper/lower cross-entropy audit observations (Lemma 6), upper range and stake cap, and anytime-valid upper entropy confidence sequence (Proposition 7).
- [`EntropyUpperLower.lean`](Papers/arxiv_2610_33262/EntropyUpperLower.lean) — Feasible composition polytope `𝒫_t`, linear log-likelihood weight decomposition, lower stake cap, lower entropy e-process, anytime-valid lower confidence sequence (Theorem 8), and two-sided guarantee.
- [`ConvexProfile.lean`](Papers/arxiv_2610_33262/ConvexProfile.lean) — Convexity of `F_t(p; h)` over the standard simplex (Proposition 9), gradient and supporting-plane lower bound, certified rule-out validity (`supportingPlaneRuleOut_valid`), and log-sum-exp closure for mixtures of stake scales.
- [`EntropyAllocation.lean`](Papers/arxiv_2610_33262/EntropyAllocation.lean) — Three-component entropy PAS allocation, range-floor control of the lower stake cap, predictability, and Algorithm 2 supermartingale and step preservation.
- [`CrossCapEntropy.lean`](Papers/arxiv_2610_33262/CrossCapEntropy.lean) — Cross-capped upper and lower entropy stakes (Proposition 10), one-sided predictable ceiling validity, concrete measurable finite-grid cross-capped confidence sequence (`crossGridLower`, `crossGridUpper`), and `Real.artanh` reporting width (Proposition 5).
- [`BenchmarksAndSupport.lean`](Papers/arxiv_2610_33262/BenchmarksAndSupport.lean) — Finite-population Serfling benchmark (Section 3) via `ProbabilityTheory.powersetCard_serfling_tail_lt`, recall and `F₁` contribution matrices, CIFAR-10N worst-three linear-score extrema reduction and `C(10, 3) = 120`, unseen-species coupling sample-complexity lower bound `(1 - α) N ≤ 𝔼_{P₀}[T]`, and single-record species presence certification.
- [`AuditWitnesses.lean`](Papers/arxiv_2610_33262/AuditWitnesses.lean) — Genuine non-degenerate sequential audit probability space over `Equiv.Perm (Fin 4)` realizing `IsAdaptiveAudit` and jointly instantiating `pasAudit_nonvacuous`, `entropyAudit_nonvacuous`, `biodiversityAndCifar_nonvacuous`, and `unseenSpecies_nonvacuous`.

## Formalization Notes

All 10 numbered statements in `arXiv:2610.33262v2` (Lemmas 1, 4, and 6; Propositions 3, 5, 7, 9, and 10; Theorems 2 and 8) and the companion auxiliary results are formalized directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no substantive statement deviations or errata to report.
