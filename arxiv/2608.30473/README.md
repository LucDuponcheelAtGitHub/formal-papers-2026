# Bounds on the Posterior-to-Prior Ratios for Inclusion Belief under Bounded Differential Privacy (`arXiv:2608.30473v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of all definitions, lemmas, theorems, corollaries,
and analytical derivations of **`arXiv:2608.30473`** (`arXiv:2608.30473v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or
megatheorems, isolated inside `namespace Papers.arxiv_2608_30473`.

## Formalization Notes

This document records minor statement discrepancies and domain clarifications encountered while
formalizing Jan Reiter Sørensen, Heidi Søgaard Christensen, Rasmus Rask Kragh Jørgensen, and
Martin Bøgsted, *"Bounds on the Posterior-to-Prior Ratios for Inclusion Belief under Bounded
Differential Privacy"*, `arXiv:2608.30473v1` (<https://arxiv.org/abs/2608.30473>), in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Original paper copyright © 2026 the author(s), licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>; legal code at
<https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (Section 5
of CC BY 4.0). This file is part of an AI-generated Lean 4 adaptation of the preprint; no
endorsement by or affiliation with the original authors is implied. See
`Papers/arxiv-2608.30473/README.md` for full attribution details.

All counterexamples referenced below are formalized and machine-checked under standard Lean axioms
in `Papers/arxiv-2608.30473/Errata.lean` on the paper's intended bounded-dataset and mechanism
carriers (`PopulationDataset 3 2`, `populationGraph 3 2`, `DataReleaseMechanism`, and Lebesgue
`volume` on the standard Borel space `ℝ`).

---

### 1. Strict Inequality $\delta' < \delta$ in Corollary 2 (`arXiv:2608.30473v1`, `inclusionBelief.tex`, Corollary 2)

- **Source location**: `inclusionBelief.tex`, lines
  178–198 (Corollary 2), in `arXiv:2608.30473v1`.
- **Observation**: Line 189 of `inclusionBelief.tex` writes $\delta \in [\delta', 1)$ immediately
  before defining
  $$\varepsilon = \log\left(\frac{\delta e^{\varepsilon'} + \delta'}{\delta - \delta'}\right).$$
  At the left endpoint $\delta = \delta'$, the denominator $\delta - \delta'$ vanishes; moreover,
  Corollary 1 (`relationshipADPAndPDP.tex`, invoked on line 197) requires
  the strict inequality $\delta > \delta'$, because $(\varepsilon', \delta')$-approximate
  differential privacy does not imply $(\varepsilon', \delta')$-probabilistic differential privacy
  at equal slack $\delta = \delta'$.
- **Formalization repair**: In `Papers/arxiv-2608.30473/InclusionBelief.lean`, Corollary 2
  (`adp_posteriorToPriorRatio_bounds_ae_nu_of_intensity_pos`,
  `adp_posteriorToPriorRatio_bounds_ae_nu_of_pos`, `adp_posteriorToPriorRatio_bounds_ae_nu`,
  `adp_posteriorToPriorRatio_bounds_ae_law`, and
  `adp_law_posteriorToPriorRatio_failure_le_unionBadRegion`) replaces $\delta \ge \delta'$ with
  the strict hypothesis `hδ'_lt : δ' < δ`, matching Corollary 1
  (`IsApproxDPMechanism.isProbDPMechanism_of_delta_lt` in
  `Papers/arxiv-2608.30473/ProbabilisticDP.lean`).
- **Counterexample (`Papers/arxiv-2608.30473/Errata.lean`)**:
  `cor_adpPostPriorBounds_delta_eq_counterexample` exhibits an explicit mechanism
  `boundaryCounterexampleMech : DataReleaseMechanism (PopulationDataset 3 2) ℝ` whose output laws
  are absolutely continuous with respect to Lebesgue `volume` on `ℝ` and satisfy $(0, 1/2)$-ADP on
  `populationGraph 3 2`, while at $\delta = \delta' = 1/2$ the denominator $\delta - \delta'$ is
  zero, `boundaryCounterexampleMech` fails $(0, 1/2)$-pDP, and the union bad region has probability
  $P_x(S_x^\delta) = 1 > |X(I_i^c \cap \mathcal{A})|\, \delta = 1/2$.

---

### 2. Non-Inclusion Completion Cardinality $|X(I_i^c \cap \mathcal{A})| = n - m$ vs. $n - m + 1$ (`arXiv:2608.30473v1`, `failingRisk.tex` line 5 vs. `inclusionBelief.tex` line 211)

- **Source location**: `failingRisk.tex`, line 5 vs.
  `inclusionBelief.tex`, line 211, in `arXiv:2608.30473v1`.
- **Observation**: For population size $n$, dataset size $m \ge 1$, target individual $i \in P$,
  and auxiliary subset $x^- \subseteq P \setminus \{i\}$ of size $|x^-| = m - 1$, line 211 of
  `inclusionBelief.tex` records $|X(I_i^c \cap \mathcal{A})| = n - m$ (under a full-support prior),
  whereas line 5 of `failingRisk.tex` writes $p \coloneqq n - m + 1$ for the number of elements in
  $X(I_i^c \cap \mathcal{A})$. Since $m - 1$ elements of $P \setminus \{i\}$ already lie in
  $x^-$, there are $(n - 1) - (m - 1) = n - m$ ways to choose the remaining element of a size-$m$
  dataset excluding $i$, while $n - m + 1$ is the cardinality of the full auxiliary completion set
  $X(\mathcal{A}) = X(I_i \cap \mathcal{A}) \cup X(I_i^c \cap \mathcal{A})$. Because the
  inclusion-exclusion and Gaussian seed-space union formulas in Section 5 (`failingRisk.tex`,
  Section 5 union and Gaussian formulas) depend only on enumerating
  the finite set $\{x_1, \ldots, x_p\} = X(I_i^c \cap \mathcal{A})$, they remain valid with
  $p = |X(I_i^c \cap \mathcal{A})| \le n - m$.
- **Formalization repair**: `card_nonInclusionCompletions`, `ncard_image_compl_aux_le`, and
  `ncard_image_compl_aux_eq` in `Papers/arxiv-2608.30473/InclusionBelief.lean` establish the exact
  combinatorial count $n - m$ (and upper bound $\le n - m$ for arbitrary priors), while
  `Papers/arxiv-2608.30473/FailureRisk.lean` parameterizes the Section 5 union formula over the
  actual finite list of non-inclusion neighbours.
- **Counterexample (`Papers/arxiv-2608.30473/Errata.lean`)**:
  `ncard_compl_aux_counterexample` proves on `PopulationDataset 3 2` ($n = 3, m = 2$) under the
  full-support uniform prior `uniformPop32Measure` with $i = 2$ and $x^- = \{0\}$ that
  $|X(I_i^c \cap \mathcal{A})| = 1 = 3 - 2 \ne 3 - 2 + 1$, whereas $|X(\mathcal{A})| = 2 = 3 - 2 + 1$.

## Source & Attribution

- **Title**: *Bounds on the Posterior-to-Prior Ratios for Inclusion Belief under Bounded Differential Privacy*
- **Author(s)**: Jan Reiter Sørensen, Heidi Søgaard Christensen, Rasmus Rask Kragh Jørgensen, Martin Bøgsted
- **Copyright**: Copyright © 2026 Jan Reiter Sørensen, Heidi Søgaard Christensen, Rasmus Rask Kragh Jørgensen, Martin Bøgsted (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2608.30473> (`arXiv:2608.30473`, version `arXiv:2608.30473v1`, submitted 2026-08-31); arXiv `math.ST` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

Every mathematical definition, lemma, theorem, corollary, Gaussian geometric/distributional
identity, and Monte Carlo estimator property in Sections 2–6 of `arXiv:2608.30473v1` is proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical parameter-sweep
plots in Section 6 (`figures/*_sweep_plot_v3.tex`) are empirical simulation outputs rather than
mathematical theorems, whereas the Section 6 noise-calibration objective $\mathcal{L}(\sigma)$,
simulation Bayes ratio formula, degenerate $m = n$ and $\varepsilon \to \infty$ interval analyses,
and two-stage Monte Carlo unbiasedness, strong-law, variance, and consistency results are all
formalized and proved.

Minor statement discrepancies encountered in the compiled TeX source (the strict left endpoint
$\delta' < \delta$ in Corollary 2 and the combinatorial count $|X(I_i^c \cap \mathcal{A})| =
n - m$ vs. $n - m + 1$ at `failingRisk.tex` line 5) are documented in
`## Formalization Notes` with machine-checked counterexamples in
`Papers/arxiv-2608.30473/Errata.lean`.

## Module Overview

- `Papers/arxiv-2608.30473.lean`: Top-level export module re-exporting all six leaf modules below.
- `Papers/arxiv-2608.30473/Defs.lean`: Section 2 (`notationAndPreliminaries.tex`) and Section 4
  (`inclusionBelief.tex`) core carriers: graph-based data universes (`SimpleGraph`,
  `dataUniverseDist`), fixed-size bounded datasets and replace-one shortest-path Hamming distance
  (`FixedSizeDataset`, `PopulationDataset`, `replaceOneGraph`, `edist_replaceOneGraph_eq`,
  `reachable_replaceOneGraph`), seed-driven data-release mechanisms (`DataReleaseMechanism`),
  approximate, pure, and probabilistic differential privacy (`IsApproxDPMechanism`,
  `IsPureDPMechanism`, `IsProbDPMechanism`), canonical multivariate normal seed and Gaussian
  mechanism (`stdNormalSeed`, `gaussianMechanism`, `l2Sensitivity`), and Bayesian inclusion-belief
  functionals (`mechDensity`, `intensityMeasure`, `condMechDensity`, `posteriorMeasure`,
  `priorInclusionProb`, `posteriorToPriorRatio`).
- `Papers/arxiv-2608.30473/ProbabilisticDP.lean`: Section 2 classical Dwork–Roth Gaussian
  differential privacy (`isProbDPMechanism_gaussianMechanism`, `isApproxDPMechanism_gaussianMechanism`)
  and Section 3 (`relationshipADPAndPDP.tex`) equivalence and parameter conversions between
  probabilistic and approximate differential privacy: Theorem 1
  (`IsProbDPMechanism.isApproxDPMechanism`), Lemma 1 (`exists_minimal_badRegion_mechanism`),
  Theorem 2 (`IsApproxDPMechanism.isProbDPMechanism_of_lt`), Corollary 1
  (`IsApproxDPMechanism.isProbDPMechanism_of_delta_lt`), and the open half-space geometry and
  exact standard-normal CDF formula for Gaussian bad regions
  (`gaussianBadRegion_eq_density_violation`, `gaussianBadRegion_gaussianMechanism_eq_abs_sub`,
  `law_gaussianBadRegion_eq_volume_add_volume`, `law_gaussianBadRegion_eq_cdf_add_cdf`).
- `Papers/arxiv-2608.30473/InclusionBelief.lean`: Section 4 (`inclusionBelief.tex`) combinatorial
  structure of all-but-one auxiliary information, Theorem 3 (`isProbDPMechanism_iff_ae_mechDensity`),
  Lemma 2 (`condMechDensity_div_bounds_ae_nu_of_pos`, `condMechDensity_div_bounds_ae_law`),
  mixture slack compensation (`mixture_slack_compensation_bounds`), Theorem 4
  (`posteriorToPriorRatio_bounds_ae_nu_of_intensity_pos`), Corollary 2
  (`adp_posteriorToPriorRatio_bounds_ae_nu_of_intensity_pos`), prior-independent bounds
  (`priorIndep_posteriorToPriorRatio_bounds_ae_law`), union bounds, and intended-domain Gaussian
  witnesses.
- `Papers/arxiv-2608.30473/FailureRisk.lean`: Section 5 (`failingRisk.tex`) disjoint telescoping
  union decomposition (`measureReal_iUnion_eq_sum_inter_compl`), Gaussian projection moments and
  covariance matrices $\Sigma_i^{(1)}, \Sigma_i^{(2)}$, and the closed-form zero-mean multivariate
  normal box-tail CDF formula for the union bad-region mass and ratio-bound failure probability
  (`law_unionBadRegion_gaussianMechanism_eq_sum_mvnBoxTailCDF`).
- `Papers/arxiv-2608.30473/Empirical.lean`: Section 6 (`empirical.tex`) strict monotonicity and
  unique root of the Gaussian calibration objective $\mathcal{L}(\sigma)$ (`calibrationObjective`,
  `existsUnique_pos_calibrationObjective_eq_zero`), simulation Bayesian posterior-to-prior ratio
  (`ae_condMechDensity_gaussianMechanism_eq`, `ae_posterior_and_ratio_gaussianMechanism`), and
  unbiasedness, conditional strong law, variance decay, and consistency in probability of the
  two-stage Monte Carlo estimators.
- `Papers/arxiv-2608.30473/Errata.lean`: Formalized counterexamples accompanying `## Formalization Notes`.

Supporting paper-independent differential privacy prerequisites reside in
`PaperLib/InformationTheory/DifferentialPrivacy/ProbabilisticDP.lean` and
`PaperLib/InformationTheory/DifferentialPrivacy/GaussianMechanismExt.lean` (both proved under
standard Lean axioms).
