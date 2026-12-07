# LABS: Extending the Scope of Binary Segmentation via a Look-Ahead Device (`arXiv:2608.21122v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of Look-Ahead Binary Segmentation (LABS), its grid-based extension (LABS-Grid), and strengthened Schwarz Information Criterion (sSIC) model selection from Piotr Fryzlewicz's preprint `arXiv:2608.21122v1`.

## Source & Attribution

- **Title**: *LABS: Extending the scope of binary segmentation via a look-ahead device*
- **Author(s)**: Piotr Fryzlewicz
- **Copyright**: Copyright © 2026 Piotr Fryzlewicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21122 (`arXiv:2608.21122v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every mathematical definition, algorithm, assumption, lemma, proposition, corollary, and theorem of `arXiv:2608.21122v1` (Sections 2–5 and Supplement Sections S1–S5), together with joint intended-domain non-vacuity witnesses on the two-kink trap signal under i.i.d. Gaussian noise. All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Empirical & narrative sections**: The Monte Carlo simulation and timing tables (Sections 4.4 and 5), the global temperature anomaly data application (Section 6), and the narrative comparisons with constraint-satisfaction, SAT, decision-tree, numerical-linear-algebra, and Bayesian methods (Supplement Section S6) consist exclusively of empirical experiments and prose discussion. Remark S5.2 also notes that the empirical grids in Section 5 use multipliers $a \le 1.50$, whereas the asymptotic sufficient condition in Assumption S5.2 requires a grid multiplier exceeding $2$.

## Module Map

Root umbrella module: `Papers/arxiv_2608_21122.lean`. All declarations live inside `namespace Papers.arxiv_2608_21122`.

| Module | Mathematical Content | Source Section / Results |
| :--- | :--- | :--- |
| `Contrast.lean` | Piecewise-linear signal model `IsContinuousPiecewiseLinear`, `trapSignal`, CUSUM/GLR contrast `linContrast`, closed-form discrete orthogonal hinge projection `projHingeVec` | Sec. 2 (Eqs. (1)–(7)), Supp. Lemma S2.2 |
| `Algorithm.lean` | `leftmostArgmax`, `binSeg`, `labs`, rounded grid `gridPoint`, `gridSearch`, `labsGrid`, and $M = R = 2$ equivalence `labsGrid_two_two_eq_labs` | Sec. 2 (Alg. 1), Sec. 3 (Alg. 2), Supp. S1 (Alg. S1) |
| `DiscreteSignal.lean` | Live kinks `liveKinks`, window signal representation `signal_window_rep`, two-sided $x^{3/2}$ signal strength law `signalStrength_two_sided`, regimes | Supp. S2.1–S2.3 (Lemmas S2.1–S2.2, Cor. S2.1) |
| `DiscreteGram.lean` | Exact discrete & continuum Gram determinants, polynomial comparison, two-sided contrast separation `discrete_two_sided_separation`, `continuum_separation` | Supp. S2.5–S2.6 (Lemmas S2.4–S2.6, Cor. S2.2) |
| `DiscreteToolkit.lean` | Simultaneous uniform sub-Gaussian noise event `noiseGoodEvent` ($E_n$) and union-bound convergence `tendsto_prob_noiseGoodEvent` | Supp. S2.4 (Lemma S2.3) |
| `ContinuumKernel.lean` | Continuum $L^2(\alpha,\beta)$ hinge projection, population profile `popProfile`, recursion `pop`, tree `popTree`, `PopTerminates`, `PopNonDegenerate`, `pop_eq_liveKinks` | Sec. 4.2 (Def. 4.1, Prop. 4.1, Assumptions 4.1–4.2), Supp. S3.1 (Lemma S3.1) |
| `ContinuumPopulation.lean` | Weighted discrete-to-continuum Gram discretization and uniform Riemann profile estimate `discreteProfile_sub_continuum_bound` | Supp. S2.7 (Lemma S2.7) |
| `PopulationPerturbation.lean` | $C^2$ endpoint-perturbation stability `popProfileSubset_conseq`, joint continuity, and single-kink negative second derivative | Supp. S3.2 (Lemma S3.2) & Sec. 4.2 (Assumption 4.2) |
| `PopulationConstants.lean` | Signal spacing/jump constants (`deltaMin`, `dMin`, `dMax`), tree structure, re-test windows, tree constants, and uniform `popTree_conseq` | Sec. 4.1, Supp. S3.1–S3.2 |
| `WindowLocalization.lean` | Tracking windows `TracksWindow`, `tracking_separates_kinks`, `no_detection_of_small_edgeDist`, `no_detection_of_affine`, `detection_and_localization` | Supp. S3.3 (Lemmas S3.3–S3.5) |
| `SampleTransfer.lean` | Continuum-to-sample profile transfer `transfer_to_sample_window` and single-kink sample localization `single_kink_detection_and_localization` | Supp. S3.3 (Lemma S3.6), Prop. S3.1, Lemma S4.3 |
| `Consistency.lean` | Threshold `labsThreshold`, node tracking radii `nodeTrackingConst`, `trackingStarConst`, recursion tracking, and Main Theorem `labs_consistency_of_any` | Sec. 4.3 (Thm. 4.1), Supp. S3.3–S3.4 (Prop. S3.1, Remark S3.2) |
| `GridProfile.lean` | Rescaled $M$-grid, pooled profile `pooledProfile`, amplitude `pooledAmplitude`, `pooledArgmax`, attaining pairs, harmonic single-kink dominance | Supp. S4.1 (Prop. S4.1), Lemma S4.3 |
| `GridPopulation.lean` | Population LABS-Grid recursion `gridPopRun`, `gridPop`, `gridPopTree`, `GridPopTerminates`, exact recovery, and $M = R = 2$ equivalence | Supp. S4.1 (Prop. S4.1) |
| `GridConstants.lean` | `GridPopNonDegenerate`, grid constants `gridKappa`, `gridGapIota`, `gridLambdaDet`, `gridRetestGapIota`, uniform `gridAttainingPair_conseq` | Supp. S4.2 |
| `GridTransfer.lean` | Sample-to-population grid tracking, grid no-detection, node-level grid detection/localization, and one-kink re-test localization | Supp. S4.3 (Lemmas S4.1–S4.3) |
| `GridConsistency.lean` | Grid tracking radii, recursion tracking, asymptotic LABS-Grid consistency `labsGrid_consistency_of_any`, `labsGrid_two_two_recovers_labs_consistency`, witness | Supp. S4.3–S4.4 (Prop. S4.2, Thm. S4.1) |
| `NonVacuity.lean` | Single-kink and symmetric two-kink trap population witnesses, triangular-array realizations, i.i.d. Gaussian space, `trap_gaussian_joint_nonvacuity` | Sec. 2 (Eqs. (1)–(7)), Sec. 4.2, joint non-vacuity |
| `ModelSelectionPrep.lean` | Knot subspace `knotSubspace`, `rss`, `approxError`, `sSIC`, `sSICMinimizer`, approximation bounds, Hanson–Wright noise bound, size reduction | Supp. S5.1, S5.3 (Lemmas S5.1–S5.2), S5.6 (Lemma S5.3) |
| `ModelSelectionMedian.lean` | Normalized second differences `secondDiff`, MAD estimator `hatSigmaMAD`, affine invariance, and consistency `tendsto_hatSigmaMAD_gaussian` | Sec. 5.2, Supp. S5.1–S5.2 |
| `ModelSelectionCore.lean` | Threshold path `ssicGridPath`, assumptions `SsicNoiseAssump`/`SsicGridAssump`/`SsicPathAssump`, grid sufficiency for $a_\star > 2$, 7-step deterministic core | Sec. 5.2, Supp. S5.1–S5.2, S5.4 (Remark S5.2, Thm. S5.1 Steps 1–7) |
| `ModelSelectionTree.lean` | Threshold-independent `ProposalTree`, bottom-up breakpoint sweep, finiteness of threshold outputs, and `sizeIndexedPath` / `sizeIndexedSSICMinimizer` | Supp. S5.6 |
| `ModelSelectionSSIC.lean` | Grid-path sSIC consistency `sSIC_consistency`, size-path sSIC consistency `sSIC_sizePath_consistency`, `labs`/`labsGrid`/Gaussian-MAD specializations, and non-vacuity | Sec. 5.2, Supp. S5.4–S5.6 (Thms. S5.1–S5.2) |

## Formalization Notes

Formalized source: Piotr Fryzlewicz, *"LABS: Extending the scope of binary segmentation via a look-ahead device"*, `arXiv:2608.21122v1` (compiled `LABS_arxiv.tex`).

- **Right-boundary rounding constant in Supplement Lemma S3.3 (`tracking_separates_kinks`)**: In Supplement Lemma S3.3, the manuscript states the exterior-kink edge-distance bound $x_j(s, e) \le C_\star \bar{r}_n + 1$ for $j \notin V(\alpha, \beta)$. When a kink lies on the right population boundary ($q_j = \beta$, so $\tau_j = \lfloor n\beta \rfloor$) and the sample right endpoint satisfies $|e - n\beta| \le C_\star \bar{r}_n$, the quantity $e + 1 - \lfloor n\beta \rfloor$ can exceed $C_\star \bar{r}_n + 1$ by up to $1$ due to the fractional part of $n\beta$ (for example, when $\{n\beta\} = 0.9$ and $\{C_\star \bar{r}_n\} = 0.2$). In `Papers/arxiv_2608_21122/WindowLocalization.lean`, `tracking_separates_kinks` therefore establishes the repaired bound `edgeDist s e (triangularKink q n j) ≤ Cstar * rBar n + 2`, which is absorbed into $(C_\star + 1)\bar{r}_n$ for $n \ge 4$ and leaves all signal-strength estimates and downstream theorems unchanged. Matching generalized `+ 2` edge-distance hypotheses (strictly stronger than `+ 1`) are used in Supplement Lemma S3.4 (`no_detection_of_small_edgeDist` in `Papers/arxiv_2608_21122/WindowLocalization.lean`) and Supplement Lemma S4.1 (`grid_no_detection` in `Papers/arxiv_2608_21122/GridTransfer.lean`).
