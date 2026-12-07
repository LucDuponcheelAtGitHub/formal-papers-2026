# Tail-Calibrated Soft-Output GRAND for Finite-Memory Noise-Effect Posteriors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.04068v1` inside `namespace Papers.arxiv_2608_04068`.

## Formalization Notes

**Paper**: Behrooz Razeghi, *"Tail-Calibrated Soft-Output GRAND for Finite-Memory Noise-Effect Posteriors"*, `arXiv:2608.04068v1` (https://arxiv.org/abs/2608.04068).

None.

## Source & Attribution

- **Title**: *Tail-Calibrated Soft-Output GRAND for Finite-Memory Noise-Effect Posteriors*
- **Author(s)**: Behrooz Razeghi
- **Copyright**: Copyright © 2026 Behrooz Razeghi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04068 (`arXiv:2608.04068v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every mathematical definition, recursive procedure, remark, and theorem in `arXiv:2608.04068v1` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture or preprint hypotheses:

- **Sections II & III (System Model & Tail-Calibrated SOGRAND)**: hard-decision and additive binary noise-effect bijections, ambient full-space normalized posteriors versus codebook-restricted APP distributions, first-order and general memory-$m$ shift-register trellis energies, finite-state forward and backward (BCJR) recursions for the partition function and full-space bit marginals, burst-atom excess-energy decomposition and unique separated maximal-run representation, approximate energy-ordering log-ratio distortion bounds, bitwise APP and extended-real APP LLR estimators, extrinsic LLR decomposition under product bit priors, Algorithm 1 loop invariants, and Remark 2 stopping-mode relations (including preservation of the first-hit hard decision under tail-calibrated continuation).
- **Section IV (Theoretical Guarantees)**:
  - **Theorem 1 (`ml_property`)**: maximum-likelihood optimality of the first codeword encountered under exact nondecreasing posterior-energy enumeration.
  - **Theorem 2 (`cond_expectation_unqueriedCodebookMass`, `cond_variance_unqueriedCodebookMass_eq`, `cond_variance_unqueriedCodebookMass_le`, `cond_prob_abs_unqueriedCodebookMass_sub_ge_le`)**: conditional expectation $\mathbb{E}_C[U_q \mid \mathcal{E}_q(\ell_q)] = p_q T_q$, exact hypergeometric conditional variance formula and upper bound, effective tail support size $N_{\mathrm{eff}}(q)$, and Chebyshev relative-error concentration under the fixed-size random-codebook ensemble, together with the Remark counterexample (`rlc_conditional_nonuniformity_counterexample`) showing failure of conditional uniformity under random linear codes.
  - **Theorem 3 (`abs_trueMissingListProb_sub_estMissingListProb_le`, `trueMissingListProb_le_of_estMissingListProb_le`, `tail_calibrated_reliability`)**: perturbation bound between $P_{\mathrm{miss}}(q)$ and $\widehat P_{\mathrm{miss}}(q)$ and true missing-list probability bound $\frac{(1+\epsilon)\eta}{1+\epsilon\eta}$ at tail-calibrated stopping.
  - **Theorem 4 (`posterior_tail_abandonment`, `tendsto_abandonedGrandBlockErrorProb_zero`, `tendsto_fullGrand_stationaryErgodic_error_zero`, `tendsto_abandonedGrand_stationaryErgodic_error_zero`, `tendsto_abandonedGrand_guessworkThreshold_error_zero`)**: ambient-tail abandonment bound $P_{\mathrm{e}}^{\mathrm{ab}}(n) \le P_{\mathrm{e}}^{\mathrm{full}}(n) + \epsilon_n$ via regular conditional distributions (`ProbabilityTheory.condDistrib`), plus unconditional capacity achievability of both full GRAND and ambient-tail-abandoned GRAND over binary additive stationary ergodic hard-decision noise channels for all rates $R_{\mathrm{c}} < 1 - H(\mathbf{Z})$ (proved via the Shannon–McMillan–Breiman theorem in `PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan`).
- **Section V (Numerical Evaluation)**: the mathematical definitions and properties of the expected calibration error (`expectedCalibrationError`) and software-work counter (`softwareWorkProxy`) are formalized; finite-sample Monte Carlo simulation tables and plots in Section V are empirical evaluations outside theorem scope.

## Module Structure

- `Papers/arxiv_2608_04068.lean`: top-level umbrella module re-exporting all six formalization modules.
- `Papers/arxiv_2608_04068/Defs.lean`: system model, ambient and codebook posteriors, first-order Gibbs posterior energy, query prefixes, denominator split $D(C_n, r^n) = S_q + U_q$, and occupancy plug-in estimators.
- `Papers/arxiv_2608_04068/Enumeration.lean`: potential reparameterization invariance, first-order and memory-$m$ trellis forward recursions, burst-atom expansion, unique maximal-run decomposition, multi-burst additivity, stationary binary Markov burst-favoring theorem, and approximate energy-ordering distortion bounds.
- `Papers/arxiv_2608_04068/SoftOutputAndStopping.lean`: first-hit, list-size, and tail-calibrated stopping rules, Algorithm 1 verification, BCJR backward recursion and forward–backward smoothing, bitwise soft outputs and extended-real APP LLRs, extrinsic LLRs, expected calibration error, and software-work count.
- `Papers/arxiv_2608_04068/MLAndPerturbation.lean`: Bayesian codebook APP and missing-list identities, Theorem 1 (ML property under exact enumeration), Theorem 3 (missing-list perturbation and stopping bounds), and joint intended-domain witnesses.
- `Papers/arxiv_2608_04068/RandomCodebook.lean`: fixed-size random-codebook measure and transcript conditioning, Theorem 2 (conditional mean, exact variance, variance bound, and Chebyshev concentration), bitwise conditional unbiasedness, random-linear-code conditional non-uniformity counterexample, and joint non-vacuity witness.
- `Papers/arxiv_2608_04068/AbandonmentAndCapacity.lean`: Theorem 4 (ambient-tail abandonment bound and vanishing-error transfer) and unconditional stationary-ergodic GRAND and abandoned-GRAND capacity achievability below $1 - H(\mathbf{Z})$, instantiated on a non-degenerate Bernoulli shift noise process.
