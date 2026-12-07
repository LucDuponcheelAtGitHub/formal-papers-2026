# Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV Regression

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcelo J. Moreira, Geert Ridder, and Mahrad Sharifvaghefi, *Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV Regression* (`arXiv:2603.21004v1`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV Regression*
- **Author(s)**: Marcelo J. Moreira, Geert Ridder, Mahrad Sharifvaghefi
- **Copyright**: Copyright © 2026 Marcelo J. Moreira, Geert Ridder, Mahrad Sharifvaghefi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.21004 (`arXiv:2603.21004v1`); arXiv econ.EM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all theoretical results from Sections 2–5 of `arXiv:2603.21004v1` under standard Lean axioms (zero `sorry`s and zero extra axioms):

- **Section 2 — Gaussian Reduced-Form IV Model and Test Statistics**:
  - Coordinate rotation $B_0 = \begin{pmatrix} 1 & 0 \\ -\beta_0 & 1 \end{pmatrix}$, rotated covariance $\Sigma_0 = (B_0' \otimes I_k) \Sigma (B_0 \otimes I_k)$, Schur-complement precision blocks $\Sigma^{22}, \Sigma^{11}, \Sigma^{21}$, sufficient/pivotal statistics $(T, S_{\mathrm{piv}})$, exact affine reconstruction, joint and marginal Gaussian laws, and null independence (`Model.lean`).
  - Anderson–Rubin ($AR$), one-sided and two-sided Lagrange multiplier ($LM_1, LM$), quasi-likelihood ratio ($QLR, QLR_1, QLR_2$), conditional linear combination ($LC$), likelihood ratio ($LR$), and conditional critical value function $c_\alpha(T)$ (`TestStatistics.lean`).
- **Section 3 — Total Variation Bounds and Minimax Optimality of CLR**:
  - Null and alternative normal density convex hulls $\mathcal{C}_0$ and $\mathcal{C}_1(d)$, exact Mahalanobis separation $\delta^2(\mu_i, \mu_j, \Delta)$ and extreme-point total variation identity, Lemma 1 (`minHullTVDist_le_cdf_chiSquared`), and Proposition 1 (`clr_power_lower_bound`) (`DensitySeparation.lean`), together with Lemma 2 (`condCriticalValue_lr_le_chiSqQuantile`) (`TestStatistics.lean`) and Kraft's minimax upper bound (`any_test_power_size_gap_le_minHullTVDist`) (`CLRTest.lean`).
  - Rotated randomized CLR test (`clrTestRotated`), null size control (`clrTestRotated_null_power_le`), uniform alternative lower bound (`clrTestRotated_alt_power_ge`, `clrPowerSizeGap_ge`) (`CLRTest.lean`), and Theorem 1 (`clr_power_size_gap_tendsto_one_iff`, `clr_power_size_gap_tendsto_one_of_exists_test`, `clr_power_size_gap_tendsto_one_iff_of_schedule`, `clr_power_size_gap_tendsto_one_of_exists_test_of_schedule`, and `exists_clrCriticalLevel_schedule`) proving that the worst-case power–size gap of the CLR test converges to $1$ if and only if the minimum total variation distance between $\mathcal{C}_0$ and $\mathcal{C}_1(d)$ converges to $1$, so CLR attains the decision-theoretic frontier whenever any randomized test can (`CLRPower.lean`).
- **Section 4 — LM-Based Tests and Failure Under Impossibility Designs**:
  - Exact Gaussian representation of $LM_1$, deterministic drift $c(\Delta, \mu)$, fixed-alternative asymptotic variance $\sigma^2_{\mathrm{FA}}$ and numerator/denominator variance decomposition (`LMAsymptoticsBase.lean`).
  - Proposition 2 (`tendstoInDistribution_lm1Stat_sivLA`) under strong instruments and local alternatives and Theorem 2 (`tendstoInDistribution_lm1Stat_sub_drift_sivFA`) under fixed alternatives (`StrongInstrumentAsymptotics.lean`).
  - Assumption ID, Proposition 3 (`exists_impossibilityDesign_iff_zero_mem_convexHull_spectrum`), Corollary 1 (`tendstoInDistribution_lm1Stat_sivFA_id`), finite drift ceiling $\overline{m}$ (`abs_lmDriftID_le_lmDriftBound`, `tendsto_abs_lmDriftID`, `lmDriftBound_smul`, `tendsto_lmDriftBound_smul_nhds_zero`), and the anti-diagonal covariance design witness (`ImpossibilityDesigns.lean`).
  - Proposition 4 (`tendsto_qlrStat_atTop`, `qlrStat_le_of_gt`, `qlrStat_le_div_one_sub`) characterizing QLR collapse to LM (`TestStatistics.lean`).
- **Section 5 — Diagnostic Geometry for Impossibility Designs**:
  - Semi-algebraic confidence intersection, confidence bound optimization, uniqueness of the trivial solution when $0$ lies outside the convex hull of the spectrum of $H$, first-order optimality and whitened pencil identities, ray scaling formulas, minimum squared scale property, and reflection symmetry (`DiagnosticGeometry.lean`).
  - Empirical Monte Carlo simulations and country-level numerical estimates/plots (`Table 1`, `Figures 1–3`) in Sections 4–5 are numerical illustrations and lie outside the formal theorem scope.

## Module Map

### Paper Modules (`Papers.arxiv_2603_21004`)

- [`Papers/arxiv_2603_21004.lean`](Papers/arxiv_2603_21004/): Top-level module re-exporting all formalization components.
- [`Papers/arxiv_2603_21004/Model.lean`](Papers/arxiv_2603_21004/Model.lean): Rotated Gaussian reduced-form IV experiment, Schur precision blocks, $(T, S_{\mathrm{piv}})$, and null independence.
- [`Papers/arxiv_2603_21004/TestStatistics.lean`](Papers/arxiv_2603_21004/TestStatistics.lean): IV test statistics, Lemma 2, and Proposition 4.
- [`Papers/arxiv_2603_21004/DensitySeparation.lean`](Papers/arxiv_2603_21004/DensitySeparation.lean): Null/alternative density convex hulls, Mahalanobis separation, Lemma 1, and Proposition 1.
- [`Papers/arxiv_2603_21004/CLRTest.lean`](Papers/arxiv_2603_21004/CLRTest.lean): Rotated CLR randomized test, Kraft minimax upper bound, null size control, and uniform alternative power lower bound.
- [`Papers/arxiv_2603_21004/CLRPower.lean`](Papers/arxiv_2603_21004/CLRPower.lean): Constructive critical-level schedule and Theorem 1.
- [`Papers/arxiv_2603_21004/LMAsymptoticsBase.lean`](Papers/arxiv_2603_21004/LMAsymptoticsBase.lean): Centered Gaussian $LM_1$ representation (Section 4), deterministic drift $c(\Delta, \mu)$, fixed-alternative asymptotic variance decomposition, and convergence helpers.
- [`Papers/arxiv_2603_21004/StrongInstrumentAsymptotics.lean`](Papers/arxiv_2603_21004/StrongInstrumentAsymptotics.lean): Strong-instrument local and fixed-alternative asymptotics (Proposition 2 and Theorem 2).
- [`Papers/arxiv_2603_21004/ImpossibilityDesigns.lean`](Papers/arxiv_2603_21004/ImpossibilityDesigns.lean): Spectral characterization of impossibility designs (Proposition 3); Corollary 1 and the finite LM drift bound $\overline{m}$ (Section 4.3); and the anti-diagonal covariance witness.
- [`Papers/arxiv_2603_21004/DiagnosticGeometry.lean`](Papers/arxiv_2603_21004/DiagnosticGeometry.lean): Semi-algebraic confidence intersection, confidence bound, whitened pencil FOCs, ray scaling, and symmetry.

### Supporting Reusable Library Modules (`PaperLib`)

- `PaperLib.LinearAlgebra.Matrix.SchurBlock`: Positive-definite block congruence, Schur complements, explicit $2 \times 2$ block inversion, Woodbury identity, and `Fin 2 × ι` Kronecker-block congruences.
- `PaperLib.LinearAlgebra.QuadraticForm.IndefiniteQuadratic`: Spectral convex-hull characterization of isotropic vectors for real quadratic forms and whitened Mahalanobis pencil identities.
- `PaperLib.Probability.Decision.GaussianTotalVariation`: Exact closed-form total variation distance between homoscedastic multivariate Gaussians and Kraft's convex-hull total-variation minimax theorem.

## Formalization Notes

- **Source**: Marcelo J. Moreira, Geert Ridder, Mahrad Sharifvaghefi, *Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV Regression*, `arXiv:2603.21004v1` (CC BY 4.0).
- **Theorem 1 (`CLRPower.lean`)**: Formalized both in existential level-sequence form (`clr_power_size_gap_tendsto_one_iff`, `clr_power_size_gap_tendsto_one_of_exists_test`) and in critical-level-schedule form (`clr_power_size_gap_tendsto_one_iff_of_schedule`, `clr_power_size_gap_tendsto_one_of_exists_test_of_schedule`, supported by the constructive schedule `exists_clrCriticalLevel_schedule`). No divergence condition is assumed globally on the separation sequence `dₘ`, so both bounded/non-diverging (`clr_power_size_gap_bounded_false_witness`) and diverging (`clr_power_size_gap_diverging_witness`) `dₘ` regimes are covered. For the schedule version, Proposition 1's third exponential tail bound uses the sharp rate $(\max\{0, d - q_{1-\alpha(d)}(k)\})^2 / d \to \infty$ as $d \to \infty$ (implied whenever $q_{1-\alpha(d)}(k)/d \to 0$ as in `Low_Power_arxiv.tex:575`, whereas $d - q_{1-\alpha}(k) \to \infty$ alone with $d - q = O(\sqrt{d})$ leaves that tail term bounded away from $0$).
- **Theorem 2 (`StrongInstrumentAsymptotics.lean`) & Corollary 1 (`ImpossibilityDesigns.lean`)**: `tendstoInDistribution_lm1Stat_sub_drift_sivFA` and `tendstoInDistribution_lm1Stat_sivFA_id` include the non-degeneracy guard `hγ : sivFAGamma S β₀ D Δ π ≠ 0` so that $\|\gamma\|^{-2}$ and the orthogonal projection matrix $M_\gamma = I_k - \gamma\gamma'/\|\gamma\|^2$ are well-defined (witnessed non-vacuously on impossibility designs by `sivFAGamma_antiDiagCov4_ne_zero` and `antiDiagCov4_sivFA_id_nonvacuity`).
- **Proposition 4 (`TestStatistics.lean`)**: `tendsto_qlrStat_atTop` includes the ordering hypothesis `hlm_le : lm ≤ ar`, which always holds for the model test statistics by Cauchy–Schwarz (`lmStat_le_arStat`).
- **Assumption NA (`StrongInstrumentAsymptotics.lean`, `ImpossibilityDesigns.lean`)**: Assumption NA(a) ($n^{-1} Z_n' Z_n \to D \succ 0$) and Assumption NA(c) (asymptotic standard normality of the centered pivotal and sufficient statistics $(U_{S,n}, U_{T,n}) \to_d \mathcal{N}(0, I_{2k})$) are stated inline as explicit theorem hypotheses; Assumption NA(b) ($n^{-1} V'V \overset{p}{\to} \Omega \succ 0$) is omitted because Sections 2–5 analyze the Gaussian reduced-form experiment with known covariance $\Sigma$.
- **Drift-bound scaling guard (`ImpossibilityDesigns.lean`)**: `lmDriftBound_smul` requires positive-definite `S`, nonzero scaling `hη : η ≠ 0`, and positive denominator quadratic form `hB : 0 < ...` corresponding to `Low_Power_arxiv.tex:801`.
- **Numbering convention**: `Low_Power_arxiv.tex` uses separate counters per theorem environment (`Lemma 1–2`, `Proposition 1–4`, `Theorem 1–2`, `Corollary 1`); all docstrings and this README align 1:1 with those counters.
