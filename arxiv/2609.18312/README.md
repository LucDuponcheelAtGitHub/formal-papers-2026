# RDT Based Upper Bounds on the Largest Average Submatrix Values (`arXiv:2609.18312v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, intermediate derivations, theorems, and
corollaries of `arXiv:2609.18312v1`.

## Formalization Notes

Source: Mihailo Stojnic, *"RDT based upper bounds on the largest average submatrix values"*,
`arXiv:2609.18312v1` (`submatub.tex`).

### 1. Strict-Lifting Positivity Condition ($\hat{c}_3 > 0$) in Corollary 3

- **Compiled location**: Section 4.1, Corollary 3 (Eqs. (58)–(61)).
- **Statement note**: Corollary 3 states that if $\hat{\nu} \in \mathbb{R}$ satisfies the
  first-order equation Eq. (59) with $b$ and $\hat{c}_3$ defined by Eq. (58), then
  $(\hat{c}_3, \hat{\nu}, \hat{\nu})$ is optimal in Eq. (56) and
  $\lim_{n \to \infty} \sqrt{n}\,L^{(2)} = \frac{1}{\beta}(\hat{c}_3 + b + 2\hat{\nu}\sqrt{\beta})$.
  Consistent with the paper's subsequent discussion that the lifting effect is active on a proper
  sub-interval of $\beta \in (0, 1)$ (Section 4.1 and Tables 1–2, where $c_3 \to 0$ in the plain
  regime), this stationary evaluation requires $\hat{c}_3 > 0$ (an interior minimizer under strict
  lifting):
  1. **Boundary stationary root at every $\beta \in (0, 1)$**: For every $\beta \in (0, 1)$, the
     plain RDT quantile $\nu_0 = \sqrt{2}\,\mathrm{erfinv}(1 - 2\beta)$ satisfies Eqs. (58)–(59)
     with $\hat{c}_3 = 0$, and the formula $\frac{1}{\beta}(\hat{c}_3 + b + 2\nu_0\sqrt{\beta})$
     evaluates to the plain RDT bound
     $\sqrt{2 / (\pi \beta^3)}\,\exp(-(\mathrm{erfinv}(1 - 2\beta))^2)$
     (`Papers.arxiv_2609_18312.plainQuantile_liftedSquareOptC₃_eq_zero` in
     `LiftedAsymptotics.lean`). At $\beta = 1 / 100$, this value strictly exceeds the lifted RDT
     limit `liftedRdtSquareBound (1 / 100)`
     (`Papers.arxiv_2609_18312.liftedRdtSquareBound_one_div_100_lt_plain_root`).
  2. **Absence of a positive root at $\beta = 1 / 2$**: At $\beta = 1 / 2$, the lifted square
     infimum equals $4 / \sqrt{\pi}$ (`Papers.arxiv_2609_18312.liftedRdtSquareBound_one_half`),
     every interior point $(c_3, \nu)$ with $c_3 > 0$ has rescaled objective strictly greater than
     $4 / \sqrt{\pi}$ (`Papers.arxiv_2609_18312.liftedSquareObjective_one_half_gt`), and no
     $\hat{\nu} \in \mathbb{R}$ satisfies Eqs. (58)–(59) with $\hat{c}_3 > 0$
     (`Papers.arxiv_2609_18312.not_exists_pos_liftedSquareOptC₃_one_half`).
- **Formalized resolution**:
  - `Papers.arxiv_2609_18312.liftedSquareObjective_eq_of_stationary` and
    `Papers.arxiv_2609_18312.stationary_and_liftedRdtSquareBound_eq_of_isMinOn`
    (`LiftedCalculus.lean`) establish the exact objective evaluation and stationarity at any
    interior minimizer $(\hat{c}_3, \hat{\nu})$ with $\hat{c}_3 > 0$.
  - `Papers.arxiv_2609_18312.exists_isMinOn_liftedSquareObjective_of_lt_plain`
    (`LiftedAsymptotics.lean`), `Papers.arxiv_2609_18312.lifted_square_stationary_chain_of_lt_plain`,
    and `Papers.arxiv_2609_18312.eventually_exists_pos_stationary_liftedSquare_atZero`
    (`MainTheorems.lean`) prove that whenever lifted RDT strictly improves upon plain RDT—including
    for all sufficiently small $\beta > 0$ and concretely at $\beta = 1 / 100$—an interior global
    minimizer with $\hat{c}_3 > 0$ exists and satisfies all conclusions of Corollary 3.

### 2. Finite-Dimension Moment-Generating Function Displays (Eqs. (50)–(52))

- **Compiled location**: Section 4.1, Eqs. (50)–(52), preceding Theorem 6.
- **Derivation note**: Eqs. (50)–(52) write equality (`=`) at finite matrix dimensions $(m, n)$
  when commuting $\frac{1}{c_3}\log \mathbb{E}[\exp(c_3 \cdot)]$ with $\min_{\nu}$, i.e., replacing
  $\frac{1}{c_3}\log \mathbb{E}[\exp(c_3 \min_{\nu} \phi(h, \nu))]$ by
  $\min_{\nu} \frac{1}{c_3}\log \mathbb{E}[\exp(c_3 \phi(h, \nu))]$. Because a deterministic
  scalar threshold $\nu$ cannot match the sample-dependent optimal threshold simultaneously across
  all Gaussian realizations in finite dimension, the left-hand side is strictly smaller for finite
  $d \ge 2$: at $d = 2$, $k = 1$, $c_3 = 1$,
  `Papers.arxiv_2609_18312.strict_lt_mgf_submatrixMaxLinear_fin_two` (`LiftedDualLimit.lean`)
  proves strict inequality.
- **Formalized resolution**: `Papers.arxiv_2609_18312.integral_exp_mul_submatrixMaxLinear_le`
  establishes the finite-dimension upper bound $\le$ for every $\nu \in \mathbb{R}$, and
  `Papers.arxiv_2609_18312.tilted_binomial_le_log_integral_exp_submatrixMaxLinear` establishes a
  matching finite-dimension lower bound up to an additive $-\log(d + 1)$ binomial-mode concentration
  term. Under the $c_3 \mapsto c_3 \sqrt{n}$ scaling of Eq. (53), the $(\log n)/n$ gap vanishes as
  $n \to \infty$, so Theorem 6 (Eqs. (56)–(57)) holds with exact asymptotic equality
  (`Papers.arxiv_2609_18312.tendsto_sqrt_mul_liftedRandomDual`).

## Source & Attribution

- **Title**: *RDT based upper bounds on the largest average submatrix values*
- **Author(s)**: Mihailo Stojnic
- **Copyright**: Copyright © 2026 Mihailo Stojnic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18312 (`arXiv:2609.18312v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All compiled definitions, algebraic primal/dual representations,
  Gaussian comparison theorems (Theorems 2 and 5), plain and lifted Random Duality Theory (RDT)
  bounds in the proportional regime (Theorems 1, 3, 4, and 6, plus the finite-dimensional and
  high-probability concentration statements of Remark 1), square-matrix specializations and
  small-submatrix $\beta \to 0^+$ asymptotics (Corollaries 1, 2, 3, and 4, the $\sqrt{2}$ lifting
  improvement factor, and the sublinear scaling identities) are formalized.
- **Empirical plots & tables**: Figures 1–2 and Tables 1–2 include numerical evaluations and
  empirical simulations of the heuristic Largest Average Submatrix (LAS) greedy procedure at
  $m = n = 3000$; empirical simulation runs are not theorem statements, while the theoretical plain
  and lifted RDT curves plotted and tabulated there are formalized (including exact midpoint
  evaluations at $\beta = 1 / 2$ and a verified strict-lifting Gaussian ensemble witness at
  $\beta = 1 / 100$). See `## Formalization Notes` for two statement and derivation notes on
  Corollary 3 and Eqs. (50)–(52).

## Module Map

- `PaperLib/Probability/GaussianCorrelation/GordonComparison.lean`: Function-space Slepian orthant
  comparison, stochastic dominance of extrema, Gordon's monotone functional comparison, expectation
  and exponential-moment MGF specializations, and sharpness witnesses (built on
  `PaperLib/Probability/GaussianCorrelation/Slepian.lean`).
- `Papers/arxiv_2609_18312/Defs.lean`: Submatrix averages `submatrixAvg` and `maxAvgSubmatrix`,
  maximizing index/vector predicates, discrete indicator spheres `submatrixUnitSphere`, quadratic
  representation, strong Lagrangian threshold duality for `submatrixMaxLinear`, and the plain and
  lifted random dual functionals `plainRandomDual` and `liftedRandomDual`.
- `Papers/arxiv_2609_18312/PlainCalculus.lean`: Closed-form Gaussian threshold integral
  `plainDualIntegral`, plain dual objective `plainDualOmega`, unique optimal quantiles
  `plainOptNu₁` and `plainOptNu₂`, closed-form rectangular and square bounds `plainRdtBound` and
  `plainRdtSquareBound`, global strict bound $< 2\sqrt{(2/\beta)\log(1/\beta)}$, and exact
  $\beta \to 0^+$ asymptotics.
- `Papers/arxiv_2609_18312/LiftedCalculus.lean`: Closed-form lifted threshold integral
  `liftedDualIntegral`, rectangular and square lifted objectives `liftedDualObjective` and
  `liftedSquareObjective`, Mills' ratio strict convexity and unique $\nu$-minimizer `liftedOptNu`,
  lifted-vs-plain inequality, and stationary-point evaluation (`IsLiftedStationaryPt`,
  `liftedSquareCoeffB`, `liftedSquareOptC₃`).
- `Papers/arxiv_2609_18312/LiftedAsymptotics.lean`: Interior global minimizer existence under
  strict lifting, small-$\beta$ strict-lifting theorem and concrete $\beta = 1 / 100$ witness,
  boundary and $\beta = 1 / 2$ stationary-system counterexamples, exact
  $2\sqrt{(1/\beta)\log(1/\beta)}$ small-$\beta$ asymptotics, and sublinear scaling identities.
- `Papers/arxiv_2609_18312/GaussianComparison.lean`: Primal and dual auxiliary Gaussian processes
  `primalGaussianProc` and `dualGaussianProc`, covariance difference factorization, finite-$n$
  plain and lifted random duality inequalities `expectedMaxAvgSubmatrix ≤ liftedRandomDual ≤
  expectedPlainRandomDual`, and general probability-space integral transfers.
- `Papers/arxiv_2609_18312/PlainDualLimit.lean`: Uniform threshold law of large numbers for
  `submatrixMaxLinear`, proportional-regime limit $\sqrt{n}\,\mathbb{E}[L_n] \to
  \mathrm{plainRdtBound}\,\alpha\,\beta_1\,\beta_2$, primal `limsup` upper bounds, Euclidean
  Lipschitz bounds, and high-probability concentration via Gaussian log-Sobolev inequalities.
- `Papers/arxiv_2609_18312/LiftedDualLimit.lean`: Rectangular lifted-vs-plain limit comparison,
  continuity of optimal lifted thresholds, finite-dimensional MGF upper bound, strict finite-$d$
  witness, tilted binomial-mode lower bound, and proportional-regime convergence of
  $\sqrt{n}\,L^{(2)}_n$.
- `Papers/arxiv_2609_18312/MainTheorems.lean`: End-to-end rectangular and square plain/lifted RDT
  theorem chains, the $\sqrt{2}$ small-$\beta$ lifting improvement ratio, and a joint non-vacuity
  witness on canonical product Gaussian probability spaces at $\beta = 1 / 100$.
- `Papers/arxiv_2609_18312.lean`: Top-level public import umbrella for `Papers.arxiv_2609_18312`.

## Source-to-Lean Correspondence

| Source item (`submatub.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 2.1 (Eqs. (1)–(3)) & Section 3.1 (Eqs. (4)–(6)) | `submatrixAvg`, `maxAvgSubmatrix`, `IsMaxAvgSubmatrixPair`, `exists_isMaxAvgSubmatrixPair`, `submatrixUnitSphere`, `IsMaxAvgSubmatrixVecPair`, `maxAvgSubmatrix_eq_sSup_submatrixUnitSphere` | `Defs.lean` |
| Theorem 2 & Theorem 5 | `ProbabilityTheory.slepian_integral_sup'_ge`, `ProbabilityTheory.slepian_integral_inf'_le`, `ProbabilityTheory.slepian_integral_sup'_comp_ge`, `ProbabilityTheory.slepian_integral_inf'_comp_le`, `ProbabilityTheory.slepian_integral_exp_mul_sup'_ge` | `GordonComparison.lean` |
| Theorem 1 (Eqs. (7)–(8)) & Remark 1 | `plainRandomDual`, `expectedMaxAvgSubmatrix_le_expectedPlainRandomDual`, `integral_maxAvgSubmatrix_le_integral_plainRandomDual`, `limsup_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtBound`, `tendsto_measureReal_abs_sqrt_mul_plainRandomDual_sub_plainRdtBound`, `tendsto_measureReal_sqrt_mul_maxAvgSubmatrix_ge_plainRdtBound_add`, `plain_rdt_proportional_chain` | `Defs.lean`, `GaussianComparison.lean`, `PlainDualLimit.lean`, `MainTheorems.lean` |
| Section 3.3 (Eqs. (15)–(29)) & Theorem 3 (Eq. (30)) | `plainRandomDual_neg_eq_sInf_add`, `plainDualIntegral`, `plainDualOmega`, `plainOptNu₁`, `plainOptNu₂`, `plainRdtBound`, `mul_sInf_range_plainDualOmega`, `tendsto_sqrt_mul_expectedPlainRandomDual`, `tendsto_sqrt_mul_integral_plainRandomDual`, `plain_rdt_proportional_chain` | `Defs.lean`, `PlainCalculus.lean`, `PlainDualLimit.lean`, `MainTheorems.lean` |
| Corollary 1 (Eq. (34)) | `plainRdtSquareBound`, `plainRdtBound_one_self`, `tendsto_sqrt_mul_integral_plainRandomDual_square`, `limsup_sqrt_mul_integral_maxAvgSubmatrix_le_plainRdtSquareBound` | `PlainCalculus.lean`, `MainTheorems.lean` |
| Corollary 2 (Eq. (35)) | `plainRdtSquareBound_lt_two_mul_sqrt`, `tendsto_erfInv_one_sub_two_mul_div_sqrt_log_atZero`, `tendsto_plainRdtSquareBound_div_atZero`, `limsup_sqrt_mul_integral_maxAvgSubmatrix_lt_two_mul_sqrt_plain` | `PlainCalculus.lean`, `MainTheorems.lean` |
| Theorem 4 (Eqs. (40)–(41)) | `liftedRandomDualObj`, `liftedRandomDual`, `expectedMaxAvgSubmatrix_le_liftedRandomDual`, `liftedRandomDual_le_expectedPlainRandomDual`, `integral_maxAvgSubmatrix_le_liftedRandomDual`, `liftedRandomDual_le_integral_plainRandomDual` | `Defs.lean`, `GaussianComparison.lean` |
| Section 4.1 (Eqs. (49)–(55)) & Theorem 6 (Eqs. (56)–(57)) | `liftedDualIntegral`, `liftedDualObjective`, `liftedRdtBound`, `liftedRdtBound_le_plainRdtBound`, `integral_exp_mul_submatrixMaxLinear_le`, `tilted_binomial_le_log_integral_exp_submatrixMaxLinear`, `tendsto_sqrt_mul_liftedRandomDual`, `limsup_sqrt_mul_integral_maxAvgSubmatrix_le_liftedRdtBound`, `lifted_rdt_proportional_chain` | `LiftedCalculus.lean`, `LiftedDualLimit.lean`, `MainTheorems.lean` |
| Corollary 3 (Eqs. (58)–(61)) | `liftedSquareObjective`, `liftedRdtSquareBound`, `liftedRdtBound_one_self`, `IsLiftedStationaryPt`, `liftedSquareCoeffB`, `liftedSquareOptC₃`, `stationary_and_liftedRdtSquareBound_eq_of_isMinOn`, `exists_isMinOn_liftedSquareObjective_of_lt_plain`, `tendsto_sqrt_mul_liftedRandomDual_square`, `lifted_square_stationary_chain_of_lt_plain` | `LiftedCalculus.lean`, `LiftedAsymptotics.lean`, `MainTheorems.lean` |
| Corollary 4, $\sqrt{2}$ small-$\beta$ lifting ratio, & sublinear scaling identities (Section 4.1) | `tendsto_liftedRdtSquareBound_div_atZero`, `tendsto_plainRdtSquareBound_div_liftedRdtSquareBound_atZero`, `eventually_liftedRdtSquareBound_lt_plainRdtSquareBound_atZero`, `liftedSublinearScaling_eq`, `tendsto_liftedSublinearScaling_div_of_tendsto_log_div`, `tendsto_liftedSublinearScaling_div_const`, `strict_lifting_gaussian_ensemble_witness_one_div_100` | `LiftedAsymptotics.lean`, `MainTheorems.lean` |
