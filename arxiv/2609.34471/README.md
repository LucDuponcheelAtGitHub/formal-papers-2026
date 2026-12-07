# Three Standard Deviations Suffice While One Does Not (`arXiv:2609.34471v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victor Reis and Zhao Song, *Three Standard Deviations Suffice While One
Does Not* (`arXiv:2609.34471v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no additional axioms or external megatheorems.

## Source & Attribution

- **Title**: *Three Standard Deviations Suffice While One Does Not*
- **Author(s)**: Victor Reis, Zhao Song
- **Copyright**: Copyright © 2026 Victor Reis, Zhao Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.34471 (`arXiv:2609.34471v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, claims, and theorems in `arXiv:2609.34471v1` are formalized
inside `namespace Papers.arxiv_2609_34471` under standard Lean axioms:

1. **Introduction & Extremal Ratios (Section 1 — `Defs.lean`)**:
   - Matrix $\ell_\infty$ discrepancy $\mathrm{disc}(A) = \min_{x \in \{-1,1\}^n} \|Ax\|_\infty$
     (`matrixDisc`), cube matrices `IsCubeMatrix`, and extremal ratios $D_n^\pm$
     (`maxSignDiscRatio`) and $D_n$ (`maxCubeDiscRatio`), together with compactness/attainment and
     Spencer's bound $D_n \le 6$ (`maxCubeDiscRatio_le_six`).
   - Olson–Spencer Parseval lower bound $\mathrm{disc}(H) \ge \sqrt{n}$ for Hadamard matrices
     (`sqrt_le_matrixDisc_of_isHadamard`), exact discrepancy $\mathrm{disc}(H_{2^{2k}}) = 2^k$ for
     even-exponent Sylvester matrices (`matrixDisc_sylvesterMatrix_two_mul`),
     $\mathrm{disc}(H_2) = 2$ and $D_2^\pm \ge \sqrt{2}$ (`sqrt_two_le_maxSignDiscRatio_two`), and
     $\mathrm{disc}(\widetilde{H}_{2^3}) = 5$ yielding $D_8 \ge 5 / \sqrt{8} > 1.76$
     (`matrixDisc_modifiedSylvesterEight`, `one_point_seven_six_lt_maxCubeDiscRatio_eight`).

2. **Lower Bound: Randomized Hadamard Column Replacement (Section 2, Appendices A–B —
   `BinomialTails.lean`, `TalagrandCube.lean`, `LowerBound.lean`)**:
   - **Lemma 2.1**: Talagrand's hypercube Euclidean-distance
     concentration inequality $\mathbb{E}[\exp(\mathrm{dist}(\varepsilon, K)^2 / 16)] \le
     1 / \mathbb{P}[\varepsilon \in K]$ (`talagrand_euclidDistSet_exp_le`).
   - **Lemma 2.2 & Appendix A**: Gautschi's
     central binomial inequality (`gautschi_centralBinom`), first absolute moment
     $\mathbb{E}[|S_k|] \le 0.8\sqrt{k}$ (`rademacherSum_abs_expectation_le`), Hoeffding's MGF
     bound (`rademacherSum_mgf_le`), exact binomial lower-tail bound
     (`rademacherSum_lower_tail_le`), and shifted/scaled tail bound at $\delta = 2^{-22}$
     (`rademacherSum_scaled_tail_le`).
   - **Lemma 2.3 & Appendix B**: Tail bounds $2^{-n} 2^{n/320}$ and
     $2^{-3n}$ (under $\|z\|_1 \le 0.99 n^{3/2}$) for adding i.i.d. $S_{\delta n}$ noise to a
     vector $z \in \mathbb{R}^n$ with $\|z\|_2^2 = (1 - \delta) n^2$ (`noise_infNorm_tail_le`,
     `noise_infNorm_tail_le_of_l1_le`, `binomNoiseVec_infNorm_tail_le`,
     `binomNoiseVec_infNorm_tail_le_of_l1_le`).
   - **Section 2.2 Claim & Theorem 1.1**: Concentration of $\|H\varepsilon\|_1$
     via Talagrand's inequality (`unchangedCols_l1_tail_lt`) and high-probability discrepancy bound
     $\mathbb{P}[\mathrm{disc}(A) > (1 + \delta)\sqrt{n}] \ge 1 - 2^{-n / 20000}$ when replacing
     $\delta n$ columns of an order-$n$ Hadamard matrix ($n \ge 2^{50}$ a power of two,
     $\delta = 2^{-22}$) by independent random signs (`prob_matrixDisc_replaceCols_gt`), proving
     Bandeira's conjecture $\limsup_{n \to \infty} D_n^\pm > 1.0000002$
     (`limsup_maxSignDiscRatio_gt`).

3. **Upper Bound: Reciprocal-Sinh Potential Minimization (Section 3, Appendix C —
   `ScalarPotential.lean`, `PotentialGeometry.lean`, `UpperBound.lean`)**:
   - **Lemma 3.2**: Nearest-sign rounding bound
     $\|Ax\|_\infty \le \|Az\|_\infty + R(z)$ where $R(z) = n - \|z\|_2^2$
     (`norm_mulVec_nearestSignRound_le`).
   - **Lemma 3.3 & Appendix C**: Positivity, monotonicity, convexity,
     threshold value $\phi(\sqrt{3\mathrm{arsinh}(10)}) = 1/2$, capped second-derivative
     inequality $\min\{\phi''(t), \theta\} \le \frac{3}{4}\psi(t) + \frac{1}{4}\theta\phi(t)$
     (`min_deriv2_phi_le`), and scale monotonicity (`strictMonoOn_inv_mul_phi_div_sqrt`).
   - **Lemma 3.4**: Capped trace subspace dimension bound
     (`dim_subspace_le_capped_sum`).
   - **Lemma 3.5**: Directional second-derivative identity along
     $v \perp z$ (`second_deriv_smoothPotential`).
   - **Proposition 3.6 & Theorems 1.2 / 3.1**: Lower
     semicontinuity and attainment of $\Phi$ on $\mathcal{K}$, boundary residual $R(z) = 4$ at
     every minimizer (`residualSq_eq_four_of_isMinOn`), existence of $x \in \{-1, 1\}^n$ with
     $\|Ax\|_\infty \le \sqrt{3n\mathrm{arsinh}(10d/n)} + 4$ (`exists_signVector_norm_mulVec_le`),
     and $D_n \le \sqrt{3\mathrm{arsinh}(10)} + 4/\sqrt{n} < 3$ for all $n \ge 10^8$
     (`maxCubeDiscRatio_le_arsinh`, `maxCubeDiscRatio_lt_three`).

Conceptual Algorithm 1 and illustrative plot Figure 1 are captured mathematically by `nearestSignRound`, `potentialPhi`,
`exists_isMinOn_potentialPhi`, `phi_threshold_eq_half`, and `exists_signVector_norm_mulVec_le`.

## Module Structure

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2609_34471.lean` | Top-level umbrella module |
| `Papers/arxiv_2609_34471/Defs.lean` | Core discrepancy definitions, column replacement, Euclidean set distance, Hadamard & Sylvester bounds |
| `Papers/arxiv_2609_34471/ScalarPotential.lean` | Scalar barrier $\phi$, $\psi$, threshold $c$, and Lemma 3.3 / Appendix C inequalities |
| `Papers/arxiv_2609_34471/BinomialTails.lean` | Rademacher sums, Gautschi's inequality, and Lemma 2.2 / Appendix A binomial tail bounds |
| `Papers/arxiv_2609_34471/TalagrandCube.lean` | Talagrand's hypercube Euclidean-distance concentration inequality (Lemma 2.1) |
| `Papers/arxiv_2609_34471/PotentialGeometry.lean` | Nearest-sign rounding (Lemma 3.2), capped trace bound (Lemma 3.4), and Hessian formula (Lemma 3.5) |
| `Papers/arxiv_2609_34471/LowerBound.lean` | Binomial-noise vector tail bounds (Lemma 2.3 / Appendix B), Hadamard $\ell_1$ claim, and Theorem 1.1 |
| `Papers/arxiv_2609_34471/UpperBound.lean` | Extended potential $\Phi$, Proposition 3.6, and Theorems 1.2 / 3.1 ($D_n < 3$ for $n \ge 10^8$) |
| `## Formalization Notes` | Formalization notes log (`None.`) |
