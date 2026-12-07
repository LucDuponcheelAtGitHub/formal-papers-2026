# A Simpler Proof of the Matrix Spencer Theorem (`arXiv:2609.16100`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikhil Bansal and Yunbum Kook, *A Simpler Proof of the Matrix Spencer Theorem* (`arXiv:2609.16100`).

## Formalization Notes

Source inspected: Nikhil Bansal and Yunbum Kook, *A Simpler Proof of the Matrix Spencer Theorem*, `arXiv:2609.16100` (`main.tex`).

- **Appendix A, Lemma A.1 (`lem:matrix-poincare`)**: In the paper, Lemma A.1 is cited from Akbas--Sra (2026, Lemma 2.3) for arbitrary nonempty open convex domains $\Omega \subseteq \mathbb{R}^n$ and integrable $C^1$ functions $f : \Omega \to \mathbb{R}^d$. In this formalization, `PaperLib.ProbabilityTheory.corderoErausquin_matrixPoincare` proves Cordero-Erausquin's $\mathbb{R}^n$ matrix-weighted Poincaré inequality unconditionally under standard Lean axioms, and `regularized_poincare_tiltedMeasure` establishes the $\kappa = 1/2$ barrier-domain matrix-weighted Poincaré inequality directly for `tiltedMeasure` and polynomially bounded $C^1$ functions via global smooth convex-barrier regularization and dominated convergence. Downstream results (Lemma 2.2 `moment_bounds` and Theorem 1.1 `matrix_spencer` / `matrix_spencer_explicit`) are unaffected.
- **Section 2, footnote 2 (Giannopoulos's partial coloring lemma)**: `giannopoulos_partial_coloring` produces a partial coloring $x \in \{-1, 0, 1\}^n$ with at least $n/4$ nonzeros in the dilate $10 K$ rather than $K$ (proved unconditionally from Marton's Hamming-diameter bound and Gaussian density shifts). This constant factor $10$ is absorbed into the unspecified constant $L$ in `partial_coloring_matrix_spencer` (giving $360 d^{1/3} n^{1/6}$) and into the universal constant $C = 8640$ in Theorem 1.1 (`matrix_spencer_explicit` / `matrix_spencer`).

## Source & Attribution

- **Title**: *A simpler proof of the Matrix Spencer Theorem*
- **Author(s)**: Nikhil Bansal, Yunbum Kook
- **Copyright**: Copyright © 2026 Nikhil Bansal, Yunbum Kook (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.16100 (`arXiv:2609.16100v1`); arXiv math.CO, cs.DM, math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2609_16100/GaussianVolume.lean`: Giannopoulos's partial coloring lemma (`giannopoulos_partial_coloring`) via Gaussian density shifts and Marton's Hamming-diameter bound.
- `Papers/arxiv_2609_16100/Parameters.lean`: partial-coloring constant `spencerL = 36`, radius `partialRadius`, dimensionless scale `etaParam`, barrier weights `bParam` and `alphaParam`, parameter inequalities, and `neg_logPartitionF_deriv_bound`.
- `Papers/arxiv_2609_16100/Barrier.lean`: rescaled symmetric matrix `rescaledMatrix`, spectral contraction bounds (`posDef_one_sub_of_norm_lt_one`, `posSemidef_one_sub_sq_of_norm_le_one`, `inv_one_sub_sq_eq_half_add`), and the modified logarithmic barrier `barrierPotential` with convexity and nonnegativity.
- `Papers/arxiv_2609_16100/SmoothWeight.lean`: globally $C^1$ spectral extension `smoothBarrierWeight`, uniform Fréchet derivative bound (`exists_norm_fderiv_smoothBarrierWeight_le`), and uniform resolvent-weight bound (`norm_smoothBarrierWeight_smul_inv_one_sub_le`).
- `Papers/arxiv_2609_16100/Interpolation.lean`: partition function `partitionZ`, log-partition function `logPartitionF`, tilted probability measure `tiltedMeasure`, symmetry (`tiltedMeasure_even`), and `hasDerivAt_neg_logPartitionF` (`-F'(t)`).
- `Papers/arxiv_2609_16100/TiltedDensity.lean`: open convex barrier domain `barrierDomain`, $C^\infty$ resolvent `barrierResolvent`, normalized density `tiltedDensity`, set-integral equivalence, and expected resolvent `resolventExpectation`.
- `Papers/arxiv_2609_16100/Curvature.lean`: block partial-trace inequality (`lin_block_partialTrace_posSemidef`), resolvent curvature blocks (`barrierResolvent_matrixCurvatureBlock`), and Bakry--Émery curvature bound (`barrier_matrixCurvature_ge`: $\mathcal{K}_M \succeq \frac{1}{2}(I_n \otimes M)$ on $\Omega_t$).
- `Papers/arxiv_2609_16100/ResolventIdentity.lean`: pointwise and expected resolvent identities (`integral_rescaled_mul_resolvent_mul_rescaled_eq`, `integral_sq_le_integral_rescaled_mul_resolvent_mul_rescaled`), spectral bounds and continuity of $S_t$, and quartic Dirichlet-form trace bounds (`quartic_dirichlet_T1_le`, `quartic_dirichlet_T2_le`).
- `Papers/arxiv_2609_16100/AnalyticCutoff.lean`: real-analytic logistic ramp, softplus convex ramp, logistic cutoff, second-derivative Hessian comparisons, and exponential tail decay bounds.
- `Papers/arxiv_2609_16100/SmoothApproximation.lean`: degree-$2N$ Taylor barrier potential `taylorBarrierPotential`, value/Hessian approximation bounds on $\{\|Y\| \le q\}$, exponential-tilt curvature split, and Gaussian polynomial integrability.
- `Papers/arxiv_2609_16100/BarrierParams.lean`: uniform barrier potential upper/lower bounds and existence of cutoff thresholds and Taylor degrees (`exists_taylor_cutoff_params`).
- `Papers/arxiv_2609_16100/SmoothRegularization.lean`: global $C^\infty$ regularized weight `regMatrixWeight`, norm confinement, positive definiteness, Gaussian-tail integrability, and curvature block decomposition.
- `Papers/arxiv_2609_16100/RegCurvatureBlocks.lean`: spectral, trace, and quadratic-form block helpers and normalized curvature block reduction `regNormBlock` for the regularized barrier weight.
- `Papers/arxiv_2609_16100/RegCurvature.lean`: Region 1 and Region 2 curvature estimates yielding the global Bakry--Émery lower bound `regMatrixWeight_matrixCurvature_ge` ($\mathcal{K}_{M_{\mathrm{reg}}} \succeq (\frac{1}{2} - \varepsilon)(I_n \otimes M_{\mathrm{reg}})$).
- `Papers/arxiv_2609_16100/RegularizedPoincare.lean`: three-stage dominated-convergence limit from Cordero-Erausquin's $\mathbb{R}^n$ theorem to `regularized_poincare_tiltedMeasure` on `tiltedMeasure`.
- `Papers/arxiv_2609_16100/MomentBounds.lean`: second and fourth moment bounds proved without extra hypothesis parameters (`second_moment_opNorm_bound`, `second_moment_le_smul_one`, `second_moment_trace_bound`, `fourth_moment_trace_bound`, `moment_bounds`).
- `Papers/arxiv_2609_16100/MainTheorem.lean`: interpolation bound `neg_logPartitionF_deriv_le`, Gaussian volume lower bound `gaussian_volume_lower_bound`, partial coloring `partial_coloring_matrix_spencer`, full Matrix Spencer theorems `matrix_spencer_explicit` (constant $C = 8640$) and `matrix_spencer` (valid for all $d \ge 0$), and the non-commuting $2 \times 2$ Pauli $X, Z$ witness `pauliXZ_noncommuting_witness`.

## Reusable `PaperLib` Modules

- `PaperLib/Probability/Concentration/MatrixBrascampLieb/Defs.lean`: matrix-weighted total mass, mean, variance, Bakry--Émery curvature tensor, block metric, and variance decomposition.
- `PaperLib/Probability/Concentration/MatrixBrascampLieb/CorderoErausquin.lean`: proved theorem `PaperLib.ProbabilityTheory.corderoErausquin_matrixPoincare` (Cordero-Erausquin 2019, *Adv. Math.* 351, Theorem 4), variance-decomposition corollary, zero-dimensional and constant base cases, 1D standard Gaussian sharpness witness and counterexample, and smooth non-analytic witness.
- `PaperLib/Analysis/Matrix/SpectralFunction.lean`, `PaperLib/Analysis/Matrix/LogDet.lean`, `PaperLib/Combinatorics/Discrepancy/MartonTransport.lean`: upstream reusable spectral calculus, log-determinant derivatives, and Marton transport inequality used by the proofs.
