# Beyond Quadratic Loss: The Stability Phase Diagram of Adam (`arXiv:2609.18314v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of *Beyond Quadratic Loss: The Stability Phase
Diagram of Adam* (`arXiv:2609.18314v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_18314`.

## Source & Attribution

- **Title**: *Beyond Quadratic Loss: The Stability Phase Diagram of Adam*
- **Author(s)**: Gaoxiang Tang, Huanran Chen, Ziming Liu
- **Copyright**: Copyright © 2026 Gaoxiang Tang, Huanran Chen, Ziming Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18314 (`arXiv:2609.18314v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2609.18314v2`.
- **Mathematical scope**: Covers all formalizable definitions, lemmas, corollaries, theorems, and appendix proofs in the compiled preprint:
  1. **Frozen local Adam stability and 1D specialization** (`lem:adam-local-stability`, `proof:adam-local-stability`, `cor:adam-stability-1d`): gradient-descent and heavy-ball momentum elimination on `Optimization.heavyBallCompanion`, Jury stability criterion, similarity of $D_t H_t$ to the symmetric matrix $D_t^{1/2} H_t D_t^{1/2}$ with real spectrum, spectral and trajectory instability/stability of frozen linearized Adam, and the 1D threshold comparison between $\eta_{\mathrm{eff}, t}$ and $\eta_{\mathrm{crit}, t}$.
  2. **Superquadratic power-law right phase boundary** (`thm:right-boundary`, `lem:second-moment-self-decay`, `proof:right-boundary`, Eq. (184)): everywhere calculus of $L(x) = k |x|^n$ for real $n > 2$, exact rescaled second-moment self-decay $V_t = \beta_2^{-t} v_t \to V_\infty > 0$ with $O(q^{2t})$ geometric remainder bounds, momentum-eliminated rescaled recurrence, nonzero fixed points $y_*$ with universal stability ratio $S_* < (\ln 2) / 6 < 1$, Jury stability iff $b = \beta_1 \beta_2^{-n/[2(n-2)]} < 1$ with unit-circle bifurcation at $b = 1$, Stein quadratic Lyapunov contraction transfer (`Matrix.steinSeries`), self-consistent late-training basin attraction, universal trajectory existence, and small-$\delta$ expansion $\gamma_R(\delta, n) = \frac{2(n-2)}{n}\delta + O(\delta^2)$.
  3. **Entropic Hessian collapse** (`lem:hessian-collapse`, `proof:hessian-collapse`): multinomial covariance $C(p) = \mathrm{diag}(p) - p p^\top$ positive semidefiniteness, trace, and operator-norm bound $\|C(p)\|_2 \le 2(1 - p_c)$, exact simplex $\ell^1$ identity $\|p - e_c\|_1 = 2(1 - p_c)$, generalized Gauss--Newton Hessian decomposition on `Optimization.hessianMatrix`, empirical cross-entropy and coordinate-wise binary cross-entropy (`Real.sigmoid`) Hessian collapse $\|\nabla_\theta^2 L(\theta_t)\|_2 \to 0$, and imperfect-confidence sharpness witnesses.
  4. **Core--wall landscape, confident cross-entropy slice, and quadratic-core scale** (`def:core-wall-landscape`, `def:confident-ce-slice`, `thm:quadratic-core-scale`, `proof:quadratic-core-scale`, Eqs. (275) & (818)): directional excess-loss slices, effective log--log exponent $n_{\mathrm{eff}}$, least positive core--wall threshold crossing at $n_{\mathrm{eff}} = 2.5$, exact versus linearized confident cross-entropy margin slices with quadratic tangent error bounds and log--log weighted-slope identity $\frac{\mathrm{d}\log L_{\mathrm{conf}}}{\mathrm{d}\log |s|} = s \langle a \rangle_s$, and Gaussian moment-generating-function (`ProbabilityTheory.mgf` / `ProbabilityTheory.gaussianReal`) derivation of $n_{\mathrm{eff}}(u) = \frac{u^2 e^{u^2/2}}{e^{u^2/2} - 1} = 2 + \frac{u^2}{2} + O(u^4)$ and the $s_{\mathrm{core}} = O(1/\sigma_a)$ scale ($u_{\mathrm{core}} \in (0.963, 0.965)$ at $n_{\mathrm{eff}} = 2.5$).
- **Empirical material**: Neural-network hyperparameter grid scans, Welch period-detection heuristics, and the empirical left-boundary curve $C_L \simeq 12(n-2)/(3n-4)$ (explicitly noted as an open analytical problem in the paper) are experimental content rather than theorem statements.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_18314/LocalStability.lean` | `lem:adam-local-stability` & `proof:adam-local-stability`: heavy-ball companion elimination, Jury criterion, symmetric similarity of $D_t H_t$, and frozen Adam spectral instability/stability |
| `Papers/arxiv_2609_18314/OneDimStability.lean` | `cor:adam-stability-1d`: 1D `etaEff` and `etaCrit` definitions, threshold equivalences, and 1D Adam instability/stability |
| `Papers/arxiv_2609_18314/SecondMomentSelfDecay.lean` | `lem:second-moment-self-decay`: rescaled scale $q = \beta_2^{1/[2(n-2)]}$, monotone convergence $V_t \to V_\infty > 0$, and $O(q^{2t})$ asymptotic rates |
| `Papers/arxiv_2609_18314/PowerLawLoss.lean` | Calculus of `powerLawLoss` ($L(x) = k|x|^n$) on all of $\mathbb{R}$ and exact bridge `powerLawStabilityRatio = etaEff / etaCrit` |
| `Papers/arxiv_2609_18314/RescaledDynamics.lean` | `proof:right-boundary` (part 1): momentum elimination, rescaled recurrence, fixed points $y_*$, universal $S_* < (\ln 2)/6 < 1$, and Jury bifurcation at $b = 1$ |
| `Papers/arxiv_2609_18314/RightBoundary.lean` | `thm:right-boundary` & `proof:right-boundary` (part 2): Stein Lyapunov norm contraction, local fixed-point attraction, spike cessation, and $\gamma_R(\delta, n)$ Taylor expansion |
| `Papers/arxiv_2609_18314/RightBoundaryBasin.lean` | Self-consistent late-training basin attraction (proving global boundedness of $x_t / q^t$ from local entry) and universal convergent trajectory existence for all $n > 2$ |
| `Papers/arxiv_2609_18314/HessianCollapse.lean` | `lem:hessian-collapse` & `proof:hessian-collapse` (part 1): multinomial covariance PSD/trace/norm bounds, $\ell^1$ target distance, and GGN Hessian decomposition |
| `Papers/arxiv_2609_18314/EntropicHessianCollapse.lean` | `lem:hessian-collapse` & `proof:hessian-collapse` (part 2): empirical multiclass and binary cross-entropy Hessian collapse and sharpness witnesses |
| `Papers/arxiv_2609_18314/CoreWallSlice.lean` | `def:core-wall-landscape`, `def:confident-ce-slice`, `thm:quadratic-core-scale`, `proof:quadratic-core-scale`: core--wall slices, first $2.5$-crossing, confident CE exponential sums, and Gaussian MGF $O(1/\sigma_a)$ core scale |
| `Papers/arxiv_2609_18314.lean` | Top-level umbrella module exporting `Papers.arxiv_2609_18314` |
