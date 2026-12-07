# Non-Monotone Response Modules and Cascades from the EML Operator for Reduced Models of Biological Dynamics (`arXiv:2605.02972`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from Amir Erez, *Non-Monotone Response Modules and Cascades from the EML Operator for Reduced Models of Biological Dynamics* (`arXiv:2605.02972`, dated `2026-05-03`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All mathematical statements formalized from `main.tex` (`arXiv:2605.02972`, dated `2026-05-03`) are reproduced faithfully without mathematical discrepancy; routine positivity and regularity side conditions (such as `0 < R` or `0 < c + x` for real-power logarithms, `0 < τ` for relaxation time constants, and `0 < s.re` or `1 + s * τ ≠ 0` and integrability for unilateral Laplace transforms) are stated explicitly in the Lean signatures.

## Source & Attribution

- **Title**: *Non-Monotone Response Modules and Cascades from the EML Operator for Reduced Models of Biological Dynamics*
- **Author(s)**: Amir Erez
- **Copyright**: Copyright © 2026 Amir Erez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.02972 (`arXiv:2605.02972v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Deductive vs. numerical scope**: The source manuscript combines analytical derivations with nonlinear least-squares fits to experimental data (LaCroix *et al.*, Nanda *et al.*) and discrete numerical ODE simulations with Gaussian noise (Sections 2.2--2.4 and Appendices C, F, and G). Those empirical data-fitting runs and stochastic simulations lie outside deductive theorem proving, whereas every mathematical definition, grammar enumeration, scoring/information-criterion objective, analytical lemma, ODE well-posedness and comparison theorem, enclosure bound, and Laplace linear-response derivation is formalized directly.

## Section-to-Module Mapping

| Source Section / Appendix | Content | Lean Module |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1)--(2); App. A | EML operator, one-gate module $M_1(R)$, centered gate $G_{a,b,c}(x)$, optimal inputs, derivatives, strict concavity, Hill static response $H(R)$, depth-one overshoot asymmetry | [`EMLModule.lean`](Papers/arxiv_2605_02972/EMLModule.lean) |
| Sec. 2.1--2.3, Eqs. (6)--(11), Figs. 1--3; App. C (Tables S1--S3), App. F (Eqs. (S23)--(S26)) | Restricted EML and Hill AST grammars, canonicalization up to sum commutativity, exact counts (`11` at depth $\le 2$, `12` at depth $\le 3$, $\le 5$ nodes), Hill monotonicity theorem, parameter counts, floored SEM $\tilde\sigma_i$, validation score $\mathcal S(E)$, AIC/BIC ordering, LaCroix and Nanda fitted-parameter positivity | [`SymbolicGrammar.lean`](Papers/arxiv_2605_02972/SymbolicGrammar.lean) |
| Sec. 2, 2.1--2.2, 2.5, Eqs. (3)--(5), (12)--(17), (20)--(24); App. B, D | First-order relaxation ODE existence, uniqueness, integrating-factor convolution, non-overshoot under monotone drives, depth-one Hill vs. EML ODE overshoot, LaCroix linker occupancy $\Phi_N(S)$ ($N=1,2,4$), unimodality for $N \ge 2$, linker and EML-ODE embeddings, sequential and coupled `EuclideanSpace ℝ (Fin K)` EML cascades | [`RelaxationCascade.lean`](Papers/arxiv_2605_02972/RelaxationCascade.lean) |
| Sec. 2.4, Eqs. (18)--(19), Fig. 4; App. G (Eqs. (S27)--(S38), Table S4) | 50-state two-branch activation-adaptation delay-chain ODE, global existence/uniqueness, forward invariance of $[0, 1]^{50}$, ground-truth Hill readout bounds, deterministic reservoir schedule $(a_k, b_k, c_k, \tau_k)$, hyperparameter grid, layerwise enclosure invariants for $1 \le k \le 10$ | [`ToyNetwork.lean`](Papers/arxiv_2605_02972/ToyNetwork.lean) |
| Sec. 2.4--2.5, Eqs. (25)--(26); App. E (Eqs. (S15)--(S22)), App. G | Working-point cascade gain, centering derivative invariance, Taylor linearization remainders, unilateral complex/real Laplace IBP, transfer function $H_K(s) = \prod_{k=1}^K g_k / (1 + s \tau_k)$, global reservoir enclosure on $[0, \infty)$ for $K \le 10$, and the $K = 6$ benchmark witness | [`LinearResponse.lean`](Papers/arxiv_2605_02972/LinearResponse.lean) |
| Top-level re-export | Umbrella module importing all five submodules | [`../arxiv-2605.02972.lean`](Papers/arxiv_2605_02972/) |

## Verification

Verified on `Papers.arxiv_2605_02972` via `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`.
