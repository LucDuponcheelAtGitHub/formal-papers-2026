# Formalization of `arXiv:2602.12713`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Gérard Letac, Mauro Piccioni, and Jacek Wesołowski,
> *GIG random matrices and a Yang-Baxter extension of the Matsumoto-Yor property*,
> `arXiv:2602.12713v1` (2026).

All formalized definitions, lemmas, and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders.

## Source & Attribution

- **Title**: *GIG random matrices and a Yang-Baxter extension of the Matsumoto-Yor property*
- **Author(s)**: Gérard Letac, Mauro Piccioni, Jacek Wesołowski
- **Copyright**: Copyright © 2026 Gérard Letac, Mauro Piccioni, Jacek Wesołowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.12713v1 (`arXiv:2602.12713v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Canonical Carriers

- **Shared infrastructure**:
  - `PaperLib/Probability/Distributions/MatrixVariateGIG.lean` — defines `ProbabilityTheory.mgigKernel`, `ProbabilityTheory.mgigNormConst`, `ProbabilityTheory.mgigPDFReal`, `ProbabilityTheory.mgigPDF`, and `ProbabilityTheory.mgigMeasure` on `selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)` against `TauCeti.symmetricLebesgue r`, together with integrability, probability normalization, inversion duality (`map_symmetricInv_mgigMeasure`), and the `r = 1` specialization (`map_symmetricFinOneEquiv_mgigMeasure`).
  - Reuses `PaperLib.Probability.Distributions.GeneralizedInverseGaussian` for the univariate GIG family and `TauCeti` symmetric-matrix Lebesgue measure, congruence, inversion, and multivariate gamma integral primitives.
- **Mathematical repairs documented in [Formalization Notes](#formalization-notes)**:
  1. **Theorem 1.2 (`chara_mgig`)**: the preprint prose omits the independence hypothesis on `(U, V)`, which is added explicitly (`IndepFun U V P`) and shown necessary by `chara_without_UV_indep_counterexample`.
  2. **Theorem 2.1 (`charac_mgig`)**: the preprint states `α, β ≥ 0` distinct, whereas `α = 0` or `β = 0` places `0 • a` or `0 • b` outside `posDefCone r` (yielding Wishart / inverse-Wishart laws rather than matrix GIG laws on `posDefCone r`). Both `charac_mgig` and `chara_mgig` use the sharp hypothesis `0 < α`, `0 < β`, `α ≠ β`, and `charac_zero_beta_counterexample` constructs the `(α, β) = (1, 0)` counterexample.

## Module Map

| Module | Paper Section / Contents |
| --- | --- |
| `Papers/arxiv_2602_12713.lean` | Public umbrella re-exporting all formalization leaves |
| `Papers/arxiv_2602_12713/Defs.lean` | Symmetric cone `posDefCone r`, maps `phiMap`, `psiMap`, `symPhi`, `symPsi`, cone invariance, involutions, determinants, and trace conservation |
| `Papers/arxiv_2602_12713/YangBaxter.lean` | Theorem 1.3 (`phiMap_yangBaxter`, `symPhi_yangBaxter`) and Appendix algebraic proof |
| `Papers/arxiv_2602_12713/JacobianAndDirect.lean` | `C^2` Jacobians, Theorem 1.1 (`direc_mgig`), equivalence `chara_iff_charac`, and functional equations (2.5), (2.6), (2.7), and (1.6) |
| `Papers/arxiv_2602_12713/UnivariateGIG.lean` | Section 2.2 `C^2` univariate GIG characterization on `(0, ∞)` |
| `Papers/arxiv_2602_12713/DensityMarginal.lean` | Marginal `C^2` positive density extraction (`exists_smooth_pos_densities_UV`), `posDef_of_integrableOn_mgigForm`, and `eq_mgigMeasure_of_density_eq` |
| `Papers/arxiv_2602_12713/RadialTilting.lean` | Section 2.2 ray Fubini and exponential tilting (`radial_gig_log_density_decomposition`) |
| `Papers/arxiv_2602_12713/MatrixFunctionalEq/ScalingAndSeparation.lean` | Sections 2.3–2.4 scaling laws and variable separation (Eqs. (2.15)–(2.21) and (2.27)–(2.30)) |
| `Papers/arxiv_2602_12713/MatrixFunctionalEq/MatrixDerivatives.lean` | Section 2.5 matrix Fréchet derivatives, symmetric gradients `symGrad`, and `symPsi` chain rules |
| `Papers/arxiv_2602_12713/MatrixFunctionalEq/IdentifyAB.lean` | Sections 2.6–2.7 identification of `a(w) = tr(A w)` and `b(w) = tr(B w)` |
| `Papers/arxiv_2602_12713/MatrixFunctionalEq/LyapunovAndLambda.lean` | Section 2.8 Lyapunov PDE solver and identification of constant `$l(w) = \tilde{\lambda}$` |
| `Papers/arxiv_2602_12713/MatrixFunctionalEq/IdentifyCAndSolve.lean` | Section 2.9 identification of `c_W` (`identify_c_of_functional_eq`) and full solver `solve_matrix_gig_functional_eqs` |
| `Papers/arxiv_2602_12713/Characterization.lean` | Remark 2.2 / Eq. (2.4) (`symPsi_partial_fractions`), Theorem 2.1 (`charac_mgig`), and Theorem 1.2 (`chara_mgig`) |
| `Papers/arxiv_2602_12713/WitnessesAndErrata.lean` | `2 × 2` joint non-vacuity witness (`mgig_characterization_and_yb_joint_witness`) and counterexamples `chara_without_UV_indep_counterexample`, `charac_zero_beta_counterexample` |

## Theorem Correspondence

| Paper Item | Lean Declaration | Notes |
| --- | --- | --- |
| Theorem 1.1 | `Papers.arxiv_2602_12713.direc_mgig` | Direct MGIG preservation under `symPhi` |
| Theorem 1.2 | `Papers.arxiv_2602_12713.chara_mgig` | Requires `IndepFun U V P` and `0 < α, 0 < β` |
| Theorem 1.3 | `Papers.arxiv_2602_12713.phiMap_yangBaxter`, `Papers.arxiv_2602_12713.symPhi_yangBaxter` | Parametric Yang-Baxter identity on `posDefCone r` |
| Theorem 2.1 | `Papers.arxiv_2602_12713.charac_mgig` | Requires `0 < α, 0 < β` distinct |
| Remark 2.2 / Eq. (2.4) | `Papers.arxiv_2602_12713.symPsi_partial_fractions`, `Papers.arxiv_2602_12713.symPsi_mem_posDefCone` | Partial fractions and symmetry/positivity on `posDefCone r` |

## Formalization Notes

Mathematical errata observed during formalization of Gérard Letac, Mauro Piccioni, and Jacek Wesołowski, *GIG random matrices and a Yang-Baxter extension of the Matsumoto-Yor property* (`arXiv:2602.12713v1`, `MGIG222.tex`):

1. **Omitted independence hypothesis in Theorem 1.2 (`MGIG222.tex`, lines 185–192)**:
   - **Compiled statement**: Theorem 1.2 asks for `X` and `Y` to be independent $\Omega_+$-valued random matrices with strictly positive $C^2$ densities on $\Omega_+$ and sets $(U, V) = \phi^{(\alpha, \beta)}(X, Y)$ for $\alpha \neq \beta$, without stating that `U` and `V` are assumed independent (the preceding paragraph describes "the independence property from Theorem 1.1", and the equivalent Theorem 2.1 states "If $U$ and $V$ are independent"). Also $\alpha, \beta > 0$ is needed for the characterization (matching item 2 below).
   - **Counterexample (`Papers.arxiv_2602_12713.chara_without_UV_indep_counterexample`)**: in dimension `r = 2` with `α = 1`, `β = 2`, take `X` and `Y` i.i.d. on `posDefCone 2` with smooth strictly positive density proportional to $(\det x)^{-3/2} \exp(-(\mathrm{tr}\,x)^2 - \mathrm{tr}\,x - \mathrm{tr}(x^{-1}))$. All literal hypotheses of Theorem 1.2 hold, yet `P.map X ≠ mgigMeasure lam (1 • a) b` for all `lam ∈ ℝ` and all `a, b ∈ posDefCone 2`.
   - **Repair**: explicitly include `ProbabilityTheory.IndepFun U V P` (together with `0 < α` and `0 < β`), formalized in `Papers.arxiv_2602_12713.chara_mgig`.

2. **Boundary values `α = 0` or `β = 0` in Theorem 2.1 (`MGIG222.tex`, lines 229–247, line 230)**:
   - **Compiled statement**: Theorem 2.1 assumes "Let $\alpha, \beta \ge 0$ be two distinct numbers" and concludes that there exist $\lambda \in \mathbb{R}$ and $a, b \in \Omega_+$ such that $X \sim \mathrm{MGIG}(\lambda, \alpha a, b)$, $Y \sim \mathrm{MGIG}(-\lambda, a, \beta b)$, $U \sim \mathrm{MGIG}(\lambda, \alpha b, a)$, and $V \sim \mathrm{MGIG}(-\lambda, b, \beta a)$.
   - **Mathematical issue**: When `β = 0` (the matrix Matsumoto–Yor case Eq. (1.3), line 132) or `α = 0`, the matrix parameters `β b = 0`, `β a = 0` (respectively `α a = 0`, `α b = 0`) lie on the boundary rather than in the open positive-definite cone $\Omega_+$, so the corresponding laws are Wishart / inverse-Wishart rather than $\mathrm{MGIG}$ distributions on $\Omega_+$. Moreover, Remark 2.2 / Eq. (2.4) (line 253) divides by `α`, and the Section 2 proof divides by `β` (lines 466, 492, 571, 578–580, 594, 697, and 701; line 594 also divides $\alpha/\beta$ by `β`).
   - **Counterexample (`Papers.arxiv_2602_12713.charac_zero_beta_counterexample`)**: in dimension `r = 2` with `α = 1` and `β = 0`, let `X ~ mgigMeasure (-2) I I` and `Y ~ Wishart(2, I)` independently (so both have $C^2$ strictly positive densities on `posDefCone 2`). By the matrix Matsumoto–Yor invariance, $(U, V) = \psi^{(1,0)}(X, Y)$ are independent (with the same product law), so every hypothesis of Theorem 2.1 holds as literally stated, yet `0 • b ∉ posDefCone 2`, and `P.map Y ≠ mgigMeasure κ c d` for every `κ ∈ ℝ` and every `c, d ∈ posDefCone 2`.
   - **Repair**: strengthen `α, β ≥ 0` to `0 < α` and `0 < β` (with `α ≠ β`), formalized in `Papers.arxiv_2602_12713.charac_mgig` and `Papers.arxiv_2602_12713.chara_mgig`.
