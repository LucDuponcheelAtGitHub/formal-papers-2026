# A Damped Subspace Splitting Algorithm for Constrained Density Functional Theory (`arXiv:2608.05682`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **A Damped Subspace Splitting Algorithm for Constrained Density Functional Theory** (`arXiv:2608.05682`).

## Source & Attribution

- **Title**: *A Damped Subspace Splitting Algorithm for Constrained Density Functional Theory*
- **Author(s)**: Yuanming Su, Yukuan Hu, Xin Liu, Guanghui Hu
- **Copyright**: Copyright © 2026 Yuanming Su, Yukuan Hu, Xin Liu, Guanghui Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05682v1 (`arXiv:2608.05682v1`, `main.tex`, submitted 2026-08-06, updated 2026-08-07); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms/megatheorems, and zero open-conjecture assumptions. Notably, both intrinsic Riemannian KKT necessity under Riemannian LICQ and the Rayleigh–Stiefel eigengap curvature inequality of Liu–Wen–Zhang (2014, Lemma 3.1) are proved directly from first principles.

- **Formalized mathematical content**: All compiled mathematical definitions, assumptions, constructions, propositions, lemmas, corollaries, remarks, and theorems from `main.tex` (lines 1–1482 up to `\end{document}`), including:
  - Discretized CDFT model (`eqn:CDFT discrete general`), quadratic penalty (`eqn:CDFT quadratic penalty`) and its effective-multiplier stationarity residual (`penaltyMultiplierVec`), and subspace-splitting equivalence (`eqn:CDFT discrete splitting`) for both global and local minimizers.
  - Effective Hamiltonian, exact and $\varepsilon$-approximate KKT conditions (`IsCDFTKKTPoint`, `IsApproxKKTPoint`), Blanket Assumption 1.1 (`HasBlanketAssumption` / Riemannian LICQ), invertibility of the constraint Gram matrix $M$, closed-form affine/tangent projections, and intrinsic Riemannian KKT necessity (`isCDFTKKTPoint_of_isLocalMinOn`, `isCDFTKKTPoint_of_isLocalMinOn_of_hasBlanketAssumption`).
  - Damped augmented Lagrangian (`dampedAugLagrangian`), $X$-subproblem Rayleigh–Stiefel equivalence and eigengap curvature bounds, projected-gradient $Y$-update, damped dual ascent, Algorithm 1 (`IsDASSPSequence`) + trajectory existence, and Section 4.1 constant, Armijo backtracking, and clipped ABB stepsizes plus termination residuals (`r_1`, `r_2`, `IsDASSPStopping`).
  - Section 3 convergence theory: Assumption 3.1 (`HasDASSPAssumptions`), Remark 3.1 Weyl perturbation eigengap persistence (`exists_eigengap_pos_near_projector`), Lemmas 3.1–3.7, Corollary 3.1 (square-summability and vanishing of consecutive iterate differences and $G^{(k)}$), and Theorem 3.1 (`main_convergence_thm`, `main_convergence_thm_of_hasBlanketAssumption`).
  - Appendices A–B: discretized RKS-DFT energy functional and exact Fréchet gradient (`rksEnergyFunctional`, `gradient_rksEnergyFunctional`, `hasLipschitzGrad_rksEnergyFunctional`), localized-orbital charge-transfer population matrices (`fragmentPopulationMatrix`, `chargeTransferTarget`), and thresholded Hirshfeld weights (`hirshfeldWeight`).
  - Concrete `n = 3, p = 1` charge-transfer examples jointly instantiating the formulation, iteration, and convergence hypotheses with a nontrivial RKS-DFT energy functional and nonzero dual and splitting variables (`cdftFormulation_witness_fin3_fin1`, `exists_nontrivial_dassp_witness`, `dassp_convergence_witness_fin3_fin1`).
- **Empirical experiments in Section 4**: Numerical chemistry benchmark simulations and plots (`PySCF`/`STO-3G`/`PBE` computations on $\mathrm{CO}_2$, $\mathrm{C}_2\mathrm{H}_6$, $\mathrm{C}_6\mathrm{H}_5\mathrm{OCH}_3$, $\mathrm{HCN}$, $\mathrm{C}_2\mathrm{H}_4$, $\mathrm{CH}_3\mathrm{COCH}_3$, and $(\mathrm{H}_2\mathrm{O})_2^+$) are empirical computations rather than mathematical theorems; all mathematical formulas and criteria appearing in Section 4 (residuals, stopping criteria, Armijo rule, clipped ABB rule) are formalized.

## Module Layout (`namespace Papers.arxiv_2608_05682`)

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2608.05682/Formulation.lean` | Projector calculus, CDFT formulation & splitting equivalence, quadratic penalty stationarity link, exact & approximate KKT conditions and residuals. |
| `Papers/arxiv-2608.05682/ConstraintQualification.lean` | Riemannian LICQ, blanket assumption, Gram invertibility, closed-form tangent/affine projections, intrinsic KKT necessity. |
| `Papers/arxiv-2608.05682/Models.lean` | Appendices A–B (RKS-DFT energy functional & gradient/$L$-smoothness, charge-transfer population matrices, Hirshfeld weights) and joint formulation witness. |
| `Papers/arxiv-2608.05682/EigengapCurvature.lean` | $p$-th symmetric eigengap and first-principles Liu–Wen–Zhang Rayleigh–Stiefel eigengap curvature bounds. |
| `Papers/arxiv-2608.05682/Algorithm.lean` | Damped augmented Lagrangian, $X$-subproblem, $Y$-subproblem & projected gradient, damped dual update, Algorithm 1 (`IsDASSPSequence`), Armijo & clipped ABB stepsizes, algorithm witness. |
| `Papers/arxiv-2608.05682/Descent.lean` | Assumption 3.1 (`HasDASSPAssumptions`), Weyl perturbation eigengap persistence, $X$/$Y$ descent inequalities, pre-surrogate $T_k$, dual compensation inequality. |
| `Papers/arxiv-2608.05682/Lyapunov.lean` | Surrogate Lyapunov sequence $\Psi_k$, descent and nonnegativity/lower-boundedness, square-summability, vanishing differences & projected gradient, iterate boundedness. |
| `Papers/arxiv-2608.05682/Convergence.lean` | Accumulation point existence, $\mathcal{O}(\delta)$ approximate KKT bounds, Theorem 3.1 (`main_convergence_thm`, `main_convergence_thm_of_hasBlanketAssumption`), joint convergence witness. |
| `Papers/arxiv-2608.05682.lean` | Public module root re-exporting all eight paper modules. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2608_05682
lake exe axioms --module Papers.arxiv_2608_05682
```
