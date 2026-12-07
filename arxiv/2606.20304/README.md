# Formalization of `arXiv:2606.20304` (`DMADFO`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Diagonal Hessian Approximation Based on Conjugacy Condition for Noisy Derivative-Free Optimization Problems in High Dimensions*
- **Authors**: Morteza Kimiaei, Saman Babaie-Kafaki
- **Source**: `arXiv:2606.20304v1` (`DMADFO.tex`, submitted 2026-06-18, updated 2026-06-19)

## Formalization Notes

Source: Morteza Kimiaei and Saman Babaie-Kafaki, *Diagonal Hessian Approximation Based on Conjugacy Condition for Noisy Derivative-Free Optimization Problems in High Dimensions*, `arXiv:2606.20304v1` (`DMADFO.tex`, submitted 2026-06-18, updated 2026-06-19).

Only compiled source material (reachable from `\begin{document}` through `\end{document}`, excluding `%`-commented text) is considered below. No mathematical discrepancies were found in Sections 1–3; one minor statement discrepancy appears in Section 4.

### 1. Initial-point shift formula at iteration zero (`DMADFO.tex`, Section 4, lines 1157–1180)

#### Source text

In Section 4 (*Initial Points*), the paper introduces a shift from $y^0 := 0$ by $\xi \in \mathbb{R}^n$, where $\xi_i := (-1)^{i-1}\frac{2}{2+i}$ for $i = 1, \dots, n$, and then writes both
$$y^0 := \xi, \qquad \tilde{f}_0 := \tilde{f}(y^0),$$
and, for subsequent iterations,
$$\tilde{f}_\ell := \tilde{f}(y^\ell + \xi), \qquad \ell \ge 0.$$

#### Note

When $y^0$ is already set to $\xi$, evaluating the iteration formula $\tilde{f}_\ell = \tilde{f}(y^\ell + \xi)$ at $\ell = 0$ yields $\tilde{f}(2\xi)$ rather than $\tilde{f}(\xi) = \tilde{f}_0$. The unshifted convention $y^0 := 0$ matches $\tilde{f}_0 = \tilde{f}(\xi)$ at $\ell = 0$, whereas setting $y^0 := \xi$ shifts the initial point a second time if $+\,\xi$ is still applied at $\ell = 0$.

#### Counterexample and Formalization

In `Papers/arxiv_2606_20304/BenchmarkProfiles.lean`:

- **Literal behavior**: `Papers.arxiv_2606_20304.shiftedEvalInit` defines $\tilde{f}_0 = f(\xi)$ and `Papers.arxiv_2606_20304.shiftedEvalIter` defines $\tilde{f}_\ell = f(y^\ell + \xi)$. Theorem `Papers.arxiv_2606_20304.shiftedEvalIter_zero_eq` shows that `y 0 = initialShiftVec n` implies `shiftedEvalIter f y 0 = f ((2 : ℝ) • initialShiftVec n)`, while `Papers.arxiv_2606_20304.shiftedEvalIter_zero_of_eq_zero` shows agreement with `shiftedEvalInit f` when `y 0 = 0`.
- **Concrete witnesses**: On the smooth strictly convex objective $f(x) = \|x\|^2$ in dimension $n = 2$ with $\xi = (2/3, -1/2)^\top$ and $y^0 = \xi$, theorem `Papers.arxiv_2606_20304.initialPoint_shift_discrepancy_fin2` proves
  $$\tilde{f}_0 = \frac{25}{36} \neq \frac{25}{9} = \tilde{f}(y^0 + \xi),$$
  and `Papers.arxiv_2606_20304.initialPoint_shift_discrepancy_fin2_witness` instantiates this discrepancy unconditionally on a concrete two-step sequence alongside the repaired evaluation at $\ell = 0, 1$.
- **Formalized statement**: `Papers.arxiv_2606_20304.shiftedFromZeroEvalIter` defines the offset-invariant evaluation $f((y^\ell - y^0) + \xi)$, which agrees unconditionally with `shiftedEvalInit f` at $\ell = 0$ (`Papers.arxiv_2606_20304.shiftedFromZeroEvalIter_zero_eq`), reduces to `shiftedEvalIter f y ℓ` when $y^0 = 0$ (`Papers.arxiv_2606_20304.shiftedFromZeroEvalIter_eq_shiftedEvalIter_of_zero`), and evaluates $f(y^\ell)$ without double-shifting when $y^0 = \xi$ (`Papers.arxiv_2606_20304.shiftedFromZeroEvalIter_eq_of_eq_init`).

## Source & Attribution

- **Title**: *Diagonal Hessian Approximation Based on Conjugacy Condition for Noisy Derivative-Free Optimization Problems in High Dimensions*
- **Author(s)**: Morteza Kimiaei, Saman Babaie-Kafaki
- **Copyright**: Copyright © 2026 Morteza Kimiaei, Saman Babaie-Kafaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.20304v1 (`arXiv:2606.20304v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Boundaries

This Lean 4 formalization models the paper's actual mathematical objects on `EuclideanSpace ℝ ι`, `Matrix ι ι ℝ`, `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.multivariateGaussian`, `Equiv.Perm` rank-order permutations, and a compositional operational cost semantics (`OpProg`, counting repeated-multiplication powers, storage with loop-register reuse, and noisy oracle evaluations), covering all formal mathematical definitions, analytical formulas, convexity and uniqueness theorems, bisection convergence estimates, Gaussian mutation distribution identities, Algorithm 1 time-varying trajectories and invariance/optimality results, operational linear complexity bounds, and benchmark profile theory in Sections 1–4 of the compiled TeX source (`DMADFO.tex`, strictly before `\end{document}` and excluding commented-out text).

Empirical runtime executions of `DMADFO1..12`, `MADFO`, and `LMMAES` on the external `prince` / `BARON` test collection and unbundled supplementary tables (Section 4.1, Figures 1–2) are outside the scope of formal proof; all formal benchmarking metrics, noise-level configurations, instance-count identities, initial-point shift behavior, and Moré–Wild / Dolan–Moré profiles are formalized in full.

## Module Overview

| Module | Coverage | Main Mathematical Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_20304/Defs.lean` | Sections 2–3 | `PenaltyParams`, `ConjugacyRule`, `hadamardProd`, `invVec`, `matConjugacy`, `conjugacyVal`, `phiFrob`, `psiFrob`, `bVec`, `bDiag`, `tDiag`, `penaltyObj`, `matrixPenaltyObj`, `componentwiseSafeguard`, `MaesParams`, `MaesState`, `Fin 2` witnesses |
| `Papers/arxiv_2606_20304/OperationalCost.lean` | Sections 2.3, 3 | `natPowMul`, `ScalarTerm`, `BaseOp`, `LoopProg`, `OpProg`, `OpProg.eval`, `OpProg.arithOps`, `OpProg.storage`, `OpProg.oracleCalls`, `LoopProg.repeatRun_spec`, `LoopProg.forFinRun_spec` |
| `Papers/arxiv_2606_20304/ConjugacyModel.lean` | Section 2 | Scalar `\|x\|^m` differentiability/convexity, `(1 + ρ)`-strong convexity of `penaltyObj`, first-order optimality characterization, diagonal-matrix minimization equivalence and uniqueness, multi-pair Eq. (2.4) extension, small/large violation order monotonicity, `Fin 2` witness |
| `Papers/arxiv_2606_20304/QuadraticCubicUpdates.lean` | Sections 1, 2.1–2.2 | Quasi-Newton descent, symmetric-orthogonal `psiFrob = phiFrob`, Sherman–Morrison inverse (`quadCoeffMatrix_inv_eq`), analytical quadratic & cubic updates (`quadUpdateVec`, `cubicGammaSol`, `cubicUpdateMat`), `OpProg` implementations (`quadUpdateCoreProg`, `cubicUpdateCoreProg`), unique diagonal minimality, `Fin 2` witnesses |
| `Papers/arxiv_2606_20304/GeneralUpdate.lean` | Sections 2.3, 4 | Existence/uniqueness of general scalar conjugacy root (`generalPosRoot`, `generalGammaSol`), monotone bisection on `[0, \|bᵀτ\|]` with `O(2^{-k})` error, dimension-independent iteration count, converging `generalUpdateBisectVec`, `OpProg` evaluation & `O(n)` arithmetic/storage complexity (`generalUpdateBisectProg`, `generalUpdateArithOps`, `generalUpdateStorage`), `DMADFO1..12` schedule, quartic `Fin 2` witness |
| `Papers/arxiv_2606_20304/MaesAlgorithm.lean` | Section 3 | Cross-model equivalence (`rawAlgDiagMat_eq_generalUpdateMat`), `D_k = P_k^{-1/2}` (`diagInvSqrtMat`), Gaussian mutation laws (`law_standardMaesMutation`, `law_diagMutationDir`, `law_diagOffspring`), `Tuple.sort` rank selection, recombination & direction identity (`recombDir_diagOffspring_eq`), cumulative step-size adaptation, full Algorithm 1 & time-varying trajectory (`dmadfoStep`, `dmadfoTraj`, `dmadfoTraj_isInvariant`, `dmadfoTraj_rawDiag_isUniqueMin`, `dmadfoTraj_offspring_law`), `Fin 2` witnesses |
| `Papers/arxiv_2606_20304/AlgorithmComplexity.lean` | Section 3 | Bisecting step (`dmadfoStepBisect`, `tendsto_dmadfoStepBisect_pVec`), operational `OpProg` encoding (`dmadfoStepBisectProg`), `lam` oracle evaluation count (`dmadfoStepBisectProg_oracleCalls`), operational `dmadfoStepArithOps` and `dmadfoStepStorage` with explicit `(lam, mSel, m, n, k)` bounds and `O(n)` complexity |
| `Papers/arxiv_2606_20304/BenchmarkProfiles.lean` | Section 4 | Stopping criteria (`qualityRatio`, `IsSolved`), `benchSecMax`, `benchNfMax`, `benchTol`, `benchNoiseLevels`, `dmadfo_paper_instance_counts`, `initialShiftVec` & offset-invariant repair (`initialPoint_shift_discrepancy_fin2_witness`), Moré–Wild `dmadfoDataProfile`, Dolan–Moré `dmadfoPerfProfile`, `Fin 2 × Fin 2` witness |

## Source-to-Module Correspondence

| Source Location | Description | Formalization |
|:--- |:--- |:--- |
| Section 1 (Eq. (1.1), lines 350–375) | Unconstrained NLP, quasi-Newton direction `-P_k⁻¹ g_k`, descent condition | `QuadraticCubicUpdates.lean` (`quasiNewtonDir`, `quasiNewtonDir_descent`) |
| Section 2 (Eq. (2.1)–(2.4), lines 470–502) | Diagonal Hessian surrogate, conjugacy condition, multi-pair conjugacy | `Defs.lean`, `ConjugacyModel.lean` |
| Section 2 (Eq. (2.5)–(2.11), lines 506–565) | Frobenius least-change & conditioning measures, orthogonal case, general penalty model | `Defs.lean`, `ConjugacyModel.lean`, `QuadraticCubicUpdates.lean` |
| Section 2.1 (Eq. (2.12)–(2.14), lines 574–592) | Quadratic `(p, z) = (1, 0)` optimality system, Sherman–Morrison inverse, closed-form update | `QuadraticCubicUpdates.lean` |
| Section 2.2 (Eq. (2.15)–(2.21), lines 595–642) | Cubic `(p, z) = (1, 1)` scalar equation, sign law, stable root, two-branch update | `QuadraticCubicUpdates.lean` |
| Section 2.3 (Eq. (2.22)–(2.26), lines 646–730) | General `p > 1` scalar equation, monotone bisection, general update, operational `O(n)` cost remark | `ConjugacyModel.lean`, `OperationalCost.lean`, `GeneralUpdate.lean` |
| Section 3 (Eq. (3.1)–(3.12), Alg. 1, lines 823–1065) | Diagonal scaling `D_k = P_k^{-1/2}`, Gaussian mutation laws, selection, recombination, step-size adaptation, time-varying Algorithm 1, operational per-step complexity | `Defs.lean`, `MaesAlgorithm.lean`, `AlgorithmComplexity.lean` |
| Section 4 (Eq. (4.1)–(4.3), lines 1076–1337) | `DMADFO1..12` orders, stopping criteria, noise levels, instance counts, initial-point shift, data & performance profiles | `GeneralUpdate.lean`, `BenchmarkProfiles.lean` |
