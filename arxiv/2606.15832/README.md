# SILAGE: Memory-Efficient, Full-Gradient-Free Nonconvex Optimization for Nested Finite Sums

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of `arXiv:2606.15832v2` (*SILAGE: Memory-Efficient, Full-Gradient-Free Nonconvex Optimization for Nested Finite Sums* by Igor Sokolov, Laurent Condat, and Peter Richtárik), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

1. **Continuous derivative formula for $\Phi(b_{\mathrm{grp}})$ at the right endpoint $b_{\mathrm{grp}} = n$** (`arXiv_SILAGE.tex`, Appendix D.4, lines 3992–3999 of `arXiv:2606.15832v2`):
   - **Source statement**: The text states that for all $b_{\mathrm{grp}} \in [1, n]$,
     $$\Phi'(b_{\mathrm{grp}}) = L + \delta_1 \frac{2n - m - 3b_{\mathrm{grp}}}{2\sqrt{n - b_{\mathrm{grp}}}} + \delta_2 \frac{\sqrt{n}\,(b_{\mathrm{grp}} - m)}{2 b_{\mathrm{grp}}^{3/2}}.$$
   - **Note**: Including the closed right endpoint $b_{\mathrm{grp}} = n$ is invalid whenever $\delta_1 > 0$ (with $m, n \ge 1$): as $b_{\mathrm{grp}} \to n^-$, the left difference quotient of $(m + b_{\mathrm{grp}})\delta_1\sqrt{n - b_{\mathrm{grp}}}$ diverges to $-\infty$, so $\Phi$ is neither differentiable within $[1, n]$ at $b_{\mathrm{grp}} = n$ nor differentiable at $b_{\mathrm{grp}} = n$ (and the stated formula also divides by $2\sqrt{n - b_{\mathrm{grp}}} = 0$).
   - **Counterexample and formalization**: For $m = 1$, $n = 2$, $L = \delta_1 = \delta_2 = 1$, [`BatchSizeOpt.lean`](Papers/arxiv_2606_15832/BatchSizeOpt.lean) proves [`not_differentiableWithinAt_batchObjReal_right_endpoint`](Papers/arxiv_2606_15832/BatchSizeOpt.lean) (`¬ DifferentiableWithinAt ℝ (batchObjReal 1 2 1 1 1) (Set.Icc 1 2) 2`) and [`not_differentiableAt_batchObjReal_right_endpoint`](Papers/arxiv_2606_15832/BatchSizeOpt.lean) (`¬ DifferentiableAt ℝ (batchObjReal 1 2 1 1 1) 2`). Restricting the domain to $b_{\mathrm{grp}} \in [1, n)$ (formalized over $(0, n)$ in [`hasDerivAt_batchObjReal`](Papers/arxiv_2606_15832/BatchSizeOpt.lean)) makes the derivative formula valid and matches the subsequent endpoint discussion.

## Source & Attribution

- **Title**: *SILAGE: Memory-Efficient, Full-Gradient-Free Nonconvex Optimization for Nested Finite Sums*
- **Author(s)**: Igor Sokolov, Laurent Condat, Peter Richtárik
- **Copyright**: Copyright © 2026 Igor Sokolov, Laurent Condat, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15832 (`arXiv:2606.15832v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all mathematical definitions, assumptions, algorithms, boundary reductions, equivalence lemmas, auxiliary lemmas, general nonconvex and Polyak–Łojasiewicz convergence theorems, oracle-complexity corollaries, batch-size optimization analysis, and Hessian characterizations / logistic-regression derivations in `arXiv_SILAGE.tex` (`arXiv:2606.15832v2`).
- **Empirical exclusions**: Empirical training runs, Python/PyTorch/CUDA timings, hardware specs, and plot trajectories (Figures 1–2, Tables 1–6 empirical measurements) are experimental observations outside mathematical formalization scope.
- **Formalization notes**: One minor domain-endpoint discrepancy (`b_grp ∈ [1, n)` vs `[1, n]` for `Φ'` in Appendix D.4) is documented with a compiling counterexample in `## Formalization Notes` and [`BatchSizeOpt.lean`](Papers/arxiv_2606_15832/BatchSizeOpt.lean).

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Papers/arxiv_2606_15832.lean`](Papers/arxiv_2606_15832/) | Root export umbrella importing all nine paper modules. |
| [`Defs.lean`](Papers/arxiv_2606_15832/Defs.lean) | Nested double finite-sum objective (`groupObj`, `avgObj`, gradients), Assumptions 1–5 (`IsLowerBounded`, `IsAvgSmooth`, `IsAcrossGroupSimilar`, `IsWithinGroupSimilar`, `IsAvgPL`), flattened ANOVA identity, and smoothness hierarchy (`IsFlatSimilar`). |
| [`Algorithms.lean`](Papers/arxiv_2606_15832/Algorithms.lean) | SILAGE Algorithms 1 (`alg1Run`), 2 (`alg2Run`), and 3 (`alg3Run`, shifted accumulator form), Lemma 9 exact pathwise equivalence (`alg3_implicit_eq_alg2`, `alg3_iterX_eq_alg2`), and boundary reductions (`n = 1` PAGE, `b_grp = 1` SILVER, `b_grp = n`). |
| [`TrajectoryLaw.lean`](Papers/arxiv_2606_15832/TrajectoryLaw.lean) | Single-step `PMF` laws (`alg1StepPMF`, `alg2StepPMF`), `Measure.infinitePi` trajectory laws (`alg{1,2}TrajMeasure`), uniform output laws (`alg{1,2}OutMeasure`), `Filtration.natural`, integrability, and conditional step expectation bridges. |
| [`Auxiliary.lean`](Papers/arxiv_2606_15832/Auxiliary.lean) | Appendix B Lemmas 1–6 (`inexact_descent`, conditional second-moment identities, finite-population variance, anchored subset uniformity, Young bounds, quadratic stepsize bound), Appendix C Lemma 7 (`good_recursion_pl`), and independent-coordinate helpers. |
| [`RegimeMgeN.lean`](Papers/arxiv_2606_15832/RegimeMgeN.lean) | `m ≥ n` regime: Lemma 8 (`silage_mge_n_{comp,avg_comp,global}_error`), Theorem 1 (`silage_mge_n_convergence`), Corollary 1 (`silage_mge_n_complexity_{arbitrary_init,balanced_coin,exact_init}`), and Theorem 3 (`silage_mge_n_pl`). |
| [`RegimeNgtM.lean`](Papers/arxiv_2606_15832/RegimeNgtM.lean) | `n > m` regime: Lemma 10 (`silage_ngt_m_{avg_comp,global}_error`), conditional mean drift (`condExp_alg2IterEst_sub_grad`), and Theorem 2 (`silage_ngt_m_convergence`, `silage_ngt_m_convergence_alg3`). |
| [`BatchSizeOpt.lean`](Papers/arxiv_2606_15832/BatchSizeOpt.lean) | `n > m` regime continuation: Corollary 2 (`silage_ngt_m_complexity_{arbitrary_init,balanced_batch,exact_init}`), Theorem 4 (`silage_ngt_m_pl`), and Appendix D.4 batch-size optimization (`exactIfoFactor_sandwich`, `hasDerivAt_batchObjReal`, right-endpoint non-differentiability counterexample at `b_grp = n`, `batchObjDelta2_ge`, `batchObj_n_lt_m_iff`). |
| [`HessianSimilarity.lean`](Papers/arxiv_2606_15832/HessianSimilarity.lean) | Appendix E: symmetric spectral maximum eigenvalue (`symmMaxEigenvalue`), Lemma 11 Hessian characterizations (`isAcrossGroupSimilar_iff_{opNorm,maxEigenvalue}`, `isWithinGroupSimilar_iff_{opNorm,maxEigenvalue}`), nonconvex logistic-regression calculus (`logregNonconvexComp`), regularizer cancellation, and concrete `d = 2` nonconvex witnesses (`logregWitness_{mge_n,ngt_m}`, `plWitness_{mge_n,ngt_m}`). |
| [`JointWitnesses.lean`](Papers/arxiv_2606_15832/JointWitnesses.lean) | Smoothness bound completion (`L_le_Lplus_of_avgGroupSmooth`), `n = m` boundary stepsize simplifications, exact-initialization PL Lyapunov collapse, and joint instantiations of Theorems 1–4 on concrete `d = 2` nonconvex objectives. |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_15832'
lake exe axioms --module 'Papers.arxiv_2606_15832'
```
