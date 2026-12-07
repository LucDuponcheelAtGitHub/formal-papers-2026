# Formalization of *Autoencoders versus Numerical Analysis--Informed Manifold Learning for Navier--Stokes Flows*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source checked: `paper.tex` (`arXiv:2609.24332v1`).

### Note

Proposition 2.1 required no hypothesis weakening or mathematical repair. One precision clarification in Section 2.4 of the prose is recorded below:

1. **Positive semidefiniteness versus strict positive definiteness of $\hat{\mathbf{M}}$ (`arXiv:2609.24332v1`, Section 2.4, `paper.tex` line 290)**:
   The text writes that the Markov transition matrix $\mathbf{M} = \mathbf{D}^{-1}\mathbf{F}$ is similar to "the symmetric positive-definite matrix $\hat{\mathbf{M}} = \mathbf{D}^{-1/2}\mathbf{F}\mathbf{D}^{-1/2}$." Without assuming that all snapshots $\{\mathbf{x}_m\}_{m=1}^M$ are pairwise distinct (and $\epsilon \ne 0$), $\hat{\mathbf{M}}$ is guaranteed to be symmetric positive *semidefinite* (`posSemidef_dmSymMarkovMatrix`), and is strictly positive definite when the snapshot family $X$ is injective and $\epsilon \ne 0$ (`posDef_dmSymMarkovMatrix`). Whenever two snapshots coincide ($\mathbf{x}_i = \mathbf{x}_j$ for $i \ne j$, as occurs when multiple temporal samples visit the same steady-state flow), rows $i$ and $j$ of $\mathbf{F}$ and $\hat{\mathbf{M}}$ are identical and $\hat{\mathbf{M}}$ is singular (`not_posDef_gaussianAffinityMatrix_of_eq`, `not_posDef_dmSymMarkovMatrix_of_eq`). A concrete non-collapsed three-snapshot counterexample in $\mathbb{R}^2$ (`X_dup = ((0, 0), (0, 0), (1, 0))`, whose pairwise distances $(0, 1, 1)$ have median $\epsilon = 1 > 0$) satisfying all standing assumptions while giving a counterexample to `(dmSymMarkovMatrix X_dup 1).PosDef` is proved in `Papers.arxiv_2609_24332.diffusionMaps_triangle_witness` (`Papers/arxiv_2609_24332/ParsimoniousDiffusionMaps.lean`).

## Source & Attribution

- **Title**: *Autoencoders vs. Numerical Analysis--Informed Manifold Learning for Navier--Stokes Flows* (compiled title in `paper.tex`: *Autoencoders versus Numerical Analysis--Informed Manifold Learning for Navier--Stokes Flows*)
- **Author(s)**: Alessandro Della Pia, Lucia Russo, Ioannis Kevrekidis, Constantinos Siettos
- **Copyright**: Copyright © 2026 Alessandro Della Pia, Lucia Russo, Ioannis Kevrekidis, Constantinos Siettos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24332 (`arXiv:2609.24332v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every formalizable mathematical definition, proposition, and analytical identity in the compiled paper `paper.tex` (`arXiv:2609.24332v1`), isolated inside `namespace Papers.arxiv_2609_24332` and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- **Convex $K$-NN pre-image consistency (Section 2.5, Proposition 2.1 `\label{prop:knn_preimage_consistency}`)**: formalized on genuine $d$-dimensional $C^2$ embedded submanifolds of $\mathbb{R}^N$ (`ChartedSpace` + `IsManifold` + `Manifold.IsSmoothEmbedding`, bridged to `Manifold.IsEmbeddedSubmanifold` and `TauCeti.IsSliceChart`), proving linear invariant preservation, simplex-constrained local least-squares attainment, the quantitative error bound $\|\Gamma_M(\mathbf{y}) - \Gamma(\mathbf{y})\|_2 \le C_{\mathbf{y}}(q_M(\mathbf{y}) + h_M(\mathbf{y})^2)$, pointwise convergence $\Gamma_M(\mathbf{y}) \to \Gamma(\mathbf{y})$, second-order $\mathcal{O}(h_M(\mathbf{y})^2)$ asymptotics, and a non-degenerate curved elliptic-paraboloid witness in $\mathbb{R}^3$ (`d = 2, N = 3, K = 4`) demonstrating exact $\Theta(h_m^2)$ sharpness.
- **Diffusion Maps, Parsimonious Diffusion Maps, and Nyström extension (Sections 2.1 & 2.4)**: Gaussian kernel and affinity matrix (unconditional positive semidefiniteness, strict positive definiteness for injective point clouds with $\epsilon \ne 0$, and coincident-point sharpness), row-normalized Markov transition matrix $\mathbf{M} = \mathbf{D}^{-1}\mathbf{F}$, reversible stationary distribution, symmetric similarity $\hat{\mathbf{M}} = \mathbf{D}^{-1/2}\mathbf{F}\mathbf{D}^{-1/2}$, exact spectral diffusion distance identity $D_t^2$, $C^\infty$ Nyström out-of-sample extension with exact in-sample eigenvector reproduction, leave-one-out weighted local linear regression bridged to weighted OLS, and the local linear fitting coefficient $r_i$ with scale invariance and exact vanishing on affine redundant eigenvectors.
- **Convolutional Autoencoders, Mean-Centered POD, and ARD-RBF Gaussian Process Regression (Sections 2.2, 2.3, 2.6, 2.7 & Appendices A–B)**: regularized pre-image objective, percentage relative $\ell^2$ reconstruction error, same-padded convolutional layer (`tanh` $C^\infty$ smoothness), $2 \times 2$ max-pooling and upsampling left-inverse identity, dense bottleneck layers, MSE loss, mean-centered Sirovich POD with exact tail-eigenvalue error and Eckart–Young best-$d$-dimensional affine optimality, ARD RBF covariance kernel, strictly positive definite nugget-regularized covariance matrices, GPR posterior predictive mean and variance (nonnegativity, prior-variance upper bound, noiseless training-site interpolation), negative log marginal likelihood (NLML), and the one-step discrete-time ROM prediction operator.

**Outside formal scope**: The two-dimensional incompressible Navier--Stokes direct numerical simulations (`BASILISK`), empirical training/test box plots, CPU-hour tables, and seeded CNN autoencoder sensitivity experiments in Sections 3–4 and Appendix C are empirical CFD benchmarks rather than mathematical theorems. Remarks 1 and 2 discuss qualitative discrete-time bifurcation heuristics and asymptotic Laplace--Beltrami convergence cited from prior literature and are not stated as theorems in the paper.

## Module Map

| Module | Paper sections / labels | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_24332/PreimageConsistency.lean` | §2.5 | `knnConvexPreimage`, `map_knnConvexPreimage_of_sum_eq_one`, `exists_isMinOn_knnLocalLeastSquaresObj`, `knnLatentResidual_le_knnLatentMeshSize`, `knn_preimage_consistency` |
| `Papers/arxiv_2609_24332/PreimageSliceChart.lean` | §2.5 | `exists_euclideanManifold_of_isEmbeddedSubmanifold`, `knn_preimage_consistency_of_isSliceChart`, `norm_knnConvexPreimage_paraboloidSnapNbr_eq`, `knn_preimage_consistency_paraboloidWitness` |
| `Papers/arxiv_2609_24332/DiffusionMaps.lean` | §2.1, §2.4 | `gaussianAffinityMatrix`, `posDef_gaussianAffinityMatrix`, `not_posDef_gaussianAffinityMatrix_of_eq`, `isStochasticMatrix_dmMarkovMatrix`, `dmSymMarkovMatrix_eq_symmetrizedMarkov`, `diffusionDistSq_eq_sum_eigenvalues_pow`, `diffusionDistSq_one_eq_norm_sq_fullEmbedding`, `nystromCoord_inSample_eq`, `contDiff_nystromMap` |
| `Papers/arxiv_2609_24332/ParsimoniousDiffusionMaps.lean` | §2.4 | `looWlsObj_eq_olsObjective`, `isMinOn_looWlsObj_iff_eq_looWlsEstimate`, `llfCoeff`, `llfCoeff_smul`, `llfCoeff_eq_zero_of_affine`, `diffusionMaps_triangle_witness`, `parsimoniousDiffusionMaps_llf_witness` |
| `Papers/arxiv_2609_24332/AutoencoderPod.lean` | §2.3, §2.6, §2.7, App. A | `regularizedPreimageObj`, `percentReconError_eq_mul_relativeL2Error`, `contDiff_conv2dSameLayer_tanh`, `maxPool2x2_upSample2x2`, `autoencoderMseLoss_eq_zero_iff`, `podRestrict_podLift`, `sum_norm_sub_podLift_snapshotPodBasis_sq`, `sum_norm_sub_podLift_snapshotPodBasis_sq_le` |
| `Papers/arxiv_2609_24332/GaussianProcessRom.lean` | §2.2, App. B | `ardRbfKernel`, `posSemidef_ardRbfKernelMatrix`, `posDef_ardRbfGprCovarianceMatrix`, `gprPosteriorMean_eq_simpleKrigingMean`, `ardRbfGprPosteriorVar_nonneg`, `ardRbfGprPosteriorVar_le_sq`, `gprPosteriorMean_train_eq`, `gprPosteriorVar_train_eq_zero`, `two_mul_gprNegLogMarginalLikelihood_eq`, `surrogateComparison_benchmark_witness` |
| `Papers/arxiv_2609_24332.lean` | Umbrella import | Re-exports all six leaf modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_24332'
lake exe axioms --module 'Papers.arxiv_2609_24332'
```
