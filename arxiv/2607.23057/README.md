# Asymptotically Sharp Hardy–Rellich Inequalities on Lattices (`arXiv:2607.23057v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Asymptotically sharp Hardy-Rellich inequalities on lattices* by Xia Huang and Dong Ye (`arXiv:2607.23057v1`, `Huang-Ye.tex`).

All definitions, intermediate estimates, lemmas, propositions, and main theorems of the paper are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved external pillars.

## Source & Attribution

- **Title**: *Asymptotically sharp Hardy-Rellich inequalities on lattices*
- **Author(s)**: Xia Huang, Dong Ye
- **Copyright**: Copyright © 2026 Xia Huang, Dong Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23057 (`arXiv:2607.23057`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

This formalization establishes the sharp dimension-asymptotics of both the weighted torus Hardy–Rellich constants (`Theorem 1.3`, `tendsto_torusHardyRellichConst_div_pow`) and the discrete lattice Hardy–Rellich constants (`Theorem 1.1`, `tendsto_latticeHardyRellichConst_div_pow`), following the paper's proof architecture:

1. **Weighted Hardy and Rellich identities** on the flat torus $\mathbb{T}^d = [-\pi,\pi]^d$ (`WeightedIdentities.lean`, `RellichIdentities.lean`), including periodic mollification (`ContDiffBump.normed`) so the weighted Bochner identity and second-order Rellich identity hold under exact $C^2(\mathbb{T}^d)$ hypotheses.
2. **Dimension-free probabilistic and functional inequalities** (`ProbabilisticTools.lean`, supported by the reusable uniform-cube logarithmic Sobolev library module `PaperLib/Probability/LogSobolev/UniformCube.lean`), establishing Hoeffding's inequalities, the Donsker–Varadhan variational bound, the dimension-free logarithmic Sobolev inequality on $\mathbb{T}^d$ (via Gaussian transport and Hilbert-product tensorization), and the dimension-free periodic Poincaré inequality (via 1D Fourier–Wirtinger analysis and Efron–Stein tensorization).
3. **Degenerate-weight concentration and regularized key estimates** (`DegenerateWeight.lean`, `KeyEstimatesFirstOrder.lean`, `KeyEstimatesSecondOrder.lean`), establishing the Euclidean small-ball bound for $\rho = \frac{2}{d}\omega$, vanishing of $\delta_d$, and all four weighted estimates of Proposition 1.4 by $(\omega + \varepsilon)^p$ regularization and dominated convergence as $\varepsilon \to 0^+$.
4. **Asymptotics on $\mathbb{T}^d$ and $\mathbb{Z}^d$** (`TorusTestFunction.lean`, `TorusAsymptotics.lean`, `LatticeFourier.lean`, `LatticeAsymptotics.lean`), proving Theorem 1.3 via multiplicative chaining and $\phi_1(x) = \sin(x_1)$, proving Lemma 1.2 via discrete Fourier/Plancherel identities, and proving Theorem 1.1 together with non-vacuity checks on the lattice and torus test-function spaces.

All statements are formalized over `arXiv:2607.23057v1`.

## Module Map

| File | Contents |
|:--- |:--- |
| `PaperLib/Probability/LogSobolev/UniformCube.lean` | Reusable Euclidean cube measure, 1D & dimension-free log-Sobolev inequalities, and $C^1$ extension |
| `Papers/arxiv_2607_23057.lean` | Top-level barrel module re-exporting all paper modules |
| `Papers/arxiv_2607_23057/Defs.lean` | Discrete operators, $\mathcal{C}_{m,d}$, torus spaces $C^k(\mathbb{T}^d)$, $\dot{C}^k(\mathbb{T}^d)$, weights $\omega, \rho$, and $C_{d,k,\ell,\gamma}$ |
| `Papers/arxiv_2607_23057/WeightedIdentities.lean` | Periodic integration by parts, $\omega/\rho$ calculus, Hessian bound, and first-order Hardy identities (Lemma 2.1) |
| `Papers/arxiv_2607_23057/RellichIdentities.lean` | Weighted Bochner identity and second-order Rellich identities via $C^2$ mollification (Lemma 2.1) |
| `Papers/arxiv_2607_23057/ProbabilisticTools.lean` | Torus probability measure, Hoeffding bounds (Lemma 2.3), Donsker–Varadhan (Lemma 2.4), log-Sobolev, Poincaré |
| `Papers/arxiv_2607_23057/DegenerateWeight.lean` | Quadratic lower bound for $\rho$, small-ball measure bound, and $\delta_d \to 0$ |
| `Papers/arxiv_2607_23057/KeyEstimatesFirstOrder.lean` | Regularized weight calculus and first-order estimates ((1.6), (1.7)) of Proposition 1.4 |
| `Papers/arxiv_2607_23057/KeyEstimatesSecondOrder.lean` | Second-order estimates ((1.8), (1.9)) of Proposition 1.4 |
| `Papers/arxiv_2607_23057/TorusTestFunction.lean` | Iterated Laplacian regularity/zero-mean preservation, $\phi_1(x) = \sin(x_1)$ energy ratios ((4.3)), and (4.4) |
| `Papers/arxiv_2607_23057/TorusAsymptotics.lean` | One-step lower bound, multiplicative chaining, and Theorem 1.3 |
| `Papers/arxiv_2607_23057/LatticeFourier.lean` | Fourier/Plancherel reduction (Lemma 1.2), $\mathcal{C}_{m,d} \ge 4^m C_{d,2m,m,m}$, and lattice test function $u_1$ |
| `Papers/arxiv_2607_23057/LatticeAsymptotics.lean` | Theorem 1.1, `liminf`/`limsup` bounds, and non-vacuity witnesses |

## Source Correspondence

| Source Reference (`Huang-Ye.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Lattice inequality (1.4) (lines 160–183) | `Papers.arxiv_2607_23057.IsVanishingOrigin`, `discreteHighGradNormSq`, `latticeHardyRellichConst`, `latticeHardyRellichConst_spec` |
| Theorem 1.1 (lines 198–202) | `Papers.arxiv_2607_23057.tendsto_latticeHardyRellichConst_div_pow` |
| Torus spaces $C^k(\mathbb{T}^d)$, $\dot{C}^k(\mathbb{T}^d)$ (lines 204–211) | `Papers.arxiv_2607_23057.torusCube`, `IsPeriodicTorus`, `IsTorusSmooth`, `IsZeroMeanTorusSmooth` |
| Lemma 1.2 & equation (4.5) (lines 215–224, 723–730) | `Papers.arxiv_2607_23057.latticePotentialTransform`, `lattice_fourier_parseval_identities` |
| Theorem 1.3 & equation (1.5) (lines 227–236) | `Papers.arxiv_2607_23057.torusHardyRellichConst`, `tendsto_torusHardyRellichConst_div_pow` |
| Proposition 1.4, equation (1.6) (lines 241–244) | `Papers.arxiv_2607_23057.torus_firstOrder_weight_gap` |
| Proposition 1.4, equation (1.7) (lines 245–247) | `Papers.arxiv_2607_23057.torus_firstOrder_hardy_weight` |
| Proposition 1.4, equation (1.8) (lines 249–252) | `Papers.arxiv_2607_23057.torus_secondOrder_weight_gap` |
| Proposition 1.4, equation (1.9) (lines 253–255) | `Papers.arxiv_2607_23057.torus_secondOrder_rellich_weight` |
| Lemma 2.1, equations (2.1), (2.3) (lines 281–287, 298–302) | `Papers.arxiv_2607_23057.weighted_hardy_vectorField`, `weighted_hardy_positive_weight` |
| Lemma 2.1, equations (2.2), (2.4), Bochner (lines 288–346) | `Papers.arxiv_2607_23057.weighted_bochner`, `weighted_rellich_vectorField`, `weighted_rellich_positive_weight` |
| Lemma 2.3, equations (2.5), (2.6) (lines 350–367) | `Papers.arxiv_2607_23057.hoeffding_tail_avg`, `hoeffding_mgf_avg`, `hoeffding_mgf_avg_unit` |
| Lemma 2.4, equation (2.7) (lines 370–379) | `Papers.arxiv_2607_23057.donsker_varadhan_entropy_sq`, `torus_donsker_varadhan_entropy_sq` |
| Gross log-Sobolev inequality (2.8) (lines 381–393) | `Papers.arxiv_2607_23057.torus_logSobolev`, `MeasureTheory.Measure.logSobolevInequality_uniformCube_pi` |
| Weight bounds (3.1), (3.2) (lines 399–408) | `Papers.arxiv_2607_23057.torusGradSq_torusWeight_le`, `torusLaplacian_torusWeight`, `normTorusWeight_mem_Icc`, `torusGradSq_normTorusWeight_le`, `torusLaplacian_normTorusWeight` |
| Degenerate weight bounds (3.4), (3.5), (3.6) (lines 424–463) | `Papers.arxiv_2607_23057.tendsto_deltaSeq_zero`, `sq_integral_le_deltaSeq_mul`, `torus_poincare` |
| Error bounds (3.7), (3.8) (lines 466–495) | `Papers.arxiv_2607_23057.hoeffding_normTorusWeight_exp` (and internal bound in `KeyEstimatesFirstOrder.lean`) |
| Identities (3.10), (3.11) (lines 537–570) | `Papers.arxiv_2607_23057.integral_torusGradSq_mul_torusWeight_pow`, `torus_weight_laplacian_sq_bound` |
| Hessian bound (lines 593–618) | `Papers.arxiv_2607_23057.torusHessian_torusWeight_pow_bound`, `torusHessian_rpow_add_const_torusWeight_bound` |
| Section 4.1, equation (4.1), chaining, equation (4.2) (lines 653–672) | `Papers.arxiv_2607_23057.torusHardyRellichConst_succ_lower_bound`, `le_liminf_torusHardyRellichConst_succ`, `torusHardyRellichConst_prod_le`, `torusHardyRellichConst_lower_bound`, `le_liminf_torusHardyRellichConst_div_pow` |
| Section 4.1, equations (4.3), (4.4) (lines 674–712) | `Papers.arxiv_2607_23057.torusSinTestFn`, `torusSinTestFn_weighted_energy_ratio`, `torusHardyRellichConst_upper_bound`, `limsup_torusHardyRellichConst_div_pow_le` |
| Section 4.2 lower & upper lattice bounds, $u_1$ (lines 714–737) | `Papers.arxiv_2607_23057.four_pow_mul_torusHardyRellichConst_le_lattice`, `latticeSinTestFn`, `latticeHardyRellichConst_le_torus_sin_ratio`, `latticeHardyRellichConst_lower_bound`, `latticeHardyRellichConst_upper_bound`, `le_liminf_latticeHardyRellichConst_div_pow`, `limsup_latticeHardyRellichConst_div_pow_le` |

*(Historical motivation formulas in Section 1—Landau (1.1), Keller–Pinchover–Pogorzelski (1.2), 1D Hardy–Rellich (1.3), Šťampach–Wacławek, continuous Rellich inequalities, and Gupta's qualitative bounds—as well as Remark 4.1 are background/commentary and do not represent new claims of the paper.)*
