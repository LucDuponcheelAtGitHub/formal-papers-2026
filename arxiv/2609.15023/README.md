# Formalization of `arXiv:2609.15023v1` — *From torpid to rapid mixing: group averaging for a weakly interacting Ising star*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No substantive divergences from `arXiv:2609.15023v1`.

## Source & Attribution

- **Title**: *From torpid to rapid mixing: group averaging for a weakly interacting Ising star*
- **Author**: Michael C. H. Choi
- **Copyright**: Copyright © 2026 Michael C. H. Choi (retained under the source paper license)
- **Source**: [https://arxiv.org/abs/2609.15023v1](https://arxiv.org/abs/2609.15023v1) (`arXiv:2609.15023v1`, staged LaTeX manuscript `torpid-to-rapid_v7.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2609.15023.lean` and `Papers/arxiv-2609.15023/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, statements, and proofs in Lean 4. No endorsement by, or affiliation with, the original author is implied.

## Scope & Verification Summary

- **Root umbrella**: `Papers/arxiv-2609.15023.lean` (`Papers.arxiv_2609_15023`)
- **Mathematical scope & axioms**: Every definition, lemma, proposition, theorem, and corollary in Sections 1 and 2 of `arXiv:2609.15023v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero megatheorems, and zero open-conjecture hypotheses.
- **Reusable general infrastructure**:
  - `PaperLib.Probability.MarkovChain.DisjointDecomposition`: matrix Dirichlet forms and variational spectral gaps, ceiling relaxation-time mixing bounds, partition restriction chains, projection-chain linearity, and Martin–Randall's disjoint Markov chain decomposition theorem (Martin & Randall 2006, Theorem 3.2).
  - `PaperLib.Probability.StatisticalMechanics.DobrushinPoincare`: finite-product single-site and random-scan heat-bath kernels, the Dobrushin interdependence matrix, Perron-root row-sum and affine-shift identities, and Wu's Dobrushin Poincaré inequality (Wu 2006, Theorem 2.1).
  - `PaperLib.Probability.MarkovChain.GibbsAveraging`, `PaperLib.Probability.MarkovChain.RelaxationTime`, `PaperLib.Probability.MarkovChain.FiniteMixing`, and `PaperLib.Probability.StatisticalMechanics.IsingGlauber`.

## Mathematical Overview

1. **Ising Star Model, Metropolis Dynamics, and Relative-Spin Projection (`Defs.lean`)**:
   - Models $\mathcal{X} = \{-1, +1\}^d$ on `Fin d → Bool` via `isingSpin : Bool → ℝ` (together with the explicit bijection `spinConfigEquiv`), defines the maximum off-diagonal absolute leaf row sum `isingStarKappa` ($\kappa(K)$), the Ising star Hamiltonian `isingStarHamiltonian` ($H(x)$), partition function `isingStarPartition` ($\mathcal{Z}_\beta$), Boltzmann–Gibbs distribution `isingStarGibbs` ($\pi_\beta$), and lazified single-site Metropolis kernel `isingStarMetropolis` ($P_\beta$), proving stochasticity, $\pi_\beta$-reversibility, laziness $P_\beta(x, x) \ge 1 / 2$, irreducibility, and primitivity.
   - Defines global spin reversal `spinReversalMatrix` ($R$), the spin-orbit Gibbs kernel `spinOrbitGibbs` ($G = \frac{1}{2}(I + R)$), and the group-averaged kernels `isingStarMultAvg` ($G P_\beta G$) and `isingStarAddAvg` ($\frac{1}{2}(P_\beta + G)$).
   - Introduces the relative-spin map `isingStarRelSpin` ($z_i = x_0 x_i$) and centre-plus-relative bijection `isingStarCentreRelEquiv`, identifies `gibbsKernel (isingStarGibbs β K) isingStarRelSpin = spinOrbitGibbs d`, and proves Lemma 2.1 (`isingStarProjChain_flip`, `isingStarProjChain_flipConfig`, `isingStarProjChain_eq_zero_of_ne`, `isingStarProjChain_self`) giving all entries of the projection chain $\overline{P_\beta}$ for $d \ge 3$.
2. **Torpid Mixing of the Original Metropolis Chain (`SlowMixing.lean`)**:
   - Defines the interpolated partition function `isingStarInterpPartition` ($\Xi_\beta(a)$) and tilted distribution `isingStarInterpDist`, bounds the stationary cut flow `isingStarCentreCutFlow` across $D = \{x : x_0 = +1\}$ to obtain $\mathrm{gap}(P_\beta) \le \Xi_\beta(0) / (d\,\Xi_\beta(1))$, proves the single-spin magnetization bound $\mathbb{E}_a[Z_i] \ge \tanh(\beta(a - \kappa))$ and log-partition derivative $\frac{d}{da}\log \Xi_\beta(a) = \beta \mathbb{E}_a[S(Z)]$, and establishes Proposition 2.2 (`spectralGap_isingStarMetropolis_le`: $\mathrm{gap}(P_\beta) \le (d \cosh^{d - 1}(\beta(1 - \kappa)))^{-1}$ for $\kappa \le 1$, without requiring diagonal vanishing $K_{ii} = 0$).
3. **Rapid Mixing of the Projected and Group-Averaged Chains (`FastMixing.lean`)**:
   - Connects the projected heat-bath kernels `isingStarHeatBathSite` ($B_i$) and `isingStarHeatBathScan` ($Q_\beta$) to `DobrushinPoincare`, bounds the Dobrushin interdependence entries via the Mean Value Theorem and $2u \le \cosh^2 u$ ($u \ge 0$) to prove $\rho(C_\beta) \le \kappa / (2(1 - \kappa)) \le \kappa \le 1 / 2$, and deduces Lemma 2.3 (`spectralGap_isingStarHeatBathScan_ge`) and Proposition 2.4 (`spectralGap_isingStarProjChain_ge`: $\mathrm{gap}(\overline{P_\beta}) \ge (1 - \kappa) / (2d) \ge 1 / (4d)$).
   - Proves Lemma 2.5: irreducibility, $\pi_\beta$-reversibility, primitivity, and positive semidefiniteness of $G P_\beta G$ and $\frac{1}{2}(P_\beta + G)$, orbit-restriction spectral gaps $\ge 1 / 2$ (`half_le_spectralGap_restrictChain_isingStarMultAvg`, `spectralGap_restrictChain_isingStarAddAvg`), projection identities $\overline{G P_\beta G} = \overline{P_\beta}$ and $\overline{\frac{1}{2}(P_\beta + G)} = \frac{1}{2}(\overline{P_\beta} + I)$, and disjoint-decomposition bounds `quarter_mul_spectralGap_isingStarProjChain_le_isingStarMultAvg` and `eighth_mul_spectralGap_isingStarProjChain_le_isingStarAddAvg`.
4. **Main Mixing-Time Theorem, Exponential-to-Polynomial Separation, and Frustrated Witness (`MainResults.lean`)**:
   - Proves Theorem 1.1 (`theorem_main` and component theorems `theorem_main_slowGap`, `theorem_main_slowMix`, `theorem_main_fastGap_mult`, `theorem_main_fastGap_add`, `theorem_main_fastMix_mult`, `theorem_main_fastMix_add`), the $\beta \ge 1$ exponential-to-polynomial mixing-time separation (`theorem_separation_lower`, `theorem_separation_upper_explicit`, `theorem_separation_polynomial_upper`, `theorem_separation`) with $c_* = \log \cosh(1 / 2) > 0$, and the computational-work separation (`theorem_work_separation_explicit`).
   - Constructs a concrete frustrated $d = 4$ signed leaf-coupling matrix `witnessStarK` with $\kappa(K) = 1 / 2$ and verifies all hypotheses and conclusions simultaneously (`witnessStar_joint_satisfaction`).

## Source-to-Lean Correspondence

| Paper Item (`torpid-to-rapid_v7.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Eqs. (1.1)–(1.4) (lines 55–101) | `Defs.lean` | `isingStarKappa`, `isingStarHamiltonian`, `isingStarPartition`, `isingStarGibbs`, `isingStarMetropolis`, `spinReversalMatrix`, `spinOrbitGibbs`, `isingStarMultAvg`, `isingStarAddAvg` |
| Sec. 1, Theorem 1.1 & Eqs. (1.5)–(1.10) (lines 102–141) | `MainResults.lean` | `theorem_main_slowGap`, `theorem_main_slowMix`, `theorem_main_fastGap_mult`, `theorem_main_fastGap_add`, `theorem_main_fastMix_mult`, `theorem_main_fastMix_add`, `theorem_main` |
| Sec. 1, Eq. (1.11) & work separation (lines 143–175, 590–596) | `MainResults.lean` | `isingStarSepConst`, `isingStarSepConst_pos`, `mul_log_cosh_le_log_cosh_mul`, `theorem_separation_lower`, `theorem_separation_upper_explicit`, `theorem_separation_polynomial_upper`, `theorem_separation`, `theorem_work_separation_explicit` |
| Sec. 2.1, Eqs. (2.1)–(2.3) (lines 184–222) | `Defs.lean` | `isingStarRelSpin`, `isingStarCentreRelEquiv`, `isingStarHamiltonian_eq_neg_add_rel`, `isingStarPartition_eq_two_mul_sum`, `isingStarProjDist`, `gibbsKernel_isingStarGibbs_isingStarRelSpin` |
| Sec. 2.1, Lemma 2.1 & Eqs. (2.4)–(2.5) (lines 224–248) | `Defs.lean` | `isingStarProjChain`, `isingStarProjChain_flip`, `isingStarProjChain_flipConfig`, `isingStarProjChain_eq_zero_of_ne`, `isingStarProjChain_self` |
| Sec. 2.2, Proposition 2.2 & Eqs. (2.7)–(2.8) (lines 263–368) | `SlowMixing.lean` | `isingStarInterpPartition`, `isingStarCentreCutFlow_le`, `spectralGap_isingStarMetropolis_le_ratio`, `isingStarInterpPartition_zero_le`, `isingStarInterp_expect_relSum_ge`, `isingStarInterpPartition_mul_cosh_pow_le`, `spectralGap_isingStarMetropolis_le` |
| Sec. 2.3, Lemma 2.3 & Eqs. (2.9)–(2.14) (lines 369–450) | `FastMixing.lean` | `isingStarHeatBathSite`, `isingStarHeatBathScan`, `isingStarHeatBathScan_flip`, `dobrushinMatrix_isingStarProjDist_le`, `perronRoot_dobrushinMatrix_isingStarProjDist_le`, `spectralGap_isingStarHeatBathScan_ge`, `one_div_two_mul_le_spectralGap_isingStarHeatBathScan` |
| Sec. 2.3, Proposition 2.4 & Eq. (2.15) (lines 452–474) | `FastMixing.lean` | `isingStarHeatBathScan_le_isingStarProjChain`, `spectralGap_isingStarProjChain_ge`, `one_div_four_mul_le_spectralGap_isingStarProjChain` |
| Sec. 2.4, Lemma 2.5 & Eqs. (2.16)–(2.17) (lines 476–544) | `FastMixing.lean` | `isIrreducible_isingStarMultAvg`, `isIrreducible_isingStarAddAvg`, `isReversibleMeasure_isingStarMultAvg`, `isReversibleMeasure_isingStarAddAvg`, `l2Inner_isingStarMultAvg_mulVec_nonneg`, `l2Inner_isingStarAddAvg_mulVec_nonneg`, `half_le_spectralGap_restrictChain_isingStarMultAvg`, `spectralGap_restrictChain_isingStarAddAvg`, `projChain_isingStarMultAvg`, `projChain_isingStarAddAvg`, `quarter_mul_spectralGap_isingStarProjChain_le_isingStarMultAvg`, `eighth_mul_spectralGap_isingStarProjChain_le_isingStarAddAvg` |
| Sec. 2.5, Eqs. (2.18)–(2.19) & stationary mass (lines 546–589) | `MainResults.lean` | `mixingTime_le_ceil_of_spectralGap_ge`, `le_mixingTime_of_spectralGap_le`, `log_inv_inf'_isingStarGibbs_le`, `half_mul_log_inv_inf'_isingStarGibbs_le` |

## Module Breakdown

| Module | Role |
|:--- |:--- |
| `Papers/arxiv-2609.15023/Defs.lean` | Spin carrier, Hamiltonian, Gibbs law, Metropolis & orbit kernels, projection chain (Lemma 2.1) |
| `Papers/arxiv-2609.15023/SlowMixing.lean` | Interpolated partition function, cut flow, and original spectral-gap upper bound (Prop. 2.2) |
| `Papers/arxiv-2609.15023/FastMixing.lean` | Projected heat-bath Dobrushin analysis (Lemma 2.3, Prop. 2.4) and group-averaged gaps (Lemma 2.5) |
| `Papers/arxiv-2609.15023/MainResults.lean` | Main mixing-time bounds (Theorem 1.1), exponential-to-polynomial separation, frustrated witness |
| `Papers/arxiv-2609.15023.lean` | Public umbrella module |
