# Localized Centered Second-Chaos Operators (`arXiv:2606.26065v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guangqian Zhao, *Localized Centered Second-Chaos Operators*
(`arXiv:2606.26065v1`, `zgq123456.tex`).

All declarations live in `namespace Papers.arxiv_2606_26065` and are exported through the root
module [`Papers/arxiv_2606_26065.lean`](Papers/arxiv_2606_26065/).

## Source & Attribution

- **Title:** Localized Centered Second-Chaos Operators
- **Author:** Guangqian Zhao
- **Identifier:** `arXiv:2606.26065v1` — https://arxiv.org/abs/2606.26065
- **Source license:** CC0 1.0 Universal Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode), provided as-is without warranties
  of any kind.
- **Adaptation notice:** This directory contains an AI-generated Lean 4 formalization adapted from
  the source paper. No endorsement by the original author is implied.

## Module Overview

| Module | Contents |
| --- | --- |
| `Defs.lean` | Dyadic scales & admissibility (`eq:dyadic-set`), smooth cutoffs, Galerkin multipliers, soft-incidence kernels, normalized `C^K` symbol norm (`eq:symbol-norm`), base kernel (`eq:base-kernel`), completed Hilbert tensors & four flattenings (`eq:F1-def`–`eq:F4-def`), covariance pullback (`eq:pullback`), finite-rank centered chaos blocks (`eq:dec-block`, `eq:wick-block`), dyadic sequence norms (`eq:Xspace`, `eq:Yspace`), block profile (`eq:a-eps`), and Sobolev–Besov majorants (`eq:SH`, `eq:SB`). |
| `SchattenFlattenings.lean` | Schatten interpolation, two-sided ideal bound, unitary regrouping & unimodular invariance (`lem:operator-ideal`), finite compression (`lem:finite-compression`), and covariance/Bessel transfer (`lem:bessel`). |
| `SoftIncidence.lean` | Continuous soft-incidence Schur fibers (`lem:soft-schur`), four operator-norm flattening bounds (`prop:op-flat`), common Hilbert–Schmidt bound (`lem:HS`), and Schatten $\mathfrak{S}_r$ bounds (`prop:Schatten`). |
| `OrderZeroAmplitude.lean` | Normalized periodic Fourier expansion and $\ell^1$ coefficient bound for `C^K` ($K > 4d$) amplitudes (`lem:fourier-exp`). |
| `SymbolFlattening.lean` | Order-zero amplitude Schatten stability (`cor:symbol-flat`), Galerkin-truncated base kernel flattenings, and the Hilbert-tensor $L^2$ bridge. |
| `WickDecoupling.lean` | Banach-valued order-two Gaussian decoupling for Wick squares (`lem:wick-decoupling`) and orthonormal isonormal Gaussian law identities. |
| `MatrixSchattenNCK.lean` | Real-Gaussian rectangular matrix non-commutative Khintchine inequality ($2 \le r$) and block Schatten identities. |
| `FourFlatteningChaos.lean` | Finite-rank four-flattening second-chaos inequality (`thm:four-abstract`, finite-rank core). |
| `CompactOperatorExtension.lean` | Separability and completeness of $\mathcal{K}(\mathcal{C}, \mathcal{E})$, finite-rank exhaustions, flattening algebra, and left-leg symmetrization. |
| `FourFlatteningExtension.lean` | Continuous extension of `thm:four-abstract` to general Schatten flattenings in $L^p(\Omega; \mathcal{K}(\mathcal{C}, \mathcal{E}))$ (decoupled case). |
| `WickChaosExtension.lean` | Extension of `thm:four-abstract` to completely Wick-centered same-family second-chaos operators (`eq:wick-block`). |
| `SecondChaosClosure.lean` | Closed centered second Wiener chaos submodules (`wickSecondChaosSubmodule`, `decoupledSecondChaosSubmodule`), correspondence with `wienerChaosSubmodule _ 2`, centering/orthogonality, and Volterra closure. |
| `TimeChaining.lean` | Two-parameter Banach-valued dyadic chaining on $\Delta_T$ (`lem:time-lift`), modification uniqueness, and finite-supremum $L^p$ control. |
| `TimeLiftSetup.lean` | Pullback three-term telescope, `LocalizedTimeModel`, `TimeRegularityAssumption` (`ass:time`), `GalerkinFiniteStateCondition`, and shell stabilization. |
| `TimeLiftStateBounds.lean` | Fixed-time and $\theta$-Hölder increment $L^{p_0}$ bounds for decoupled and Wick-centered blocks via pullback flattenings. |
| `TimeLiftPaths.lean` | Canonical $(p, \varepsilon)$-independent continuous-time block modifications `decoupledBlockPath` and `wickBlockPath`. |
| `TimeLiftBlock.lean` | Uniform centered dyadic block $L^p$ bounds, finite-state $\sup_\Lambda$ maximal bounds (`thm:block`, `eq:block-bound`), and pointwise second-chaos closure. |
| `TimeLiftCutoffTelescope.lean` | Cutoff-difference base flattening and three-term pullback telescope estimates. |
| `TimeLiftCutoffConv.lean` | Fixed-triple $L^p(\Omega; C(\Delta_T; \mathcal{L}))$ cutoff convergence (`thm:block`, `eq:fixed-block-conv`). |
| `DyadicSpaces.lean` | Complete Banach spaces `DyadicSourceSpace` ($\mathbb{X}_T^\sigma$) and `DyadicTargetSpace` ($\mathbb{Y}_T^{\beta,\zeta}$), Volterra block integrals, finite-shell CLMs, and $L^p$ Minkowski estimates. |
| `FiniteShellRandom.lean` | Strongly measurable random finite-shell Volterra operators and $L^p$ subset tail estimates. |
| `BorelCantelliAssembly.lean` | Dyadic first Borel–Cantelli device (`lem:dyadic-BC-device`) and deterministic full-series Volterra assembly. |
| `DyadicAssembly.lean` | Generic $p$-independent $L^p$ assembly engine, cutoff convergence, and second-chaos closure. |
| `LpAssembly.lean` | Concrete decoupled and Wick-centered $L^p$ assembly (`lem:measurable-assembly`, `thm:Lp-assembly`). |
| `PathwiseConvergence.lean` | Simultaneous pathwise block bound (`lem:BC`) and full-sequence pathwise cutoff convergence (`thm:pathwise`). |
| `PowerLawSummability.lean` | Power-law Sobolev–Besov summability (`prop:power-law`), paracontrolled smoothing window (`cor:lambda-window`), and window nonemptiness. |
| `ParacontrolledBridge.lean` | Physical cutoff Fourier kernel $k = \widehat{\varphi} \in L^1 \cap L^2$, localized Bony block equivalence (`eq:pc-equals-B`), Besov/Sobolev norm identifications, and explicit exponent intervals (`eq:pc-intervals`–`eq:pc-equal-gain`). |
| `MainTheorems.lean` | Main theorem (`thm:final`), condensed introduction theorem (`thm:intro-main`), near-output paracontrolled application (`cor:paracontrolled-app`), and an unconditional non-degenerate $d = 3$ joint-hypothesis witness. |

## Paper-to-Lean Correspondence

| Paper Item | Source Label | Source (`zgq123456.tex`) | Lean Declaration(s) in `Papers.arxiv_2606_26065` | Module | Scope | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Theorem 1.1 | `thm:intro-main` | L177–195 | `decoupledLocalizedChaos_intro_main`, `wickLocalizedChaos_intro_main` | `MainTheorems.lean` | Full | Both independent-leg and Wick-centered cases |
| Lemma 2.1 | `lem:operator-ideal` | L399–416 | `schatten_gauge_rpow_le_opNorm_mul_hilbertSchmidt`, `schatten_gauge_comp_comp_le`, `hilbertSchmidtNorm_flattening_invariant`, `schatten_gauge_unimodular_mul_eq` | `SchattenFlattenings.lean` | Full | Parts (i)–(iii) |
| Lemma 2.2 | `lem:finite-compression` | L423–436 | `tendsto_flattening_finiteCompression` | `SchattenFlattenings.lean` | Full | All four flattenings in $\mathfrak{S}_r$ |
| Lemma 2.3 | `lem:wick-decoupling` | L448–457 | `eLpNorm_wickSquare_le_decoupled` | `WickDecoupling.lean` | Full | Separable Banach-valued decoupling |
| Theorem 2.4 | `thm:four-abstract` | L463–471 | `eLpNorm_opNorm_finiteRankDecoupledChaos_le`, `eLpNorm_opNorm_decoupledChaos_le`, `eLpNorm_opNorm_wickChaos_le` | `FourFlatteningChaos.lean`, `FourFlatteningExtension.lean`, `WickChaosExtension.lean` | Full | Finite-rank and general $\mathfrak{S}_r$ extension |
| Lemma 2.5 | `lem:bessel` | L552–565 | `max_schatten_flattening_pullback_le`, `max_opNorm_flattening_pullback_le` | `SchattenFlattenings.lean` | Full | $2 \le r \le \infty$ |
| Lemma 2.6 | `lem:soft-schur` | L598–620 | `softSchur_F1_fiber_bound`, `softSchur_F2_fiber_bound`, `softSchur_F3_first_fiber_bound`, `softSchur_F3_second_fiber_bound`, `*_swap`, `softSchur_F4_*` | `SoftIncidence.lean` | Full | Direct and swapped high-frequency variables |
| Proposition 2.7 | `prop:op-flat` | L632–646 | `opNorm_modelF1_le`, `opNorm_modelF2_le`, `opNorm_modelF3_add_F4_le` | `SoftIncidence.lean` | Full | All four operator-norm bounds |
| Lemma 2.8 | `lem:HS` | L693–701 | `hilbertSchmidtNorm_modelF_le` | `SoftIncidence.lean` | Full | Common $\mathfrak{S}_2$ bound |
| Proposition 2.9 | `prop:Schatten` | L714–728 | `schatten_modelF1_le`, `schatten_modelF2_le`, `schatten_modelF3_add_F4_le` | `SoftIncidence.lean` | Full | $2 \le r < \infty$ |
| Lemma 2.10 | `lem:fourier-exp` | L737–753 | `normalized_fourier_expansion_l1_bound`, `normalized_real_fourier_expansion` | `OrderZeroAmplitude.lean` | Full | $K > 4d$ |
| Corollary 2.11 | `cor:symbol-flat` | L766–775 | `schatten_symbolF1_le`, `schatten_symbolF2_le`, `schatten_symbolF3_add_F4_le`, `schatten_symbolFlattening_le` | `SymbolFlattening.lean` | Full | With normalized `symbolNorm` factor |
| Assumption 3.1 | `ass:time` | L788–813 | `TimeRegularityAssumption`, `GalerkinFiniteStateCondition`, `rhoGalerkinPair_finite_states` | `TimeLiftSetup.lean` | Full | $C^\theta$ increments, absorption, convergence, finite-state stabilization |
| Lemma 3.2 | `lem:time-lift` | L818–832 | `twoParam_banach_chaining`, `twoParam_banach_chaining_of_memLp` | `TimeChaining.lean` | Full | Continuous modification and $L^p$ supremum bound |
| Theorem 3.3 | `thm:block` | L842–861 | `exists_decoupledBlock_eLpNorm_le`, `exists_wickBlock_eLpNorm_le`, `exists_decoupledBlock_iSup_eLpNorm_le`, `exists_wickBlock_iSup_eLpNorm_le`, `tendsto_decoupledBlockPath_cutoff`, `tendsto_wickBlockPath_cutoff` | `TimeLiftBlock.lean`, `TimeLiftCutoffConv.lean` | Full | Uniform, maximal, and fixed-block $L^p$ convergence |
| Lemma 3.4 | `lem:measurable-assembly` | L965–973 | `aestronglyMeasurable_finiteShellVolterraRandom`, `stronglyMeasurable_decoupledAssembledOp`, `measurable_norm_decoupledAssembledOp`, `stronglyMeasurable_wickAssembledOp`, `measurable_norm_wickAssembledOp` | `FiniteShellRandom.lean`, `DyadicAssembly.lean`, `LpAssembly.lean` | Full | Strong measurability and $L^p$ Cauchy exhaustion |
| Theorem 3.5 | `thm:Lp-assembly` | L989–1013 | `decoupledAssembledOp_Lp_assembly`, `decoupledAssembledOp_tendsto_cutoff`, `wickAssembledOp_Lp_assembly`, `wickAssembledOp_tendsto_cutoff` | `LpAssembly.lean` | Full | Uniform $L^p$ bound and $L^p$ cutoff convergence |
| Lemma 3.6 | `lem:dyadic-BC-device` | L1056–1070 | `dyadic_borel_cantelli_device`, `dyadic_borel_cantelli_device_measurable`, `dyadic_borel_cantelli_device_nonneg` | `BorelCantelliAssembly.lean` | Full | No independence assumption |
| Lemma 3.7 | `lem:BC` | L1077–1089 | `decoupledBlockPath_simultaneous_bound`, `wickBlockPath_simultaneous_bound` | `PathwiseConvergence.lean` | Full | Full-probability event $\Omega_*$ |
| Theorem 3.8 | `thm:pathwise` | L1120–1144 | `decoupledPathwiseOp_pathwise_convergence`, `wickPathwiseOp_pathwise_convergence` | `PathwiseConvergence.lean` | Full | Pathwise bound, full-sequence convergence, second-chaos closure |
| Proposition 3.9 | `prop:power-law` | L1159–1178 | `sobolevMajorant_add_besovMajorant_lt_top` | `PowerLawSummability.lean` | Full | Strict power-law window |
| Corollary 3.10 | `cor:lambda-window` | L1201–1217 | `exists_eps_sobolevMajorant_add_besovMajorant_lt_top_of_lambda_window`, `nonempty_lambda_window_iff` | `PowerLawSummability.lean` | Full | Reparametrization $\beta = s - \lambda$, $\zeta = \sigma - \lambda$ |
| Theorem 3.11 | `thm:final` | L1224–1251 | `decoupledLocalizedChaos_final`, `wickLocalizedChaos_final` | `MainTheorems.lean` | Full | Items (i) and (ii), decoupled and Wick-centered |
| Corollary 3.12 | `cor:paracontrolled-app` | L1273–1330 | `paracontrolled_nearOutput_decoupled`, `paracontrolled_nearOutput_wick`, `paracontrolled_nearOutput_model_gains`, `paracontrolled_nearOutput_equal_gain` | `MainTheorems.lean`, `ParacontrolledBridge.lean` | Full | Localized Bony equivalence, Besov/Sobolev identification, model & equal-gain windows |
| Non-vacuity witness | — | — | `exists_nondegenerate_localizedTimeModel_witness` | `MainTheorems.lean` | Witness | Explicit non-degenerate $d = 3$, $K = 13$, $T = 1$, $\Gamma = 3$, $\lambda = 1$, $s = \sigma = 1/2$ realization |

## Formalization Notes

None.
