# Bohr Phenomenon for Certain Integral Operators and Transforms in Complex Banach Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vasudevarao Allu, Raju Biswas, Rajib Mandal, and Hiroshi Yanagihara,
*Bohr phenomenon for certain integral operators and transforms in complex Banach spaces*
(`arXiv:2603.16369`).

## Formalization Notes

Formalization notes for Vasudevarao Allu, Raju Biswas, Rajib Mandal, and Hiroshi Yanagihara,
*Bohr phenomenon for certain integral operators and transforms in complex Banach spaces*
(`arXiv:2603.16369`, `P13_Allu_Biswas_Mandal_Yanagihara.tex`).

### 1. Theorem 2.2: Sphere-Constancy Hypothesis and Sharpness of $R(\beta)$

- **Location**: Section 2, Theorem 2.2, equations (2.6)–(2.10) (lines 263–311
  of `P13_Allu_Biswas_Mandal_Yanagihara.tex`).
- **Source statement**: For a complex Banach space $X$, $m \in \mathbb{N} \cup \{0\}$, $\beta > -m$,
  and a holomorphic mapping $F : B_X \to \overline{\mathbb{D}^n}$ with
  $F(z) = P_m(z) + \sum_{s=m+1}^\infty P_s(z)$, Theorem 2.2 assumes *both*:
  1. $\|P_m(z)\|_\infty$ is constant on the unit sphere $\partial B_X$, and
  2. $|(P_m)_j(z_0)| = \|P_m(z_0)\|_\infty$ for all $j \in \{1, \dots, n\}$ and $z_0 \in \partial B_X$,
  and concludes that $\sum_{s=m}^\infty \frac{\|P_s(z)\|_\infty}{\beta + s} \le \frac{r^m}{m + \beta}$
  for $\|z\| = r \le R(\beta)$, and that the radius $R(\beta)$ cannot be improved.
- **Note**: Whenever $\dim_{\mathbb{C}} X > 1$, $n \ge 1$, and $m \ge 1$, every scalar
  $m$-homogeneous polynomial on $X$ vanishes at some unit vector $z_1 \in \partial B_X$
  (`Complex.exists_mem_sphere_homogeneousTerm_eq_zero`). Combining $|(P_m)_j(z_1)| = \|P_m(z_1)\|_\infty$
  with constancy of $\|P_m(\cdot)\|_\infty$ on $\partial B_X$ therefore forces $P_m \equiv 0$ on $X$:
  - `Papers.arxiv_2603_16369.homogeneousTerm_eq_zero_of_const_norm_on_sphere` proves $P_m \equiv 0$
    under these hypotheses for any complex normed space $X$ with $1 < \mathrm{rank}_{\mathbb{C}} X$,
    $n \ge 1$, and $m \ge 1$.
  - Because $P_m \equiv 0$, the remaining tail series $\sum_{s=m+1}^\infty \frac{\|P_s(z)\|_\infty}{\beta + s}$
    satisfies the Bernardi majorant inequality on a strictly larger ball $\|z\| = r \le r_1$ for some
    $r_1 \in (R(\beta), 1)$, so $R(\beta)$ can be strictly improved under the literal hypotheses of
    Theorem 2.2 (`Papers.arxiv_2603_16369.exists_gt_bernardiBohrRadius_forall_const_sphere_le`,
    specialized on the complex Banach space $\mathbb{C}^2$ with $n = 2$, $m = 1$, $\beta = 1$ in
    `Papers.arxiv_2603_16369.counterexample_bernardi_const_sphere_fin2`).
  - In addition, the sharpness witness $F_2(z) = f(l_{z_0}(z))\,u$ with
    $f(t) = t^m (\lambda - t)/(1 - \lambda t)$ ($\lambda \in (0, 1)$) used in lines 294–310 has
    $\|P_m(w)\|_\infty = \lambda |l_{z_0}(w)|^m$, which takes the value $\lambda > 0$ at $z_0$ and
    vanishes on $\ker(l_{z_0}) \cap \partial B_X \neq \emptyset$ when $\dim_{\mathbb{C}} X > 1$, so it
    does not satisfy the sphere-constancy assumption
    (`Papers.arxiv_2603_16369.not_const_sphere_bernardi_paper_witness_fin2`).
- **Resolution in formalization**: The proof of the upper bound (2.6) (lines 273–293) works
  ray-by-ray for each fixed $z_0 \in \partial B_X$ and never uses constancy of $\|P_m(\cdot)\|_\infty$
  across $\partial B_X$. Dropping that unused hypothesis retains both the upper bound and the exact
  extremal witness $F_2$, yielding the sharp theorem formalized in
  `Papers.arxiv_2603_16369.banachBernardiMajorant_le` and
  `Papers.arxiv_2603_16369.exists_banachBernardiMajorant_gt` (together with the scaled version
  `Papers.arxiv_2603_16369.banachBernardiScaledMajorant_le`). When $m = 0$ or
  $\dim_{\mathbb{C}} X = 1$, constancy of $\|P_m(\cdot)\|_\infty$ on $\partial B_X$ holds
  automatically and the two statements coincide.

## Source & Attribution

- **Title**: *Bohr phenomenon for certain integral operators and transforms in complex Banach spaces*
- **Author(s)**: Vasudevarao Allu, Raju Biswas, Rajib Mandal, Hiroshi Yanagihara
- **Copyright**: Copyright © 2026 Vasudevarao Allu, Raju Biswas, Rajib Mandal, Hiroshi Yanagihara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.16369 (`arXiv:2603.16369v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, identities, lemmas, and theorems compiled in `P13_Allu_Biswas_Mandal_Yanagihara.tex` (`arXiv:2603.16369`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no extra axioms, and no external `megatheorem` dependencies.

Specifically, the formalization covers:

1. **Infinite-dimensional complex holomorphy foundation** (`PaperLib.Analysis.Complex.BanachHolomorphy.Basic`): Hartogs–Mujica equivalence of complex Fréchet differentiability and complex analyticity on open sets in arbitrary complex normed spaces into complex Banach spaces, homogeneous Taylor polynomial expansions $P_s(F)(z) = (s!)^{-1} D^s F(0)(z, \dots, z)$ converging unconditionally on open balls and uniformly on concentric subballs, Cauchy homogeneous estimates, Hahn–Banach unit norming sets $T(x)$, and existence of unit-sphere zeros for positive-degree scalar homogeneous polynomials whenever $\dim_{\mathbb{C}} X > 1$.
2. **One-variable operators, polydiscs, and Lemma 2.1** (`Papers.arxiv_2603_16369.Preliminaries`): open polydiscs, unit polydiscs, distinguished boundaries, the Dai–Pan higher-order Schwarz–Pick and Wiener bounds, and the disk Cesàro, Bernardi, discrete Fourier transform, and $\beta$-Cesàro operators with their integral representations and binomial–Gamma identities. (The classical disk Bohr theorem recalled in Section 1 is provided by `PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius`.)
3. **Scalar Bohr radii and sharpness engines** (`Papers.arxiv_2603_16369.BohrRadii`): unique positive root characterizations on $(0, 1)$, sign trichotomies, numerical enclosure $0.5335 < R < 0.5336$ for the Cesàro Bohr radius (analyzing the function $G_1(r) = 3(1 - r)\log\frac{1}{1 - r} - 2r$ illustrated in the paper's Figure 1), quadratic majorant bounds, and Möbius sharpness estimates for all four operators.
4. **Disk and Banach–polydisc Bohr theorems** (`Cesaro`, `Bernardi`, `DiscreteFourier`, `BetaCesaro`): sharp Bohr-type inequalities on the unit disk (Theorems A, B, C, and D) and on the unit ball $B_X$ of an arbitrary complex normed space $X$ for holomorphic mappings $F : B_X \to \overline{\mathbb{D}^n}$ (Theorems 2.1, 2.2, 2.3, and 2.4), together with explicit non-vacuity witnesses on the infinite-dimensional Hilbert space $\ell^2(\mathbb{N}; \mathbb{C})$.

### Statement Discrepancy Note (Theorem 2.2)

As documented in `## Formalization Notes`, the literal statement of Theorem 2.2 assumes both $|(P_m)_j(z_0)| = \|P_m(z_0)\|_\infty$ on $\partial B_X$ and constancy of $\|P_m(\cdot)\|_\infty$ on $\partial B_X$. Whenever $\dim_{\mathbb{C}} X > 1$, $n \ge 1$, and $m \ge 1$, these two hypotheses together force $P_m \equiv 0$, so the Bernardi majorant inequality extends strictly past $R(\beta)$ and the sharpness claim fails under the literal hypotheses. The proof of the upper bound never uses sphere constancy; dropping that unused assumption yields the sharp theorem (`banachBernardiMajorant_le` and `exists_banachBernardiMajorant_gt`), and `Bernardi.lean` additionally provides compiling counterexamples under the literal hypotheses (`homogeneousTerm_eq_zero_of_const_norm_on_sphere`, `exists_gt_bernardiBohrRadius_forall_const_sphere_le`, `counterexample_bernardi_const_sphere_fin2`, and `not_const_sphere_bernardi_paper_witness_fin2`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2603_16369.lean` | Umbrella module re-exporting all paper modules |
| `Papers/arxiv_2603_16369/Preliminaries.lean` | Polydiscs, distinguished boundaries, Lemma 2.1, 1D Cesàro/Bernardi/DFT/$\beta$-Cesàro operators and identities (equations (1.2)–(1.9)) |
| `Papers/arxiv_2603_16369/BohrRadii.lean` | Unique existence, sign properties, quadratic majorants, and Möbius sharpness for `cesaroBohrRadius`, `bernardiBohrRadius`, $1/3$, and `betaCesaroBohrRadius` |
| `Papers/arxiv_2603_16369/Cesaro.lean` | Theorem A, Banach–polydisc Cesàro majorant, Theorem 2.1, and $\ell^2(\mathbb{N}; \mathbb{C})$ witness |
| `Papers/arxiv_2603_16369/Bernardi.lean` | Theorem B, Banach–polydisc Bernardi majorant, amended Theorem 2.2, sphere-constancy counterexamples, and $\ell^2(\mathbb{N}; \mathbb{C})$ witness |
| `Papers/arxiv_2603_16369/DiscreteFourier.lean` | Theorem C, Banach–polydisc discrete Fourier transform majorant, Theorem 2.3, and $\ell^2(\mathbb{N}; \mathbb{C})$ witness |
| `Papers/arxiv_2603_16369/BetaCesaro.lean` | Theorem D, Banach–polydisc $\beta$-Cesàro majorant, Theorem 2.4, and $\ell^2(\mathbb{N}; \mathbb{C})$ witness |
| `PaperLib/Analysis/Complex/BanachHolomorphy/Basic.lean` | Shared library module: Hartogs–Mujica analyticity, homogeneous Taylor polynomials on balls, Hahn–Banach unit norming sets, and projective sphere zeros |

Upstream shared library modules reused directly:
- `PaperLib.Analysis.Complex.BohrPhenomenon.Basic` (`Complex.IsDiskSchur`, `Complex.diskMoebiusSub`, `Complex.taylorCoeffZero`, Wiener and Dai–Pan estimates)
- `PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius` (classical disk Bohr theorem, eq. (1.1))
- `TauCeti.Analysis.Analytic.Binomial` (generalized multichoose binomial power series)

## Source-to-Lean Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2603_16369`.

| Paper item (`P13_Allu_Biswas_Mandal_Yanagihara.tex`) | Lean declaration(s) |
|:--- |:--- |
| Classical Bohr inequality (1.1) | `Complex.IsDiskSchur.bohrMajorantSum_le_one`, `Complex.exists_isDiskSchur_one_lt_bohrMajorantSum` (`PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius`) |
| Cesàro operator & bound (1.2) | `cesaroDiskOp`, `cesaroDiskOp_eq_integral`, `cesaroDiskMajorant`, `norm_cesaroDiskOp_le` (`Preliminaries`) |
| Theorem A | `cesaroDiskMajorant_le`, `cesaroDiskMajorant_le_integral`, `exists_isDiskSchur_cesaroDiskMajorant_gt` (`Cesaro`) |
| Bernardi operator (1.3) | `bernardiDiskOp`, `bernardiDiskOp_eq_tsum`, `bernardiDiskMajorant` (`Preliminaries`) |
| Theorem B | `bernardiDiskMajorant_le`, `exists_isDiskSchur_bernardiDiskMajorant_gt` (`Bernardi`) |
| Discrete Fourier transform (1.4) | `discreteFourierTransform`, `dftDiskOp`, `dftDiskOp_eq_tsum_discreteFourierTransform`, `dftDiskMajorant` (`Preliminaries`) |
| Theorem C | `dftDiskMajorant_le`, `exists_isDiskSchur_dftDiskMajorant_gt` (`DiscreteFourier`) |
| $\beta$-Cesàro operator & identities (1.5)–(1.9) | `betaCesaroWeight`, `gamma_ratio_eq_sum_betaCesaroWeight`, `betaCesaroDiskOp`, `betaCesaroDiskOp_eq_integral`, `tsum_inv_succ_mul_betaCesaroWeight_eq`, `tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_eq`, `tsum_inv_succ_mul_sum_range_betaCesaroWeight_eq` (`Preliminaries`) |
| Theorem D | `betaCesaroDiskMajorant_le`, `betaCesaroDiskMajorant_le_integral`, `exists_isDiskSchur_betaCesaroDiskMajorant_gt` (`BetaCesaro`) |
| Polydiscs & distinguished boundary | `polydisc`, `unitPolydisc`, `unitPolydisc_eq_ball`, `closure_unitPolydisc_eq_closedBall`, `distinguishedBoundary`, `distinguishedBoundary_subset_frontier` (`Preliminaries`) |
| Homogeneous expansions (1.10) & $T(x)$ | `Complex.analyticOnNhd_iff_differentiableOn_of_completeSpace`, `Complex.homogeneousTerm`, `Complex.hasSum_homogeneousTerm_on_ball`, `Complex.tendstoUniformlyOn_sum_homogeneousTerm`, `Complex.unitNormingSet`, `Complex.unitNormingSet_nonempty` (`PaperLib.Analysis.Complex.BanachHolomorphy.Basic`) |
| Lemma 2.1 | `norm_iteratedDeriv_div_factorial_le_and_norm_taylorCoeffZero_le` (`Preliminaries`) |
| Theorem 2.1, eqs. (2.1)–(2.5) | `banachCesaroMajorant`, `banachCesaroMajorant_le`, `banachCesaroMajorant_le_integral`, `exists_banachCesaroMajorant_gt`, `exists_infiniteDim_hilbert_cesaro_witness` (`Cesaro`) |
| Theorem 2.2, eqs. (2.6)–(2.10) | `banachBernardiMajorant`, `banachBernardiMajorant_le`, `banachBernardiScaledMajorant_le`, `exists_banachBernardiMajorant_gt`, `homogeneousTerm_eq_zero_of_const_norm_on_sphere`, `exists_gt_bernardiBohrRadius_forall_const_sphere_le`, `counterexample_bernardi_const_sphere_fin2`, `not_const_sphere_bernardi_paper_witness_fin2`, `exists_infiniteDim_hilbert_bernardi_witness` (`Bernardi`) |
| Theorem 2.3, eqs. (2.11)–(2.13) | `banachDftMajorant`, `banachDftMajorant_le`, `exists_banachDftMajorant_gt`, `exists_infiniteDim_hilbert_dft_witness` (`DiscreteFourier`) |
| Theorem 2.4, eqs. (2.14)–(2.18) | `banachBetaCesaroMajorant`, `banachBetaCesaroMajorant_le`, `banachBetaCesaroMajorant_le_integral`, `exists_banachBetaCesaroMajorant_gt`, `exists_infiniteDim_hilbert_betaCesaro_witness` (`BetaCesaro`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2603_16369
```
