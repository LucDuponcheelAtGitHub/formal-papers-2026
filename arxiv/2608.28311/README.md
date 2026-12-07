# Formalization of `arXiv:2608.28311v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`sorry`-free) formalization of:

> Sheng-Hong Lai, Jen-Chi Lee, and Yi Yang,  
> *Scattering Equations as the lowest order $K$-identities in the calculation of Stringy Scaling of Hard String Scattering Amplitudes*,  
> `arXiv:2608.28311v2` (compiled TeX source: `DK_identity_fixed__1_.tex`).

All declarations live in `namespace Papers.arxiv_2608_28311` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Scattering Equations as the lowest order $K$-identities in the calculation of Stringy Scaling of Hard String Scattering Amplitudes*
- **Author(s)**: Sheng-Hong Lai, Jen-Chi Lee, Yi Yang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.28311 (`arXiv:2608.28311v2`); arXiv hep-th (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2608_28311/Defs.lean` | Sections 2–6 | `TauCeti.lorentzForm`-backed `lorentzBilinReal`, field-generic `minkowskiBilin`, `mandelstam`, `kVec`, `dkVec`, `dkVecIter`, `scatteringEq`, `kIdentityLHS`, `kFun`, `kReg`, `gFun`, `offShellMatrix`, `OnePoint` finite-chart helper `affineCoord`, and real saddle-point potentials (`saddlePotential`, `saddlePotentialOrdered`, `saddlePotentialGF`). |
| `Papers/arxiv_2608_28311/OffShellKIdentities.lean` | Sections 2–3 | Partial-fraction identity, off-shell linear relation $I_p = \sum_{i \ne p} \frac{2}{x_p - x_i}\mathcal{E}_i$, matrix and $n=5$ forms, on-shell vanishing, coordinate derivatives of the real saddle-point potentials, and the $4$-point hard-scattering-limit calculation (including $\tau = -t/s = \sin^2(\phi/2)$) on `lorentzBilinReal`. |
| `Papers/arxiv_2608_28311/StringScaling.lean` | Section 4 | Solid angles `omegaVec` and `solidAngle`, counterexample and sharp repairs for Eq. (4.5), $26$-dimensional embedding `embedMinkowski`, transverse polarization basis `transverseBasis` ($K_2^{T_j} = K_2 \cdot e^{T_j}$), ZNS vs. saddle-point amplitude ratio derivation of the $K$-identity under Eq. (4.6)–(4.9), $n=6, r=3$ illustration and $\arctan$ angle recovery, and stringy-scaling deficit $\dim\mathcal{M}_1 = (r+1)(2n-r-6)/2$. |
| `Papers/arxiv_2608_28311/ComplexGKI.lean` | Section 5 | Worldsheet identity $K(z)^2 = \sum_i k_i^2/(z-z_i)^2 + G(z)$, iterated-derivative Leibniz formulas for `kReg`, Laurent/Taylor series and remainder bounds, and the infinite tower of off-shell and on-shell generalized $K$-identities (`m ≥ 0` and `m = 0, 1, 2`). |
| `Papers/arxiv_2608_28311/BezoutBound.lean` | Section 6 | Self-contained graded Hilbert-function Bézout bound `card_minimalPrimes_le_bezout` over arbitrary fields built on `Ideal.homogenization` (`TauCeti`) and Krull dimension. |
| `Papers/arxiv_2608_28311/MobiusSymmetry.lean` | Section 6 | Three Möbius Ward identities, Vandermonde reduction to $n-3$ scattering equations, canonical `OnePoint` (`GL(2)`/`PSL(2)`) covariance and $3$-point gauge fixing, Dolan–Goddard multivariate polynomials with general-$n$ affine Bézout finiteness and $(n-3)!$ upper bound under Jacobian nonsingularity, and exact solution counts for $n=4$ ($1$) and $n=5$ ($2$). |
| `Papers/arxiv_2608_28311/CHYFormalism.lean` | Sections 2 & 6 | Worldsheet Cauchy contour integral and `TauCeti.Contour.residue` extraction (with counterexample and $(2\pi i)^{-1}$ repair for Eq. (6.2)), worldsheet null-cone equivalence $P^2(w) = 0 \iff \forall i,\, \mathcal{E}_i = 0$, $\mathrm{PSL}(2,\mathbb{R})$/$\mathrm{PSL}(2,\mathbb{C})$ gauge-fixing bridge on `OnePoint` to `saddlePotentialGF`, and concrete joint non-vacuity witnesses (`n = 4`, `n = 5`, and `n = 6, r = 3`). |
| `Papers/arxiv_2608_28311.lean` | All | Root module importing and re-exporting all seven component modules. |

## Theorem & Equation Correspondence

- **Saddle-Point Potentials & $n$-Point Off-Shell/On-Shell $K$-Identities (Sections 2–3)**:
  - Eqs. (2.1)–(2.4): `saddleLambda`, `saddlePotential`, `saddlePotentialOrdered`, `saddlePotentialGF`, `hasDerivAt_saddlePotential_coord`, `saddlePotential_crit_iff_scatteringEq_zero`, `hasDerivAt_saddlePotentialGF_coord`, `saddlePotentialGF_crit_iff_reducedScatteringEq_zero`, `saddlePotentialGF_interior_crit_iff_forall_reducedScatteringEq_zero`.
  - Eqs. (3.1)–(3.4) ($4$-point HSL): `fourPointHSLMomenta`, `fourPointHSLMomenta_sum_eq_zero`, `fourPointHSLMomenta_null`, `fourPointHSL_mandelstam_01`, `fourPointHSL_mandelstam_12`, `fourPointHSL_mandelstam_02`, `fourPointTau_eq_neg_t_div_s`, `fourPointSaddlePoint_iff`, `fourPoint_kIdentity`, `fourPointSaddlePotentialGF_crit_and_kIdentity`.
  - Eqs. (3.5)–(3.15) ($n$-point proof & $n=5$ matrix): `partial_fraction_sub`, `kIdentityLHS_eq_sum_pairs_massless`, `offShell_kIdentity_eq`, `onShell_kIdentity`, `offShell_kIdentity_matrix`, `offShellMatrix_five_eq`, `offShell_kIdentity_matrix_five`.
- **String Theory Ratio Derivation & Stringy Scaling (Section 4)**:
  - Solid angles & masslessness (Eqs. (4.2), (4.4)–(4.5)): `omegaVec_sq_sum_eq_one`, `omegaVec_three_eq`, `solidAngle_erratum_counterexample`, `solidAngle_sq_sum_sub_one_eq_one`, `solidAngle_sq_sum_r_succ_eq_one`, `solidAngle_sq_sum_min_eq_one`, `hssaMomenta_null`, `embedMinkowski_lorentzBilinReal`, `embedMinkowski_hssaMomenta`.
  - Transverse basis, amplitude ratios & $K$-identities (Eqs. (4.3), (4.6)–(4.9)): `transverseBasis`, `lorentzBilinReal_transverseBasis`, `znsRatio`, `saddlePointAmplitude`, `saddlePointRatio`, `saddlePointAmplitude_div_leading`, `transverse_sq_sum_of_zns_eq_saddleRatio`, `kIdentity_from_string_ratios`, `hssa_gf_kIdentity_from_string_ratios`, `ratios_eq_of_c1`, `sq_sum_of_c1`.
  - $n=6, r=3$ example & scaling dimension (Eqs. (4.8)–(4.12)): `sixPoint_ratios_eq_of_c1`, `sixPoint_sq_sum_of_c1`, `sixPoint_theta0_arctan_eq`, `sixPoint_theta1_arctan_eq`, `sixPoint_kIdentity_of_c1`, `stringyScalingDim`, `two_dvd_stringyScalingNumerator`, `kinematic_dof_deficit`, `stringyScalingDim_four_one`, `stringyScalingDim_six_three`.
- **Worldsheet Generating Functions & Generalized $K$-Identities (Section 5)**:
  - Worldsheet expansions: `kFun_sq_eq`, `kFun_sq_eq_gFun_of_null`, `hasSum_kReg_taylor`, `hasSum_kFun_laurent`, `kFun_laurent_five_term`, `norm_kRegRem_le`, `kFun_sq_laurent_five_term`, `hasSum_kFun_sq_laurent`, `hasSum_gFun_laurent`.
  - Infinite off-shell & on-shell GKI tower: `gkiLHS`, `gkiLHS_zero`, `gkiLHS_one`, `gkiLHS_two`, `iteratedDeriv_bilin_kReg_eq`, `gkiLHS_eq_iteratedDeriv_pure`, `offShell_gki`, `offShell_gki_analytic`, `offShell_gki_iteratedDeriv`, `offShell_gki_iteratedDeriv_normed`, `onShell_gki`, `offShell_gki_zero`, `offShell_gki_one`, `offShell_gki_two`, `onShell_gki_zero`, `onShell_gki_one`, `onShell_gki_two`, `pole_coeffs_and_gki_eq_zero_of_kFun_sq_eventually_zero`.
- **CHY Formalism, Möbius Reduction & Solution Counting (Section 6)**:
  - Möbius symmetry & Vandermonde reduction on `OnePoint`: `sum_scatteringEq_eq_zero`, `sum_mul_scatteringEq_eq_zero`, `sum_sq_mul_scatteringEq_eq_zero`, `scatteringEq_eq_zero_of_compl_triple`, `forall_scatteringEq_eq_zero_iff_compl_triple`, `coe_gl2_smul_sub`, `affineCoord_gl2_mul_smul`, `onePoint_smul_castSucc_ne_infty`, `gl2_smul_inj_of_coe_eq`, `scatteringEq_gl2_smul`, `scatteringEq_gl2_smul_eq_zero_iff`, `scatteringEq_psl2_smul`, `exists_gl2_gauge_fix_zero_one`, `exists_gl2_triple_smul`, `exists_sl2_real_gauge_fix_zero_one`, `exists_sl2_complex_gauge_fix_zero_one`, `reducedScatteringEq_gl2_smul_last_eq`, `forall_scatteringEq_eq_zero_iff_gaugeFixed_interior`.
  - Dolan–Goddard polynomials, Bézout upper bound & exact counts: `card_minimalPrimes_le_bezout`, `scatteringPoly_eq_pair_sum`, `scatteringPoly_natDegree_le`, `scatteringPoly_eq_zero_iff_interior`, `dolanGoddardPoly_totalDegree_le`, `scatteringPoly_eq_zero_iff_dolanGoddardPoly`, `dolanGoddardPoly_card_commonZeros_le`, `card_reducedScatteringEq_le_factorial`, `existsUnique_reducedScatteringEq_four`, `card_fivePoint_reducedScatteringEq_eq_two`. Note: for general $n = r + 4$ over any field with $2 \ne 0$, affine Bézout gives finiteness and the sharp upper bound $\le (n - 3)!$ under Jacobian nonsingularity at distinct-puncture solutions, while exact counts $(4-3)! = 1$ and $(5-3)! = 2$ are established for $n = 4, 5$ under explicit non-degeneracy and discriminant conditions (over an algebraically closed characteristic-zero field for $n = 5$).
  - Worldsheet contour & null-cone equivalence (Eqs. (6.2)–(6.5)): `circleIntegral_kFun`, `cauchyNormalized_kFun_eq`, `residue_kFun_eq`, `circleIntegral_kFun_erratum_counterexample`, `kFun_sq_eq_double_sum`, `residue_kFun_sq_eq`, `kFun_sq_eq_zero_iff_forall_scatteringEq_zero`, `kFun_sq_eq_zero_implies_forall_gki`, `chy_hssa_equivalence`.
  - Joint non-vacuity witnesses: `Papers.arxiv_2608_28311`: `fourPoint_real_joint_witness`, `fourPoint_complex_chy_witness`, `fourPoint_complex_chy_gauge_witness`, `hssa_r1_n4_joint_witness`, `sixPoint_r3_joint_witness`, `hssa_r3_n6_joint_witness`, `fivePoint_complex_joint_witness`, `fourPoint_bezout_and_hsl_witness`.

## Formalization Notes

Compiled source: `DK_identity_fixed__1_.tex` (`arXiv:2608.28311v2`).

Two minor statement discrepancies remain present in `arXiv:2608.28311v2`; the formalization records a concrete counterexample and sharp repair for each:

### 1. Upper Summation Limit in Eq. (4.5) (`\sum_{i=1}^{j-2} (\Omega_i^j)^2 = 1`)

- **Location**: `DK_identity_fixed__1_.tex`, Section 4, Eq. (4.5) (lines 378–384; `arXiv:2608.28311v2`).
- **Discrepancy**: For $j \in \{3, \dots, n\}$ and $r \le \min\{n - 3, 24\}$, Eq. (4.5) defines
  $$\Omega_i^j = \cos\phi_i^j \prod_{\sigma=1}^{i-1}\sin\phi_\sigma^j \quad\text{with}\quad \phi_{j-1}^j = 0,\quad \phi_{i > r}^j = 0$$
  and writes that these solid angles in $(j-2)$-dimensional spherical space satisfy $\sum_{i=1}^{j-2} (\Omega_i^j)^2 = 1$. However, the unit sphere $S^{j-2}$ embeds into $\mathbb{R}^{j-1}$ rather than $\mathbb{R}^{j-2}$ (and when truncated by $\phi_{i > r}^j = 0$, into $\mathbb{R}^{\min(j-1,\, r+1)}$), matching the $r+1$ spatial components $(\Omega_1^j, \dots, \Omega_{r+1}^j)$ of $k_j$ in Eq. (4.4) (lines 374–375). Consequently, summing only $i = 1, \dots, j - 2$ fails whenever $j - 2 \le r$: for instance, at $j = 3$ and $r = 1$ with $\phi_1^3 = \pi/2$ and $\phi_i^3 = 0$ for $i \ge 2$, all defining conditions $\phi_{3-1}^3 = 0$ and $\phi_{i > 1}^3 = 0$ hold, yet $\sum_{i=1}^{3-2} (\Omega_i^3)^2 = (\Omega_1^3)^2 = \cos^2(\pi/2) = 0 \ne 1$.
- **Resolution in Formalization**:
  1. `Papers.arxiv_2608_28311.solidAngle_erratum_counterexample` (`Papers/arxiv_2608_28311/StringScaling.lean`) proves this $j = 3, r = 1$ counterexample under all stated angle conditions.
  2. `Papers.arxiv_2608_28311.solidAngle_sq_sum_sub_one_eq_one`, `Papers.arxiv_2608_28311.solidAngle_sq_sum_r_succ_eq_one`, and `Papers.arxiv_2608_28311.solidAngle_sq_sum_min_eq_one` establish the sharp unit-norm identity summing up to $j - 1$, $r + 1$, and $\min(j - 1, r + 1)$ respectively, and `Papers.arxiv_2608_28311.hssaMomenta_null` uses this sharp identity to prove masslessness of $k_j$.

### 2. Omitted $(2\pi i)^{-1}$ Normalization Factor in Eq. (6.2)

- **Location**: `DK_identity_fixed__1_.tex`, Section 6.1, Eq. (6.2) and Eq. (6.3) (`\ref{p}`) (lines 672–684; `arXiv:2608.28311v2`).
- **Discrepancy**: Defining $P^\mu(\sigma) = \sum_{a=1}^n \frac{k_a^\mu}{\sigma - \sigma_a}$ without any rescaling convention on the contour integral, Eq. (6.2) states
  $$k_a^\mu = \oint_{|\sigma - \sigma_a| = \epsilon} d\sigma\, P^\mu(\sigma).$$
  By Cauchy's integral formula for a simple pole at $\sigma_a$ inside a contour separating $\sigma_a$ from the remaining punctures $\sigma_b$ ($b \ne a$), the literal contour integral evaluates to $(2\pi i)\, k_a^\mu$ rather than $k_a^\mu$.
- **Resolution in Formalization**:
  1. `Papers.arxiv_2608_28311.circleIntegral_kFun` (`Papers/arxiv_2608_28311/CHYFormalism.lean`) proves $\oint_{|\sigma - \sigma_a| = \varepsilon} K(\sigma)\,d\sigma = (2\pi i) \cdot k_a$ under isolated-puncture separation.
  2. `Papers.arxiv_2608_28311.circleIntegral_kFun_erratum_counterexample` constructs an explicit $4$-point complexified massless momentum-conserving on-shell witness on `minkowskiBilin ℂ (Fin 2)` with injective punctures and $\varepsilon = 1/2$ for which $\oint_{|\sigma - \sigma_0| = 1/2} K(\sigma)\,d\sigma \ne k_0$.
  3. `Papers.arxiv_2608_28311.cauchyNormalized_kFun_eq` and `Papers.arxiv_2608_28311.residue_kFun_eq` (`TauCeti.Contour.residue`) formalize the sharp $(2\pi i)^{-1}$-normalized contour integral and residue extraction equalities.
