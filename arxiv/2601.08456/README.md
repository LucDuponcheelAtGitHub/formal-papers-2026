# Formalization of Kiyoshi Sogo, *Divergent series in Gauss's diary and their extensions* (`arXiv:2601.08456`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Divergent series in Gauss's diary and their extensions*
- **Author(s)**: Kiyoshi Sogo
- **Copyright**: Copyright © 2026 Kiyoshi Sogo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.08456 (`arXiv:2601.08456v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Kiyoshi Sogo's paper *Divergent series in Gauss's diary and their extensions* (`arXiv:2601.08456v1`, single compiled LaTeX source `arXiv.tex`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All paper declarations live inside `namespace Papers.arxiv_2601_08456` and are built on canonical shared carriers (`TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `QCalculus.phi21`, `GenContFract`, `PowerSeries`). Reusable classical prerequisites cited by the paper are formalized as paper-independent `PaperLib` modules:

- `PaperLib/Analysis/QCalculus/RogersFineExt2.lean`: general four-parameter Rogers–Fine identity (`QCalculus.tsum_rogersFine`, `QCalculus.tsum_rogersFine_mul_prod`) and its triangular-exponent specialization (`QCalculus.tsum_rogersFine_triangular`).
- `PaperLib/Analysis/QCalculus/RamanujanContinuedFraction.lean`: symmetric Heine transformations IV and V (`QCalculus.heine_fourth_transform`, `QCalculus.heine_fifth_transform`), confluent ${}_2\phi_1$ limit (`QCalculus.tendsto_phi21_confluent`, `QCalculus.tendsto_phi21_ramanujanG`), Ramanujan's $q$-series $G(a, \lambda; b, q)$ (`QCalculus.ramanujanG`), and convergence of Ramanujan's general continued fraction (`GenContFract.tendsto_convs_ramanujanCF`).
- `PaperLib/Algebra/ContinuedFractions/MuirRogers.lean`: Hankel determinants (`GenContFract.hankelDetEven`, `GenContFract.hankelDetOdd`, `GenContFract.hankelDet`), Stieltjes continued fractions and formal power series (`GenContFract.stieltjesCF`, `GenContFract.stieltjesPowerSeries`), and the Muir–Rogers Hankel determinant theorem (`GenContFract.stieltjesPowerSeries_muirRogersCoeff`).

Two minor printing discrepancies in `arXiv.tex` (lines 617 and 713) are formally disproved by explicit counterexamples and sharply repaired; see [Formalization Notes](#formalization-notes).

## Module Map

| File | Contents |
|---|---|
| `Papers/arxiv_2601_08456.lean` | Public umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2601_08456/Defs.lean` | Exponents (`polygonalExp`, `pochhammerAltExp`, `g0Exp`, `g1Exp`), series families (`polygonalSeries`, `polygonalAltSeries`, `polygonalInvSeries`, `trigonalQInf`, `trigonalPartialSum`, `trigonalCesaroLimit`, `gaussPochhammerSeries`, `pochhammerPowerSeries`, `pochhammerSeries`, `pochhammerAltSeries`, `pochhammerInvSeries`), and continued fractions (`gauss1CF`, `pochhammerSCF`, `pochhammerCF`, `gauss2CF`). |
| `Papers/arxiv_2601_08456/PolygonalSeries.lean` | Section 1 eqs. (1.1), (1.4), (1.7) and Section 2.1: Gauss's Entry 7 first continued fraction (`tendsto_convs_gauss1CF`), scaled Rogers–Fine identity (`rogersFine_scaled`), **Theorem 1** (`theorem_1_lt_one`, `theorem_1_gt_one`, `polygonalAltTerm_eq_invTerm`), analyticity on $\{|q|<1\}$ and $\{|q|>1\}$, trigonal ($\rho = 3$) oscillation and Cesàro convergence (`tendsto_trigonalPartialSum_even`, `tendsto_trigonalPartialSum_odd`, `tendsto_trigonalPartialSum_sub`, `tendsto_trigonalPartialSum_midpoint`, `tendsto_trigonalPartialSum_cesaro`), $\rho = 4$ self-duality (`polygonalSeries_four_self_dual`), $\rho = 5$ case (`polygonalSeries_five_eq`), and $\rho \to \infty$ limits (`tendsto_polygonalSeries_atTop`, `tendsto_polygonalInvSeries_atTop`). |
| `Papers/arxiv_2601_08456/PochhammerSeries.lean` | Section 1 eqs. (1.2), (1.5), (1.8), (1.9) and Section 2.2: Gauss's Entry 7 second series and divergence (`not_summable_gaussPochhammer_of_norm_lt_one`, `not_summable_gaussPochhammer_of_one_lt`), Muir–Rogers formal S-fraction expansion (`stieltjesPowerSeries_pochhammerSCoeff`), analytic convergence via Ramanujan's CF (`tendsto_convs_pochhammerSCF`, `tendsto_convs_pochhammerCF`), Heine evaluations of $G_0, G_1$ (`ramanujanG_pochhammer_G0`, `ramanujanG_pochhammer_G1_eq_mul_powerSeries`, `ramanujanG_pochhammer_G1_heine5`), $\kappa = 1, 2, 3$ specializations, **Theorem 2** (`theorem_2_lt_one`, `theorem_2_gt_one`, `pochhammerAltTerm_eq_invTerm`), divergence at $\kappa = 1$ for $|q| > 1$ (`not_summable_pochhammerInvSeries_one`), analyticity, $\kappa \to \infty$ limits (`tendsto_pochhammerSeries_atTop`, `tendsto_pochhammerInvSeries_atTop`), and Erratum 1 (`erratum_g1_printed_counterexample`, `ramanujanG_pochhammer_G1_series`). |
| `Papers/arxiv_2601_08456/NumericalAndRemarks.lean` | Certified rational bounds for Gauss Problems 1 and 3 and selected entries of Tables 1 and 2 (`trigonalQInf_one_half_bounds`, `trigonalCesaroLimit_one_half_bounds`, `polygonalSeries_three_one_half_bounds`, `polygonalSeries_three_one_third_bounds`, `polygonalSeries_four_one_half_bounds`, `polygonalSeries_five_one_half_bounds`, `polygonalInvSeries_five_one_half_bounds`, `pochhammerSeries_one_one_half_bounds`, `pochhammerSeries_two_one_half_bounds`, `pochhammerInvSeries_two_one_half_bounds`, `pochhammerInvSeries_three_one_half_bounds`), Section 3 Euler dual geometric series (`euler_alternating_lt_one`, `euler_alternating_gt_one`, `euler_geometric_lt_one`, `euler_geometric_gt_one`) and Poisson summation / Dirac comb formulation (`dirac_comb_poisson`, `alternating_dirac_comb_poisson`), and Erratum 2 (`erratum_unsigned_recap_counterexample`). |

## Main Results Correspondence

| Paper Reference (`arXiv.tex`) | Lean Declaration (`Papers.arxiv_2601_08456.*`) |
|---|---|
| Eqs. (1.1), (1.4) (Gauss Entry 7, first formula) | `gauss1CFCoeff_two`, `gauss1CF_eq_ramanujanCF`, `tendsto_convs_gauss1CF` |
| Eqs. (1.2), (1.5), (2.16) (Gauss Entry 7, second formula & Problem 2 divergence) | `gauss2_terms_two`, `gauss2CF_numerators_two`, `not_summable_gaussPochhammer_of_norm_lt_one`, `not_summable_gaussPochhammer_of_one_lt` |
| Eq. (2.1) (Rogers–Fine specialization) | `QCalculus.tsum_rogersFine_triangular` |
| Eqs. (2.2)–(2.8) (Trigonal series, $Q_\infty$, alternating & Cesàro limits) | `theorem_1_trigonal`, `trigonalQInf_eq_tprod`, `tendsto_trigonalPartialSum_even`, `tendsto_trigonalPartialSum_odd`, `tendsto_trigonalPartialSum_sub`, `tendsto_trigonalPartialSum_midpoint`, `tendsto_trigonalPartialSum_cesaro`, `trigonalQInf_one_half_bounds`, `trigonalCesaroLimit_one_half_bounds` |
| Eq. (2.9) (Scaled Rogers–Fine substitution) | `rogersFine_scaled` |
| **Theorem 1** (Eq. (2.11), lines 196–211) | `theorem_1_lt_one`, `theorem_1_gt_one`, `polygonalAltTerm_eq_invTerm`, `analyticOnNhd_polygonalSeries`, `analyticOnNhd_polygonalAltSeries_gt_one` |
| Eqs. (2.12)–(2.15) & Table 1 ($\rho = 4$ self-duality, $\rho = 5$, $\rho \to \infty$, numerical bounds) | `polygonalSeries_four_self_dual`, `polygonalSeries_five_eq`, `tendsto_polygonalSeries_atTop`, `tendsto_polygonalInvSeries_atTop`, `polygonalSeries_*_bounds`, `polygonalInvSeries_five_one_half_bounds` |
| Eqs. (1.9), (2.17)–(2.21) (Muir–Rogers formula & $S_\kappa^{(2)}(x)$ continued fraction) | `GenContFract.stieltjesPowerSeries_muirRogersCoeff`, `stieltjesPowerSeries_pochhammerSCoeff`, `tendsto_convs_pochhammerSCF`, `tendsto_convs_pochhammerCF` |
| Eqs. (2.22)–(2.25) (Ramanujan's continued fraction & parameter matching) | `GenContFract.tendsto_convs_ramanujanCF`, `rogersRamanujan_from_ramanujanCF`, `pochhammerSCF_eq_ramanujanCF`, `pochhammerCF_eq_ramanujanCF` |
| Eqs. (2.26)–(2.33) (Confluent ${}_2\phi_1$ limit & Heine transformations I–V) | `QCalculus.tendsto_phi21_confluent`, `QCalculus.tendsto_phi21_ramanujanG`, `QCalculus.heine_first_transform`, `QCalculus.heine_second_transform`, `QCalculus.heine_third_transform`, `QCalculus.heine_fourth_transform`, `QCalculus.heine_fifth_transform` |
| Eqs. (2.34)–(2.48) ($\kappa = 1, 2, 3$ and general $\kappa$ Heine evaluations of $G_0, G_1$) | `ramanujanG_pochhammer_G0`, `ramanujanG_pochhammer_G1_eq_mul_powerSeries`, `ramanujanG_pochhammer_G0_series`, `ramanujanG_pochhammer_G1_series`, `ramanujanG_pochhammer_G1_heine5`, `ramanujanG_pochhammer_G0_one`, `pochhammerSeries_one_eq`, `pochhammerSeries_two_eq`, `pochhammerSeries_three_eq`, `not_summable_pochhammerInvSeries_one` |
| **Theorem 2** (Eq. (2.49), lines 665–675) | `theorem_2_lt_one`, `theorem_2_gt_one`, `pochhammerAltTerm_eq_invTerm`, `analyticOnNhd_pochhammerSeries`, `analyticOnNhd_pochhammerAltSeries_gt_one` |
| Table 2 & $\kappa \to \infty$ limits (lines 689–704) | `tendsto_pochhammerSeries_atTop`, `tendsto_pochhammerInvSeries_atTop`, `tendsto_pochhammerAltSeries_atTop_of_one_lt_norm`, `pochhammerSeries_*_bounds`, `pochhammerInvSeries_*_bounds` |
| Section 3, eqs. (3.5)–(3.6) (Euler dual geometric series & Poisson summation) | `euler_alternating_lt_one`, `euler_alternating_gt_one`, `euler_geometric_lt_one`, `euler_geometric_gt_one`, `euler_alternating_two`, `euler_geometric_two`, `dirac_comb_poisson`, `alternating_dirac_comb_poisson` |

## Verification

All modules compile without `sorry` and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records minor discrepancies found in the compiled LaTeX source `arXiv.tex` (`arXiv:2601.08456`) during formalization, together with formalized counterexamples and sharp repairs proved under standard Lean axioms.

### 1. Misprinted intermediate exponent in the series for $G_1$ (`arXiv.tex:617`)

- **Source location**: `arXiv.tex`, line 617 (`arXiv:2601.08456`), in the general-$\kappa$ derivation of $G_1 = G(a q^\kappa, \lambda q^\kappa; b, q^\kappa)$ with $a = -q^{1-\kappa}$, $\lambda = q^{2-\kappa}$, $b = -q^{2-\kappa}$.
- **Printed statement**:
  $$G_1 = G(a q^\kappa, \lambda q^\kappa; b, q^\kappa) = \sum_{n=0}^\infty (-1)^n \frac{q^{n[\kappa(n-1)+4]/2}}{(q^\kappa; q^\kappa)_n}\frac{(q; q^\kappa)_n}{(q^2; q^\kappa)_n}.$$
- **Discrepancy**: Substituting $q \mapsto q^\kappa$, $a = -q^{1-\kappa}$, $\lambda = q^{2-\kappa}$, $b = -q^{2-\kappa}$ into Ramanujan's series $G(a q^\kappa, \lambda q^\kappa; b, q^\kappa)$ (`arXiv.tex:391–393`) multiplies the $n$-th term of $G_0$ (`arXiv.tex:610`, which has exponent $n[\kappa(n-1)+2]/2$) by $(q^\kappa)^n = q^{\kappa n}$. The resulting exponent is
  $$\frac{n[\kappa(n-1)+2]}{2} + \kappa n = \frac{n[\kappa(n+1)+2]}{2},$$
  not $n[\kappa(n-1)+4]/2$. The two exponents coincide only for $\kappa = 1$ (and for $n = 0$); for every $\kappa \ge 2$ and $n \ge 1$ they differ, since the printed formula appears to have carried over the post-Heine-5 exponent from line 623. The next line (`arXiv.tex:620`), the Heine-5 evaluation (`arXiv.tex:622–623`), and Theorem 2 (`arXiv.tex:670`) are all unaffected and correct.
- **Formalized counterexample**: `Papers.arxiv_2601_08456.erratum_g1_printed_counterexample` (`Papers/arxiv_2601_08456/PochhammerSeries.lean`) proves over $\mathbb{R}$ at $\kappa = 2$, $q = 1/2$ that `QCalculus.ramanujanG (-(1/2 : ℝ)) (1/4) (-1) (1/4) ≠ g1PrintedSeries 2 (1/2 : ℝ)`.
- **Formalized sharp repair**: `Papers.arxiv_2601_08456.ramanujanG_pochhammer_G1_series` proves the exact series identity for all $\kappa \ge 1$ and $\|q\| < 1$ ($q \ne 0$) with the repaired exponent `g1Exp κ n = κ * (n * (n + 1) / 2) + n` $= n[\kappa(n+1)+2]/2$.

### 2. Omitted alternating sign $(-1)^n$ in the Concluding Remarks recap of $S_\rho^{(1)}(q)$ (`arXiv.tex:713`)

- **Source location**: `arXiv.tex`, line 713 (`arXiv:2601.08456`), in Section 3 (Concluding remarks).
- **Printed statement**:
  $$S_\rho^{(1)}(q) = \sum_{n=0}^\infty q^{n[(\rho-2)n - (\rho-4)]/2}, \quad (\rho = 3, 4, 5, \dots).$$
- **Discrepancy**: Throughout the rest of the paper (`arXiv.tex:79, 186, 199, 722`), $S_\rho^{(1)}(q)$ is defined with the alternating sign $(-1)^n$:
  $$S_\rho^{(1)}(q) = \sum_{n=0}^\infty (-1)^n q^{n[(\rho-2)n - (\rho-4)]/2}.$$
  Without $(-1)^n$, the series disagrees with $S_\rho^{(1)}(q)$ and with the alternative series in line 722 (for instance, at $\rho = 3$ and $q = 1/2$, the unsigned series is at least $3/2$, whereas $S_3^{(1)}(1/2) < 0.61033$).
- **Formalized counterexample**: `Papers.arxiv_2601_08456.erratum_unsigned_recap_counterexample` (`Papers/arxiv_2601_08456/NumericalAndRemarks.lean`) proves `polygonalUnsignedSeries 3 (1/2 : ℝ) ≠ polygonalSeries 3 (1/2 : ℝ)`.
- **Formalized sharp repair**: Restoring `(-1)^n` recovers `Papers.arxiv_2601_08456.polygonalSeries`, for which Theorem 1 (`Papers.arxiv_2601_08456.theorem_1_lt_one`) holds for all $\rho \ge 3$ and $\|q\| < 1$.
