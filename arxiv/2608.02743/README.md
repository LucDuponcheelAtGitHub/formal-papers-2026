# Formalization of `arXiv:2608.02743v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Ramp, Plateau, and Wormholes without Averaging, and Hyper-non-perturbative Structures in Gravity*
- **Author(s)**: Hong Liu
- **Copyright**: Copyright © 2026 Hong Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02743 (`arXiv:2608.02743v2`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical framework and derivations of
`erratic_draft_revised.tex` (`arXiv:2608.02743v2`) in Lean 4
(`Papers.arxiv_2608_02743`, exported by [`Papers/arxiv_2608_02743.lean`](Papers/arxiv_2608_02743/)).

All theorems and witnesses are proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiomatized
theorems, and zero conjecture axioms. Five minor algebraic/typographical source discrepancies
were identified, formally disproved under standard Lean axioms, and sharply repaired with all
downstream results verified intact; see [Formalization Notes](#formalization-notes). (Section 6, *Discussions*,
consists of qualitative outlook and open research questions rather than formalizable claims.)

## Module Map

| Module | Paper Coverage | Main Results Formalized |
| --- | --- | --- |
| `SmoothFilter.lean` | Sec. 1.1, Sec. 4.2 | Smooth/erratic filter decomposition, `*`-subalgebra conditional filters (`IsSmoothFilter`), GNS & Hilbert multiverse states on `StarPositiveFunctional`, wormhole Gram PSD tower (`connectedWormholeGram_posSemidef`), matrix and three-mode realizations. |
| `GaussianWick.lean` | Sec. 2.2–2.3, Sec. 4.4 | Gaussian Wick expectation rules (`gaussianExpectation_cexp_lin`, `lin_mul_cexp`, `lin_mul_lin_mul_cexp`), complex-symmetric factorization (`exists_mul_transpose_eq_of_isSymm`), Hermitian PSD conjugate-pair realizations, regulated HOA kernel PSD (`hoaKernel_posSemidef`), baby-universe condensates. |
| `GutzwillerRamp.lean` | Sec. 2.1–2.3 | Gutzwiller resolvent/DOS/integrated resolvent and Weyl relations, Bohr oscillatory-phase filter pairing (non-degenerate, time-reversal, arithmetic chaos), exact HOA ramp integral with `1/ε` boundary cancellation, time-domain SFF ramp, `expIntegralE1` HOA log kernel. |
| `DressedOscillations.lean` | Sec. 1.3 Eq. (1.13), Sec. 2.3 | Disproof and sharp repair of Eq. (1.13) (`dressedDOS_eq_1_13_erratum` / `_repair`), spectral determinant branches, cis/trans dipoles, Gaussian Wick expectations and zero-pole cancellation, trans-bound resolvents and dressed DOS (`dressedDOS_eq`). |
| `DressedPlateau.lean` | Sec. 2.4, Sec. 4.4.2 | Two-point four-sector decomposition, cis-cis ramp and trans-trans opposite-orientation plateau (`O(ε²)` same-orientation vanishing), contact term and Remark 2 cutoff `η = 1/t_H`, time-domain ramp-to-plateau Fourier transform, gravitational condensate overlap plateau. |
| `SpectralCurveThreshold.lean` | Sec. 3.1 | `DiagonalResolventRegulator`, sub-Gaussian QFT Gaussian regulators (`gaussianRegulator`, `gaussianRegulator_qft`), holomorphicity off `[E₀, ∞)`, Laplace identity, entire `regulatorDiff`, Sokhotski–Plemelj jump and regulator independence, concrete witness `witness_spectralCurveRegulator`. |
| `ThresholdHyperInstantons.lean` | Sec. 3.3 | Partition decomposition `Z̃ = Z̄ + Z_osc + Z_forb`, threshold Cases 1–3 (including Fresnel stationary phase, power-law singularity, and formal disproofs and repairs `threshold_eq_3_29_erratum` and `threshold_eq_3_30_erratum`), hyper-instanton saddle/node equivalence and Gaussian evaluation. |
| `BlackHoleEntropy.lean` | Sec. 4.3.1 | AdS-Schwarzschild (`d ≥ 3`) horizon bijection and high/low-energy entropy asymptotics, non-rotating BTZ (`d = 2`) entropy, exact JT gravity disk partition Laplace transform (`jtPartition_eq_laplace`). |
| `JTDoubleTrumpet.lean` | Sec. 4.3.2, Sec. 4.4.1 | JT double-trumpet amplitude, Schwinger-parameter evaluation of `s`-regularized propagator (`jtPropReg_eq`), `s → 1⁻` pole/log expansion, energy derivative matching `-log(√a₁ + √a₂)`. |
| `JTInstantons.lean` | Sec. 4.3.2, 4.4.1, 4.4.3 | Branch continuations `g_{++}`, `g_{+-}`, `g̃`, `c̃`, dressed prefactor `1 / (4π E)`, analytically continued JT density, ZZ-brane saddle `E_s = -(8γ)⁻¹`, exact JT instanton action `e^N / (4π²)` and overlap. |
| `ForbiddenMultiverse.lean` | Sec. 3.2, 4.1–4.2, 4.3.2, 4.4.1, 4.4.3 | Forbidden-region Stokes mixing and unit-coefficient consistency (`forbInvDetMix_coeff_eq_one`), sheet-jump action integral, linear extensions `ketX` / `ketXErr` in `φ.HilbertGNS`, JT dressed DOS, multiverse instanton probe limit and realizations. |
| `AdS3Spectrum.lean` | Sec. 5.1–5.2 | CFT₂ primary partition via Dedekind `η`, descendant convolution, Liouville parameterization, imaginary-axis modular `S`-transformation of Virasoro characters, Cardy/light-operator asymptotics, sub-regimes (i)–(iii), disproof and repair `eq_5_20_erratum` / `_repair`, near-extremal BTZ thermodynamics. |
| `AdS3Instantons.lean` | Sec. 5.3 | Analytic continuation of sub-regime (i) density along `2 E_R = -c u²`, first zero `u_s = 1 / (2 √3)`, exact closed-form `I_MI(c)` evaluation and `O(c^(-3/2))` asymptotic, infinite sign oscillation, Virasoro descendant washout of primary zeros. |
| `AdS3Propagator.lean` | Sec. 5.4 | Cotler–Jensen AdS₃ two-torus wormhole and primary stripping, spin-projected mode decomposition, uniform `O(J^(-1/16) (β₁ β₂)^(-3/8))` Kloosterman correction decay via composite Weil bound and divisor bounds, large-`J` reduction of UV-cutoff propagator to JT double trumpet. |
| `RiemannZetaRamp.lean` | Appendix A | Prime-power diagonal Bohr pairing, Dirichlet-series higher-traversal tail convergence, Laurent split of `∂_s (ζ'/ζ)(1 - iω)`, disproof and repair `eq_A_9_erratum` / `_repair` restoring `(2π²)⁻¹`. |

## Formalization Notes

During formal verification of `erratic_draft_revised.tex`
(`arXiv:2608.02743v2`, *Ramp, Plateau, and Wormholes without Averaging, and Hyper-non-perturbative
Structures in Gravity* by Hong Liu), five self-contained algebraic/typographical discrepancies
(all repairable with exact downstream proofs intact) were identified and proved in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Extraneous factor of $i$ in the oscillatory density correction**
   - **Source location**: Section 1.3, Eq. (1.13)
     (`erratic_draft_revised.tex:601-603`, `arXiv:2608.02743v2`).
   - **Printed formula**:
     $$-\frac{1}{\pi} e^{\hat g(E) - c(E)} \cos\!\bigl(2\pi i \bar N(E) - 2 i \phi\bigr).$$
   - **Issue**: On real integrated density $\bar N(E)$ and phase $\phi$, $\cos(i x) = \cosh(x)$, so
     the printed formula evaluates to the hyperbolic function
     $-\frac{1}{\pi} e^{\hat g(E) - c(E)} \cosh(2\pi \bar N(E) - 2\phi)$ instead of an oscillatory
     cosine. The later derivation in Section 2.3 (Eq. (2.60), line 1538) writes the correct
     real-argument cosine.
   - **Formal disproof and sharp repair**:
     - Disproof: `Papers.arxiv_2608_02743.dressedDOS_eq_1_13_erratum` in
       `Papers/arxiv_2608_02743/DressedOscillations.lean` (plus concrete witness
       `witness_eq_1_13_erratum`).
     - Repair: `Papers.arxiv_2608_02743.dressedDOS_eq_1_13_repair` and `dressedDOS_eq`, giving
       $-\frac{1}{\pi} e^{\hat g(E) - c(E)} \cos(2\pi \bar N(E) - 2\phi)$.

2. **Omitted overall $-1/\pi$ factor in non-vanishing threshold oscillation**
   - **Source location**: Section 3.3.1, Item 1 following the definition of $Z_{\text{osc}}(\beta)$
     (`erratic_draft_revised.tex:2078-2081`, `arXiv:2608.02743v2`; compiled Eq. (3.40) under
     `revtex4-1` `eqsecnum`, corresponding to `threshold_eq_3_29_erratum`).
   - **Printed formula**:
     $$Z_{\text{osc}}(\beta) = \frac{e^{-\beta E_0} f(E_0)}{2\pi \bar\rho(E_0)} \sin(2\phi) + \cdots.$$
   - **Issue**: Integration by parts of $Z_{\text{osc}}(\beta) = -\frac{1}{\pi} \int_{E_0}^\infty
     e^{-\beta E} f(E) \cos(2\pi \bar N(E) - 2\phi)\, dE$ (Section 3.3.1, line 2062) produces a
     factor $\frac{1}{2\pi \bar\rho(E_0)}$ from the inner derivative of $2\pi \bar N(E)$, which
     must still multiply the explicit $-1/\pi$ prefactor in that integral. Thus the printed
     expression omits $-1/\pi$.
   - **Formal disproof and sharp repair**:
     - Disproof: `Papers.arxiv_2608_02743.threshold_eq_3_29_erratum` and witness
       `threshold_eq_3_29_erratum_witness` in `Papers/arxiv_2608_02743/ThresholdHyperInstantons.lean`.
     - Repair: `thresholdCase1Repaired`, verified exactly by `zOsc_const_density`,
       `tendsto_mul_zOsc_const_density`, `zOsc_eq_boundary_add_remainder`, and
       `tendsto_mul_zOsc_atTop`, giving
       $-\frac{e^{-\beta E_0} f(E_0)}{2\pi^2 \bar\rho(E_0)} \sin(2\phi)$.

3. **Omitted overall $-1/\pi$ factor in linearly vanishing threshold oscillation**
   - **Source location**: Section 3.3.1, Item 2 following the definition of $Z_{\text{osc}}(\beta)$
     (`erratic_draft_revised.tex:2083-2086`, `arXiv:2608.02743v2`; compiled Eq. (3.41) under
     `revtex4-1` `eqsecnum`, corresponding to `threshold_eq_3_30_erratum`).
   - **Printed formula**:
     $$Z_{\text{osc}}(\beta) = \frac{e^{-\beta E_0} f(E_0)}{2\sqrt{\bar\rho'(E_0)}}
       \cos\!\left(\frac{\pi}{4} - 2\phi\right) + \cdots.$$
   - **Issue**: Stationary-phase / Fresnel evaluation of the integral $\int_{E_0}^\infty
     e^{-\beta E} f(E) \cos(\pi \bar\rho'(E_0)(E - E_0)^2 - 2\phi)\, dE$ yields
     $\frac{e^{-\beta E_0} f(E_0)}{2\sqrt{\bar\rho'(E_0)}} \cos(\pi/4 - 2\phi)$, so multiplying
     by the prefactor $-1/\pi$ in the $Z_{\text{osc}}(\beta)$ integral (Section 3.3.1, line 2062)
     requires an extra factor $-1/\pi$ in the denominator/sign.
   - **Formal disproof and sharp repair**:
     - Disproof: `Papers.arxiv_2608_02743.threshold_eq_3_30_erratum` and witness
       `threshold_eq_3_30_erratum_witness` in `Papers/arxiv_2608_02743/ThresholdHyperInstantons.lean`.
     - Repair: `thresholdCase2Repaired`, verified rigorously by `tendsto_fresnel_threshold_improper`
       and `tendsto_sqrt_mul_zOsc_quadratic_atTop`, giving
       $-\frac{e^{-\beta E_0} f(E_0)}{2\pi \sqrt{\bar\rho'(E_0)}} \cos(\pi/4 - 2\phi)$.

4. **Missing factor of $2$ in the AdS$_3$ sub-regime (iii) modular $S$-matrix asymptotic and $M_3(J)$**
   - **Source location**: Section 5.2, sub-regime (iii) modular $S$-matrix asymptotic and
     fixed-spin density prefactors (compiled Eqs. (5.23) and (5.28) under `revtex4-1` `eqsecnum`,
     `erratic_draft_revised.tex:2949-2951` and `2975-2985`, `arXiv:2608.02743v2`; named
     `eq_5_20_erratum`).
   - **Printed formulas**:
     $$S_{\mathbf{1}}^{\rm (iii)}(\bar P) = \frac{8\pi \sqrt{3\mathcal{E}_R}}{c}
       \sinh\!\left(2\pi \sqrt{\frac{\mathcal{E}_R}{6}}\right), \qquad M_3(J) = M_2(J).$$
   - **Issue**: Expanding $S_{\mathbf{1}}(\bar P) = 4\sqrt{2}\sinh(2\pi b \bar P)\sinh(2\pi b^{-1} \bar P)$
     at $\bar P = \sqrt{\mathcal{E}_R / c}$ with $b = \sqrt{6/c} + O(c^{-3/2})$ gives
     $4\sqrt{2}\cdot (2\pi \sqrt{6\mathcal{E}_R}/c) = 8\pi \sqrt{12\mathcal{E}_R}/c
     = 16\pi \sqrt{3\mathcal{E}_R}/c$, which is strictly twice the printed value, and the Jacobian
     $\frac{1}{8\sqrt{J}\sqrt{E_R}}$ consequently gives $M_3(J) = 2 M_2(J)$ so that sub-regime (iii)
     matches sub-regime (ii) cleanly as $\mathcal{E}_R \to \infty$ (with $M_2 = M_3$, the printed
     overlap would differ by a factor of $1/2$).
   - **Formal disproof and sharp repair**:
     - Disproof: `Papers.arxiv_2608_02743.eq_5_20_erratum` in
       `Papers/arxiv_2608_02743/AdS3Spectrum.lean` (plus `ads3Spectrum_nonvacuous`).
     - Repair: `virasoroSMatrixIdSubIII`, `ads3M3`, `virasoroSMatrixId_subregime_iii_tendsto`,
       `ads3_fixedSpin_prefactor_identities`, and `eq_5_20_repair`.

5. **Omitted $(2\pi^2)^{-1}$ factor in the middle expression of the Riemann zeta ramp asymptotic**
   - **Source location**: Appendix A (`erratic_draft_revised.tex:3316-3318`, `arXiv:2608.02743v2`,
     Eq. (A.9)).
   - **Printed formula**:
     $$I \approx \operatorname{Re}\,\partial_s\!\left(\frac{\zeta'}{\zeta}(s)\right)\!\biggr|_{s = 1 - i\omega}
       = -\frac{1}{2\pi^2 \omega^2}, \quad \omega \to 0.$$
   - **Issue**: Eq. (A.7) (line 3292) includes the overall normalization $\frac{1}{2\pi^2}$
     in front of $\operatorname{Re}\sum_p \sum_{k=1}^\infty (\log p)^2 p^{-k(1 - i\omega)}$, whereas
     the middle expression in Eq. (A.9) omits $(2\pi^2)^{-1}$. Because $\operatorname{Re}\,\partial_s(\zeta'/\zeta)(1 - i\omega) = -\omega^{-2} + O(1)$, the unnormalized middle expression diverges from $-\frac{1}{2\pi^2\omega^2}$ as $\omega \to 0$.
   - **Formal disproof and sharp repair**:
     - Disproof: `Papers.arxiv_2608_02743.eq_A_9_erratum` and `eq_A_9_erratum_not_isBigO` in
       `Papers/arxiv_2608_02743/RiemannZetaRamp.lean`.
     - Repair: `eq_A_9_repair` and `witness_eq_A_9_repair`, restoring the exact prefactor
       $(2\pi^2)^{-1}$.
