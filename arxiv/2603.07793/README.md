# A Trigonometric Approach to an Identity by Ramanujan (`arXiv:2603.07793`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of C. Vignat, *A trigonometric approach to an identity by Ramanujan* (`arXiv:2603.07793`).

## Source & Attribution

- **Title**: *A trigonometric approach to an identity by Ramanujan*
- **Author(s)**: C. Vignat
- **Copyright**: Copyright © 2026 C. Vignat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.07793 (`arXiv:2603.07793`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled definitions, lemmas, propositions, and proof arguments across Sections 1–4 of `arXiv:2603.07793v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Polar parameterization of zero-sum triples (Sections 2 & 4.1)**: Every real triple `(x, y, z)` with `x + y + z = 0` is represented as `(ρ cos θ, ρ cos(θ - 2π/3), ρ cos(θ + 2π/3))` via the complex argument construction `X = x + y/2`, `Y = (√3/2) y`, `ρ = r √(2/3)`, `θ = arg(X + i Y) + π/6`. Two zero-sum triples sharing `x₁ y₁ + x₁ z₁ + y₁ z₁ = x₂ y₂ + x₂ z₂ + y₂ z₂` share a common radius `ρ ≥ 0`, which applies to Ramanujan's triples `(b + c + d, -a - b - c, a - d)` and `(a + c + d, -a - b - d, b - c)` whenever `a d = b c`.
- **Fourier coefficients, power sums, and `N`-point Fourier linearization (Sections 2, 3, & 4.2)**: Defines `f_n(θ) = cos^n θ + cos^n(θ - 2π/3) + cos^n(θ + 2π/3)`, establishes the general `N`-point even and odd cosine-power Fourier linearizations via root-of-unity orthogonality and Fourier integrals on `[0, 2π]`, and specializes at `N = 3` to `f_6, f_8, f_{10}` and `f_3, f_5, f_7`.
- **Ramanujan's Entry 45 and generalizations (Sections 1, 2, & 3)**: Proves Ramanujan's Entry 45 identity (`ad = bc`), the unconditional three-term odd-degree identities (`3, 5, 7`), the six-term odd-degree generalization (`ad - bc = 0`), and both the unfactored and factored degree-6 to degree-8 relations (`ad = bc`), both by Vignat's polar-trigonometric method on `ℝ` and as general polynomial identities over any `CommRing`.

Three minor normalization/factor discrepancies in Section 4.2 of the preprint are documented in [Formalization Notes](#formalization-notes) and verified via compiling counterexamples in [Errata.lean](Papers/arxiv_2603_07793/Errata.lean).

## Source-to-Module Mapping

| Source Location (`main_arxiv.tex`) | Mathematical Content | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 1 (Proposition, Eq. (1.1)), Section 2 (lines 128–136) | Entry 45 in Chapter 23 of Ramanujan's 4th notebook (`ad = bc`) | [RamanujanIdentities.lean](Papers/arxiv_2603_07793/RamanujanIdentities.lean) | `ramanujan_entry45_real`, `ramanujan_entry45`, `ramanujan_entry45_example` |
| Section 2 (Lemma 1, Eq. (2.3)), Section 4.1 | Polar representation of zero-sum triples, common-radius uniqueness, and Ramanujan's parameterization | [PolarParameterization.lean](Papers/arxiv_2603_07793/PolarParameterization.lean) | `polar_rep_of_sum_eq_zero`, `exists_polar_pair_of_sum_eq_zero`, `exists_common_polar_pair_of_pairSum_eq`, `exists_common_polar_pair_param`, `polar_param_example` |
| Section 4.2 (lines 265–312) | Cosine-power Fourier coefficients `a_{2m,p}`, `a_{2m+1,p}`, root-of-unity orthogonality, and `[0, 2π]` Fourier integrals | [FourierCosineCoeffs.lean](Papers/arxiv_2603_07793/FourierCosineCoeffs.lean) | `evenFourierCoeff`, `oddFourierCoeff`, `sum_exp_rootOfUnity_eq`, `avg_exp_rootOfUnity_eq`, `fourierExpCoeff_cos_even_pow`, `fourierCosCoeff_cos_even_pow`, `fourierExpCoeff_cos_odd_pow` |
| Section 2 (lines 113–135), Section 3 (lines 141–169), Section 4.2 | Power sums `f_n(θ)`, `N`-point even/odd cosine-power linearizations, and `N = 3` specializations | [TrigonometricLinearization.lean](Papers/arxiv_2603_07793/TrigonometricLinearization.lean) | `trigPowerSum`, `avg_cos_even_pow_eq`, `avg_cos_odd_pow_eq`, `trigPowerSum_six`, `trigPowerSum_eight`, `trigPowerSum_ten`, `trigPowerSum_three`, `trigPowerSum_five`, `trigPowerSum_seven` |
| Section 3 (lines 146–205) | Unconditional 3-term odd-power identities, 6-term odd-power generalization (`ad - bc = 0`), and degree-6 to degree-8 identities (`ad = bc`) | [RamanujanIdentities.lean](Papers/arxiv_2603_07793/RamanujanIdentities.lean) | `ramanujan_odd_three_term_real`, `ramanujan_odd_three_term`, `ramanujan_odd_three_term_simplified`, `ramanujan_odd_six_term_real`, `ramanujan_odd_six_term`, `ramanujan_degree_eight_from_six_real`, `ramanujan_degree_eight_from_six`, `ramanujan_degree_eight_from_six_factored`, `ramanujan_degree_eight_from_six_iff` |
| Section 4.2 (lines 278, 297–300, 305) | Counterexamples for Section 4.2 normalization/factor typos | [Errata.lean](Papers/arxiv_2603_07793/Errata.lean) | `erratum_oddFourierCoeff_counterexample`, `erratum_oddFourierCoeff_three_counterexample`, `erratum_rootOfUnity_sum_counterexample`, `erratum_fourierExpCoeff_cos_even_pow_counterexample` |

## Formalization Notes

All references below are to the compiled LaTeX source `main_arxiv.tex` of C. Vignat, *A trigonometric approach to an identity by Ramanujan* (`arXiv:2603.07793v1`). None of these three items affects the main identities in Sections 1–3, which are stated and proved accurately in the paper.

### 1. Odd-Power Fourier Coefficient Denominator (`2^{2p+1}` vs. `2^{2p}`)

- **Source location**: Section 4.2, Proposition, line 278 (`main_arxiv.tex` of `arXiv:2603.07793v1`).
- **Source statement**: For odd powers $\cos^{2p+1}(\theta + 2k\pi/N)$, the proposition writes
  $$a_{2m+1,p} = \frac{\binom{2p+1}{p-m}}{2^{2p+1}}, \quad 0 \le m \le p.$$
- **Discrepancy**: In the binomial expansion $\cos^{2p+1}(\theta) = 2^{-(2p+1)} \sum_{j=0}^{2p+1} \binom{2p+1}{j} e^{i(2j - 2p - 1)\theta}$, pairing the conjugate modes $j = p + 1 + m$ and $j = p - m$ produces $2\cos((2m+1)\theta)$, cancelling one factor of $2$ in the denominator. The cosine coefficient is therefore
  $$a_{2m+1,p} = \frac{\binom{2p+1}{p-m}}{2^{2p}}.$$
  This agrees with the paper's own Section 3 formula $f_3(\theta) = \frac{3}{4}\cos(3\theta)$ (where $\frac{1}{3}f_3(\theta) = \frac{1}{4}\cos(3\theta) = \binom{3}{0}/2^2 \cos(3\theta)$, whereas $\binom{3}{0}/2^3 = \frac{1}{8}$).
- **Lean counterexample**: `Papers.arxiv_2603_07793.erratum_oddFourierCoeff_counterexample` (at `p = 0, N = 1, θ = 0`, where the left-hand side equals `1` while the source formula yields `1 / 2`) and `Papers.arxiv_2603_07793.erratum_oddFourierCoeff_three_counterexample` (at `p = 1, N = 3, θ = 0`, where `1 / 4 ≠ 1 / 8`) in [Errata.lean](Papers/arxiv_2603_07793/Errata.lean).
- **Repaired statement**: `Papers.arxiv_2603_07793.oddFourierCoeff` in [FourierCosineCoeffs.lean](Papers/arxiv_2603_07793/FourierCosineCoeffs.lean) and `Papers.arxiv_2603_07793.avg_cos_odd_pow_eq` in [TrigonometricLinearization.lean](Papers/arxiv_2603_07793/TrigonometricLinearization.lean).

### 2. Missing `1 / N` Factor in the Root-of-Unity Orthogonality Display

- **Source location**: Section 4.2, Proof of Proposition, lines 297–300 (`main_arxiv.tex` of `arXiv:2603.07793v1`).
- **Source statement**: After writing $\frac{1}{N} \sum_{k=0}^{N-1} e^{i 2\pi kn/N}$ in line 293, the displayed equation in lines 297–300 omits the factor $\frac{1}{N}$ and writes
  $$\sum_{k=0}^{N-1} e^{i 2\pi \frac{kn}{N}} = \begin{cases} 0, & n \not\equiv 0 \pmod N \\ 1, & n \equiv 0 \pmod N. \end{cases}$$
- **Discrepancy**: Without the factor $1/N$, the sum $\sum_{k=0}^{N-1} e^{i 2\pi kn/N}$ equals $N$ (not $1$) whenever $N \mid n$.
- **Lean counterexample**: `Papers.arxiv_2603_07793.erratum_rootOfUnity_sum_counterexample` (at `N = 2, n = 0`, where the un-normalized sum equals `2 ≠ 1`) in [Errata.lean](Papers/arxiv_2603_07793/Errata.lean).
- **Repaired statement**: `Papers.arxiv_2603_07793.sum_exp_rootOfUnity_eq` and `Papers.arxiv_2603_07793.avg_exp_rootOfUnity_eq` in [FourierCosineCoeffs.lean](Papers/arxiv_2603_07793/FourierCosineCoeffs.lean).

### 3. Exponential vs. Cosine Fourier Integral Factor for `m ≠ 0`

- **Source location**: Section 4.2, Proof of Proposition, lines 305–308 (`main_arxiv.tex` of `arXiv:2603.07793v1`).
- **Source statement**: For $n = 2m$, the proof writes
  $$a_{2m,p} = \frac{1}{2\pi} \int_0^{2\pi} \cos^{2p}(\eta) e^{-i 2m\eta}\,d\eta = \begin{cases} \frac{\binom{2p}{p+m}}{2^{2p-1}}, & m \ne 0 \\ \frac{\binom{2p}{p}}{2^{2p}}, & m = 0. \end{cases}$$
- **Discrepancy**: For $m \ne 0$, the complex exponential Fourier integral $\frac{1}{2\pi}\int_0^{2\pi} \cos^{2p}(\eta) e^{-i 2m\eta}\,d\eta$ equals $\binom{2p}{p+m}/2^{2p}$. The coefficient $a_{2m,p} = \binom{2p}{p+m}/2^{2p-1}$ is the cosine Fourier coefficient $\frac{1}{\pi}\int_0^{2\pi} \cos^{2p}(\eta)\cos(2m\eta)\,d\eta$, which sums the contributions of both frequencies $+2m$ and $-2m$.
- **Lean counterexample**: `Papers.arxiv_2603_07793.erratum_fourierExpCoeff_cos_even_pow_counterexample` (at `p = 1, m = 1`, where $\frac{1}{2\pi}\int_0^{2\pi} \cos^2(\eta) e^{-i 2\eta}\,d\eta = 1/4$ while $a_{2,1} = 1/2$) in [Errata.lean](Papers/arxiv_2603_07793/Errata.lean).
- **Repaired statement**: `Papers.arxiv_2603_07793.fourierExpCoeff_cos_even_pow` and `Papers.arxiv_2603_07793.fourierCosCoeff_cos_even_pow` in [FourierCosineCoeffs.lean](Papers/arxiv_2603_07793/FourierCosineCoeffs.lean).
