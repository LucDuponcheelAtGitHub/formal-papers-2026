# Formalization of `arXiv:2606.23750v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. R. Mane, *Power series for roots of a trinomial and Kummer-like
identities for higher order hypergeometric series* (`arXiv:2606.23750v2`, source file
`CC26_4.tex`),
verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s, zero external axiomatized theorems, and zero conjecture axioms.

**Scope summary**: All sound mathematical definitions, symmetries, cubic hypergeometric solutions,
Birkeland transformations, discriminant power series `G₀`–`G₈`, Fuss–Catalan and `_{n-1}F_{n-2}`
series, Section 6 Möbius identities, Section 7 alternative series `\tilde{G}_1(\eta)` and
Kummer–Pfaff prefactor matching (`eq:pref`), and the Appendix C even-`n` obstruction of
`CC26_4.tex` (Sections 1–7 and Appendices A–C) are formalized. Statement discrepancies encountered
in `CC26_4.tex` are formally witnessed and repaired, while the Appendix C `_{n-1}F_{n-2}`
hypergeometric postulate for `n = 5` and the reported fit for `n = 7` are **formally refuted**
(see [Formalization Notes](#formalization-notes)).
Closing remarks in Sections 6, 7, and Appendix C explicitly left by the paper as open questions
for future research (`CC26_4.tex:956–959, 1035–1038, 1458`) lie outside the paper's proved claims.

## Source & Attribution

- **Title**: *Power series for roots of a trinomial and Kummer-like identities for higher order hypergeometric series*
- **Author(s)**: S. R. Mane
- **Copyright**: Copyright © 2026 S. R. Mane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23750 (`arXiv:2606.23750v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2606_23750` and reuse canonical carriers from
`Mathlib`, `TauCeti.RingTheory.PowerSeries.OpenDisc`, and `PaperLib`
(`PaperLib.Analysis.Real.CardanoCubic`,
`PaperLib.Analysis.SpecialFunctions.Hypergeometric.*`,
`PaperLib.Analysis.SpecialFunctions.Racah`,
`PaperLib.Combinatorics.Analytic.LagrangeInversion`).

| Module | Paper Coverage | Main Contents |
| :--- | :--- | :--- |
| [Papers/arxiv-2606.23750.lean](Papers/arxiv_2606_23750/) | Root export | Imports all 13 public submodules |
| [TrinomialDefs.lean](Papers/arxiv_2606_23750/TrinomialDefs.lean) | Sec. 1, Sec. 6 | `trinomialPoly`, `trinomialDiscriminant`, Cardano bridge, symmetries, quadratic remark, `etaParam`/`chiParam`/`etaHatParam`/`chiHatParam`/`fcParam` |
| [HypergeometricIdentities.lean](Papers/arxiv_2606_23750/HypergeometricIdentities.lean) | App. A | Complex/real Kummer Pfaff, Euler, and connection identities, binomial sums/differences, ODE uniqueness, cubic `₂F₁` identities |
| [CubicHelpers.lean](Papers/arxiv_2606_23750/CubicHelpers.lean) | Sec. 2, App. B | Primitive cube root `omega3`, fractional-power helpers, Euler-reflection/duplication Gamma ratios |
| [CubicSmallRoots.lean](Papers/arxiv_2606_23750/CubicSmallRoots.lean) | Sec. 2 (small `D`) | `cubicR0..2`, `cubicR0Prime..2Prime`, Cardano agreement, root equations, sharp `|D| ≤ 27 q^2` criterion, overlap branch identification, Section 2 boundary/domain witnesses |
| [CubicLargeRoots.lean](Papers/arxiv_2606_23750/CubicLargeRoots.lean) | Sec. 2 (large `D`) | `cubicRho0..2`, `cubicRho0Prime..2Prime`, Gauss connection identities, root equations, boundary convergence witness |
| [BirkelandCubic.lean](Papers/arxiv_2606_23750/BirkelandCubic.lean) | App. B | Birkeland series on `|27 q^2| < |4 p^3|` and `|27 q^2| > |4 p^3|`, Kummer cancellation `S = 0`, domain-separation witness |
| [DiscriminantSeriesCore.lean](Papers/arxiv_2606_23750/DiscriminantSeriesCore.lean) | Sec. 3, 4, 7, App. C | Truncated polynomials, multinomial partition `M_k`, universal `implicitResidual`, majorant `Mseq`, open-disc evaluation engine |
| [DiscriminantSeriesOne.lean](Papers/arxiv_2606_23750/DiscriminantSeriesOne.lean) | Sec. 3 | Universal `R > 0` majorant theorem, `seriesG1`/`seriesG2` (`α_k`), `seriesG3`/`seriesG4` (`β_k`), `qEff1`/`rEff1`, Section 3.2 `β₁` disproof/repair |
| [DiscriminantSeriesTwo.lean](Papers/arxiv_2606_23750/DiscriminantSeriesTwo.lean) | Sec. 4 | `seriesG5`/`seriesG6` (`β̂_k`), `qEff2`/`rEff2`, `seriesG7`/`seriesG8` (`α̂_k`), `qEff3Poly` root existence, Section 4 `β̂₁`/`α̂_k` disproofs/repairs |
| [FussCatalanRoots.lean](Papers/arxiv_2606_23750/FussCatalanRoots.lean) | Sec. 5, Sec. 6 | `fcSeries`, `Raney` majorant `|u| < D_n`, `_{n-1}F_{n-2}` coefficient identity, cross-method convergence & enclosures for `(p, q) = (-5, 7/2), (6, 2)`, Section 6 Möbius relations & `n = 3` Kummer transforms |
| [AlternativeSeries.lean](Papers/arxiv_2606_23750/AlternativeSeries.lean) | Sec. 7 | `shiftedAlphaSeries`, `alphaTildeCoeff`, `seriesG1Tilde` (`G̃₁`), binomial factorization `negInvNBinomSeries`, `signedNthRoot`, root representations, Kummer–Pfaff prefactor & higher-order matching (`eq:pref`), `n = 3` `₂F₁(1/3, 5/6; 3/2; η)` identity, `(p, q) = (6, 2)` confirmation, and Section 7 discrepancy witnesses |
| [AltDiscriminantSeries.lean](Papers/arxiv_2606_23750/AltDiscriminantSeries.lean) | App. C | `altScalePoly`, `gammaCoeff`, `seriesG0`, open-disc root theorems, `n = 3, s = 3` `₂F₁` identity, even-`n` obstruction, `exists_unique_s5`, `exists_unique_s7` |
| [AltDiscriminantRefutation.lean](Papers/arxiv_2606_23750/AltDiscriminantRefutation.lean) | App. C | `erratum_six_n5_fit_disproof`, `erratum_alt_n7_fit_disproof`, universal `erratum_six_n5_no_real_params`, `erratum_six_n5_series_ne`, `erratum_six_n5_not_hypergeometric` |
| [AltDiscriminantRefutationSOS.lean](Papers/arxiv_2606_23750/AltDiscriminantRefutationSOS.lean) | App. C (internal) | Privately imported real-algebraic two-square positivity certificate (`n5_sos_contradiction`) supporting `AltDiscriminantRefutation.lean` |

## Formalization Notes

This section records statement discrepancies, repaired formulas, branch-sign clarifications, and
refuted claims encountered when formalizing S. R. Mane, *Power series for roots of a trinomial and
Kummer-like identities for higher order hypergeometric series* (`arXiv:2606.23750v2`, source file
`CC26_4.tex`).
All counterexamples, repairs, and refutations below are proved strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2606_23750`.

---

### Note 1 — Strict vs. closed boundary convergence criteria in Section 2 (`CC26_4.tex:248–249, 378`)

- **Source location**: Section 2, Item 1 (`CC26_4.tex:248–249`, `arXiv:2606.23750v2`) and
  large-discriminant Item 1 (`CC26_4.tex:378`).
- **Observation**:
  1. `CC26_4.tex:248` states that the series in `eq:r0`, `eq:r1`, and `eq:r2` converge
     unconditionally "if and only if `|D| < |27 q^2|`". Since the parameter excess is
     `c - a - b = 1/2 - (-1/6) - 1/3 = 1/3 > 0` for `₂F₁(-1/6, 1/3; 1/2; z)` and
     `c - a - b = 3/2 - 1/3 - 5/6 = 1/3 > 0` for `₂F₁(1/3, 5/6; 3/2; z)`, both series converge
     absolutely on the unit circle `|z| = 1`, i.e., `|D| = 27 q^2`.
  2. `CC26_4.tex:249` similarly states strict `< |4 p^3|` for both `eq:r0prime` and `eq:Fs`.
     While `eq:r0prime` has `c - a - b = 1/2 - 1/3 - 2/3 = -1/2 < 0` and diverges on the boundary,
     `eq:Fs` has `c - a - b = 3/2 - 1/3 - 2/3 = 1/2 > 0` and converges absolutely at `|D| = |4 p^3|`.
  3. `CC26_4.tex:378` (likewise `eq:Fsprime`) omits the convergent boundary `|D| = |4 p^3|` for the
     two series in `eq:Fsprime` (`c - a - b = 2/3 - (-1/6) - 1/3 = 1/2 > 0` and
     `4/3 - 2/3 - 1/6 = 1/2 > 0`).
- **Formalized witnesses and repairs**:
  - `Papers.arxiv_2606_23750.summable_cubicR0_series_iff` (`CubicSmallRoots.lean`): sharp
    `Summable ... ↔ |D| ≤ 27 * q ^ 2`.
  - `Papers.arxiv_2606_23750.erratum_sec2_item1_boundary_witness` (`CubicSmallRoots.lean`):
    concrete integer witness `(p, q) = (-6, 4)` (`p ≠ 0`, `q ≠ 0`, `|D| = 432 = 27 q^2`) where
    both `eq:r0..r2` hypergeometric series converge absolutely.
  - `Papers.arxiv_2606_23750.erratum_sec2_fs_boundary_witness` (`CubicSmallRoots.lean`) and
    `Papers.arxiv_2606_23750.erratum_sec2_fsprime_boundary_witness` (`CubicLargeRoots.lean`):
    concrete integer witness `(p, q) = (-6, 8)` (`p ≠ 0`, `q ≠ 0`, `|D| = 864 = |4 p^3|`) where
    `eq:Fs` and both series in `eq:Fsprime` converge absolutely.

---

### Note 2 — Domain claim `|D| < |4 p^3|` for all `p < 0`, `eq:r0prime` misprint, and `(r₁, r₂)` vs. `(r₁', r₂')` branch swap in Section 2 (`CC26_4.tex:225–244, 251–255, 378`)

- **Source location**: Section 2 (`CC26_4.tex:225–244, 251–255`, `arXiv:2606.23750v2`) and
  large-discriminant Item 1 (`CC26_4.tex:378`).
- **Observation**:
  1. `CC26_4.tex:255` states: "The constraint `|D| < |4 p^3|` is satisfied for all `p < 0`."
     Because `D = -4 p^3 - 27 q^2`, when `p < 0` we have `|D| < |4 p^3| = -4 p^3` if and only if
     `4 p^3 < -4 p^3 - 27 q^2 < -4 p^3`, i.e., `8 p^3 < -27 q^2` (and `q ≠ 0`). Whenever
     `-27 q^2 ≤ 8 p^3 < 0`, we have `|D| ≥ |4 p^3|` despite `p < 0`.
  2. `CC26_4.tex:378` cites `eq:r0prime` instead of `eq:rhoprime` as converging for `|D| > |4 p^3|`;
     at `(p, q) = (1, 1)`, `|4 p^3| = 4 < 31 = |D|` yet `eq:r0prime`'s argument `-D / (4 p^3) = 31/4`
     exceeds `1` and the series diverges.
  3. In `eq:Fs` and `eq:r12prime` (`CC26_4.tex:225–244, 251–252`, eq. `(2.7)`), applying Kummer's
     Pfaff transformation to the second term of `r₁, r₂` introduces a sign depending on the sign
     of `q` (and the principal complex square root of `D` vs. `-D / (27 q^2)`), so on the overlap
     `|D| < 27 q^2 ∧ |D| < |4 p^3|` the unordered pair `{r₁, r₂}` equals `{r₁', r₂'}` with the
     two branches swapping across sign quadrants.
- **Formalized witnesses and repairs**:
  - `Papers.arxiv_2606_23750.abs_discriminant_three_lt_p_cube_iff` (`TrinomialDefs.lean`): sharp
    equivalence `|D| < |4 p^3| ↔ p < 0 ∧ 8 * p ^ 3 < -27 * q ^ 2` (for `q ≠ 0`).
  - `Papers.arxiv_2606_23750.erratum_sec2_item3_counterexample` (`CubicSmallRoots.lean`):
    `(p, q) = (-1, 2)` satisfies `p < 0`, `q ≠ 0`, yet `|D| = 104 ≥ 4 = |4 p^3|`.
  - `Papers.arxiv_2606_23750.erratum_sec2_large_r0prime_typo_witness` (`CubicSmallRoots.lean`):
    `(p, q) = (1, 1)` satisfies `|4 p^3| < |D|` while `eq:r0prime`'s series is non-summable.
  - `Papers.arxiv_2606_23750.cubic_r1_r2_eq_prime_overlap` (`CubicSmallRoots.lean`): proves
    `(cubicR1 p q = cubicR1Prime p q ∧ cubicR2 p q = cubicR2Prime p q) ∨ (cubicR1 p q = cubicR2Prime p q ∧ cubicR2 p q = cubicR1Prime p q)` on the overlap domain.

---

### Note 3 — Missing `(n - 1)^(n - 1) / n^n` numerator factor in `β₁` (`CC26_4.tex:537`)

- **Source location**: Section 3.2, `CC26_4.tex:537` (`arXiv:2606.23750v2`).
- **Observation**: Equating the `χ^1` terms of `eq:notcancel` (`CC26_4.tex:525–532`) gives
  `((n - 1)^(n - 1) / n^n) * (1 + n * β₁) - β₁ = 0`, whose solution is
  `β₁ = ((n - 1)^(n - 1) / n^n) / (1 - (n - 1)^(n - 1) / n^(n - 1))` (matching the `k = 1` case of
  the `k > 1` recurrence in `CC26_4.tex:540–552` with `β₀ = 1`, `M̃₁' = 0`). The formula printed in
  `CC26_4.tex:537`, `(1 - (n - 1)^(n - 1) / n^(n - 1))^(-1)`, omits the numerator factor
  `D_n = (n - 1)^(n - 1) / n^n`.
- **Formalized disproof and repair**:
  - `Papers.arxiv_2606_23750.betaCoeff` (`DiscriminantSeriesOne.lean`) implements the repaired
    formula `discCoeff n / betaDenom n` and establishes the trinomial root theorems
    `seriesG3_eval_modified_trinomial_real` and `rEff1_eval_trinomial_real`.
  - `Papers.arxiv_2606_23750.erratumBeta1` and
    `Papers.arxiv_2606_23750.erratum_three_beta1_disproof` (`DiscriminantSeriesOne.lean`):
    proves `betaCoeff (K := ℚ) 3 1 = 4 / 15 ≠ 9 / 5 = erratumBeta1 (K := ℚ) 3` and
    `betaCoeff (K := ℝ) n 1 ≠ erratumBeta1 (K := ℝ) n` for every `n ≥ 2`.

---

### Note 4 — Incorrect denominator `n^(n - 1)` in `β̂₁` (`CC26_4.tex:661`)

- **Source location**: Section 4.1, `CC26_4.tex:661` (`arXiv:2606.23750v2`).
- **Observation**: Equating the `χ̂^1` terms in `CC26_4.tex:649–656` gives
  `((n - 1)^(n - 1) / n^n) * (-1 + n * β̂₁) - β̂₁ = 0`, whose solution is
  `β̂₁ = -(1 - (n - 1)^(n - 1) / n^(n - 1))^(-1) * ((n - 1)^(n - 1) / n^n)`. `CC26_4.tex:661` prints
  `n^(n - 1)` instead of `n^n` in the trailing factor.
- **Formalized disproof and repair**:
  - `Papers.arxiv_2606_23750.betaHatCoeff` (`DiscriminantSeriesTwo.lean`) uses the repaired value
    `-discCoeff n / betaDenom n` and yields the root theorems
    `seriesG5_eval_modified_trinomial_real` and `rEff2_eval_trinomial_real`.
  - `Papers.arxiv_2606_23750.erratumBetaHat1` and
    `Papers.arxiv_2606_23750.erratum_four_betaHat1_disproof` (`DiscriminantSeriesTwo.lean`):
    proves `betaHatCoeff (K := ℚ) 3 1 = -4 / 15 ≠ -4 / 5 = erratumBetaHat1 (K := ℚ) 3` and
    `betaHatCoeff (K := ℝ) n 1 ≠ erratumBetaHat1 (K := ℝ) n` for every `n ≥ 2`.

---

### Note 5 — Sign inversion `+ M̂_k` instead of `- M̂_k` in the `α̂_k` recurrence (`CC26_4.tex:789, 792`)

- **Source location**: Section 4.2, `CC26_4.tex:789, 792` (`arXiv:2606.23750v2`).
- **Observation**: From `CC26_4.tex:786`,
  `α̂_{k-1} = ((n - 1)^(n - 1) / n^n) * [n α̂_{k-1} + M̂_{k-1} - (n α̂_k + M̂_k)]`, solving for
  `α̂_k` gives `α̂_k = (1 - n^(n - 1) / (n - 1)^(n - 1)) * α̂_{k-1} + (M̂_{k-1} - M̂_k) / n`. Both
  `CC26_4.tex:789` and `CC26_4.tex:792` reverse the sign on `M̂_k`, printing `+ M̂_k` instead of
  `- M̂_k`.
- **Formalized disproof and repair**:
  - `Papers.arxiv_2606_23750.alphaHatCoeff` (`DiscriminantSeriesTwo.lean`) uses `(M̂_{k-1} - M̂_k) / n`
    and yields the exact implicit residual identity and `seriesG7_eval_trinomial_of_qEff3_real`.
  - `Papers.arxiv_2606_23750.erratumAlphaHat` and
    `Papers.arxiv_2606_23750.erratum_five_alphaHat2_disproof` (`DiscriminantSeriesTwo.lean`):
    proves at `n = 3, k = 2` that `alphaHatCoeff (K := ℚ) 3 2 = -19 / 36 ≠ -11 / 36 =
    erratumAlphaHat (K := ℚ) 3 2`, and `alphaHatCoeff (K := ℝ) n 2 ≠ erratumAlphaHat (K := ℝ) n 2`
    for every `n ≥ 2`.

---

### Note 6 — Lower-parameter typo `(n - 1) / n` in Section 5 eq. `(5.2)` (`CC26_4.tex:878`)

- **Source location**: Section 5, `CC26_4.tex:878` (`arXiv:2606.23750v2`).
- **Observation**: The general `_{n-1}F_{n-2}` lower parameter list printed on `CC26_4.tex:878`
  writes `2/(n-1), ..., (n-1)/n, n/(n-1)` instead of `2/(n-1), ..., (n-2)/(n-1), n/(n-1)`
  (omitting the redundant unit parameter `(n-1)/(n-1) = 1`), as confirmed by the paper's own
  explicit specializations for `n = 3, 4, 5` immediately below (`CC26_4.tex:884–888`: `3/2`;
  `2/3, 4/3`; `2/4, 3/4, 5/4`).
- **Formalized repair**:
  - `Papers.arxiv_2606_23750.fcLower` (`FussCatalanRoots.lean`) defines the exact lower parameter
    vector `(2/(n-1), ..., (n-2)/(n-1), n/(n-1))`, verified against `n = 3, 4, 5` in
    `fcParams_three`, `fcParams_four`, `fcParams_five` and against the Fuss–Catalan series in
    `fcHypergeometric_eq_evalAt_fcSeries`.

---

### Note 7 — Section 7 missing `η` factor, `G₁` vs. `G̃₁` typo, and `eq:pref` branch signs (`CC26_4.tex:980, 1005, 1025, 1029`)

- **Source location**: Section 7 (`\section{Alternative series}`, `CC26_4.tex:963–1039`, added in
  `arXiv:2606.23750v2`).
- **Observation**:
  1. `CC26_4.tex:980` writes `r^n = q α₁ ∑_{k=0}^∞ (α_{k+1} / α₁) η^k`, dropping the factor `η`
     present in line `976` (and restored in `(q α₁ η)^{1/n}` on line `1005`). The exact identity
     is `r^n = q α₁ η ∑_{k=0}^∞ (α_{k+1} / α₁) η^k`.
  2. `CC26_4.tex:1005` writes `r = (q α₁ η)^{1/n} G₁(η)` instead of `r = (q α₁ η)^{1/n} G̃₁(η)`
     (using the original series `G₁` in place of the newly defined `G̃₁` from lines `984–988`).
  3. In `eq:pref` and its comparison (`CC26_4.tex:1025, 1029`), for odd `n ≥ 3` with `1 - z > 0`,
     the prefactor matching `-(q / p) (1 - z)^{-1/n} = (q α₁ η)^{1/n} = q ((n - 1)^{n - 1} / D)^{1/n}`
     holds unconditionally for all `p ≠ 0`, `q ∈ ℝ` when `·^{1/n}` denotes the real signed `n`-th
     root (`signedNthRoot n`, extending `Real.signedCbrt`). For even `n ≥ 2` with `D > 0`, the
     principal real `n`-th root carries the sign `-sgn(p) = -|p| / p`, giving
     `-(q / p) (1 - z)^{-1/n} = -(q * |p| / p) * ((n - 1)^{n - 1} / D)^{1/n}`. At the `n`-th
     power level, `(-(q / p))^n (1 - z)^{-1} = q α₁ η = q^n (n - 1)^{n - 1} / D` holds for every
     `n ≥ 2` (even or odd) over any field of characteristic `0`.
- **Formalized witnesses and repairs (`AlternativeSeries.lean`)**:
  - `Papers.arxiv_2606_23750.seriesG1_root_pow_eq_shiftedAlpha` proves the repaired `r^n`
    identity over `ℝ` and `ℂ`, while
    `Papers.arxiv_2606_23750.section7_r_pow_missing_eta_witness` witnesses at `(n, p, q) = (3, 6, 2)`
    that omitting `η` fails.
  - `Papers.arxiv_2606_23750.seriesG1Tilde_eval_root_real_of_odd` and
    `Papers.arxiv_2606_23750.seriesG1Tilde_eval_root_real_all_n` prove the repaired root
    representations using `seriesG1Tilde` (`G̃₁`), while
    `Papers.arxiv_2606_23750.section7_G1_vs_G1Tilde_witness` proves `seriesG1Tilde ℚ 3 ≠ seriesG1 ℚ 3`
    and shows at `(n, p, q) = (3, 6, 2)` that `signedNthRoot 3 (q α₁ η) * G₁(η)` is neither equal
    to `r` nor a root of `x^3 + 6 x + 2`.
  - `Papers.arxiv_2606_23750.section7_prefactor_pow_eq`,
    `Papers.arxiv_2606_23750.section7_prefactor_eq_of_odd`, and
    `Papers.arxiv_2606_23750.section7_prefactor_eq_of_even` formalize `eq:pref` across all
    parities and sign regimes, and
    `Papers.arxiv_2606_23750.section7_fcHypergeometric_eq_kummer_seriesG1Tilde` and
    `Papers.arxiv_2606_23750.section7_cubic_seriesG1Tilde_eq_hypergeometric` establish the
    Kummer–Pfaff transformation `_{n-1}F_{n-2}(...; z) = (1 - z)^{-1/n} G̃₁(z / (z - 1))` for all
    `n ≥ 3` and the exact identification `G̃₁(η) = ₂F₁(1/3, 5/6; 3/2; η)` at `n = 3`.

---

### Note 8 — Missing `sgn(q)` factor in Appendix B `eq:Kummer_x3p` (`CC26_4.tex:1124–1129`)

- **Source location**: Appendix B, eq. `(B.4)` (`eq:Kummer_x3p`, `CC26_4.tex:1124–1129`,
  `arXiv:2606.23750v2`).
- **Observation**: Simplifying `q * √(1 / q^2)` via `√(q^2) = |q|` in `CC26_4.tex:1118–1128`
  produces a factor `q / |q| = sgn(q)` on the second term `(√D / (6 p)) ₂F₁(1/3, 2/3; 3/2; -D/(4 p^3))`.
  The printed formula `eq:Kummer_x3p` omits `q / |q|`, matching `q > 0` while flipping the sign of
  the second term when `q < 0`.
- **Formalized repair**:
  - `Papers.arxiv_2606_23750.birkelandSmallX3_eq_kummer` (`BirkelandCubic.lean`) proves the
    exact identity with `(q / |q|)` for all `p < 0`, `q ≠ 0`, `|27 q^2| < |4 p^3|`, recovering
    `eq:Kummer_x3p` verbatim for `q > 0` and identifying `x₃` with `cubicR1Prime` (`q > 0`) and
    `cubicR2Prime` (`q < 0`).

---

### Note 9 — Appendix C `_{n-1}F_{n-2}` representation at `n = 5` and `n = 7` (`CC26_4.tex:1408–1448`)

- **Source location**: Appendix C, `CC26_4.tex:1408–1448` (`arXiv:2606.23750v2`; Proposition 3.14 /
  eq. `(3.14)` general postulate
  `G₀(ξ) = _{n-1}F_{n-2}(a_n, 2a_n, …, (n-1)a_n; c_n, 2c_n, …, (n-2)c_n; ξ)` at lines
  `1408–1411`, Item 1 / eq. `(3.18)` for `n = 5` at lines `1430–1438`, and Item 2 /
  Proposition 3.20 / eq. `(3.20)` for `n = 7` at lines `1440–1448`).
- **Observation**:
  1. **Refutation of the `n = 5` reported fit (`CC26_4.tex:1430–1438`)**: While the `n = 5` numeric
     parameters `(a₅, c₅) = (0.06488215078404166, 0.06743687485964298)` match `γ₁` and `γ₂` to
     round-off accuracy, the third coefficient disagrees strictly (`₄F₃` gives `0.107417... <
     0.10742 < 0.10746 < γ₃(s₅)`).
  2. **Universal refutation at `n = 5` (`CC26_4.tex:1408–1438`)**: In fact, for the unique positive
     root `s₅` of `altScalePoly 5 s = 0` (`16 s^3 - 40 s^2 + 75 s - 125 = 0`), **no** real
     parameters `(a, c : ℝ)` can simultaneously match even `(γ₁, γ₂, γ₃)` of `seriesG0 ℝ 5 s₅`.
     Polynomial elimination modulo `16 s^3 - 40 s^2 + 75 s - 125 = 0` reduces `γ₁, γ₂, γ₃` matching
     to a degree-10 polynomial `r(a, s₅) = 0` that admits an explicit two-square decomposition plus
     strictly positive remainder on `s₅ ∈ (2.063286489, 2.063286490)`, proving `r(a, s₅) > 0` for
     all `a : ℝ`. Consequently `seriesG0 ℝ 5 s₅` is neither formally equal to any real
     `₄F₃(a, 2a, 3a, 4a; c, 2c, 3c; ξ)` series nor equal to its `Hypergeometric.generalized`
     evaluation on any open neighborhood of `0` over `ℝ` or `ℂ`.
  3. **Refutation of the `n = 7` reported fit (`CC26_4.tex:1440–1448`)**: At `(a₇, c₇) =
     (0.02844486139350898, 0.0289201297905275)` — and in fact for every `(a, c : ℝ)` within
     `10⁻¹⁰` of `(a₇, c₇)` — the linear coefficient already disagrees by more than `10⁻⁵`
     (`6 a^6 / c^5 < 0.157099 < 0.157111 < γ₁(s₇)`), ruling out decimal rounding error.
- **Formalized refutations and standing-hypothesis non-vacuity**:
  - Standing-hypothesis witnesses: `Papers.arxiv_2606_23750.exists_unique_s5` and
    `Papers.arxiv_2606_23750.exists_unique_s7` (`AltDiscriminantSeries.lean`) prove existence and
    uniqueness of positive real roots `s₅` and `s₇`.
  - `Papers.arxiv_2606_23750.erratum_six_n5_fit_disproof` (`AltDiscriminantRefutation.lean`):
    disproves `(a₅, c₅)` at `γ₃`.
  - `Papers.arxiv_2606_23750.erratum_six_n5_no_real_params`,
    `Papers.arxiv_2606_23750.erratum_six_n5_series_ne`, and
    `Papers.arxiv_2606_23750.erratum_six_n5_not_hypergeometric`
    (`AltDiscriminantRefutation.lean`): universal refutation over all `(a, c : ℝ)`, formal power
    series, and real/complex open neighborhoods of `0`.
  - `Papers.arxiv_2606_23750.erratum_alt_n7_fit_disproof` (`AltDiscriminantRefutation.lean`):
    disproves `(a₇, c₇)` and every `(a, c : ℝ)` with `|a - a₇| ≤ 10⁻¹⁰, |c - c₇| ≤ 10⁻¹⁰` at
    `γ₁` with quantitative separation `> 10⁻⁵`.
- **Downstream status**: None of the remaining claims in `CC26_4.tex` depend on the `n = 5, 7`
  `_{n-1}F_{n-2}` postulate; the closing even-`n` obstruction (`CC26_4.tex:1451–1458`) is
  independent and is formalized in `AltDiscriminantSeries.lean` (`even_altScalePoly_obstruction`,
  `even_altScalePoly_unique_real`).

---

### Minor Typographical / Notational Misprints in `CC26_4.tex`

The following local notation typos in `CC26_4.tex` (`arXiv:2606.23750v2`) were normalized
consistently in the Lean formalization:
- `CC26_4.tex:467`: `G_2(\chi)` for `G_2(\eta)`.
- `CC26_4.tex:618`: `G_1` for `G_5`.
- `CC26_4.tex:699`: `G_6(\chi_{\rm eff,2})` for `G_5(\hat{\chi}_{\rm eff,2})` (equal to `G_6`).
- `CC26_4.tex:723`: `(1 - \chi)` for `(1 - \hat{\chi})`.
- `CC26_4.tex:768, 778, 780, 799, 801, 807`: `M_2, M_3`, `\alpha_1`, `\tilde{\eta}` for
  `\hat{M}_2, \hat{M}_3`, `\hat{\alpha}_1`, `\hat{\eta}`.
- `CC26_4.tex:829`: `G_6(\chi_{\rm eff,3})` for `G_7(\hat{\eta}_{\rm eff,3})` (and `G_6` at
  `CC26_4.tex:839` for `G_8`).
- `CC26_4.tex:992, 1003, 1029`: `G^n` for `\tilde{G}_1^n`, `\tilde{M}_k` for
  `\tilde{M}_{\rm alt,\,k}`, and omitted matching minus signs in `\alpha_1` and `\eta` on line
  `1029` (whose product cancels).
- `CC26_4.tex:1440, 1447`: `s_5` for `s_7` and `6^6 p^5` for `6^6 p^7` (and missing `\Bigl(`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_23750'
```
