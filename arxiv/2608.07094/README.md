# An Extension of Ramanujan–Guinand Identity for the Dedekind Zeta Function (`arXiv:2608.07094v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Diksha Rani Bansal and Bibekananda Maji's paper on a number-field analogue of the Ramanujan–Guinand identity for the Dedekind zeta function $\zeta_{\mathbb{F}}(s)$, its converse functional equation, specializations at $z = 0$ and $z = 1$, and new series formulas for $\zeta_{\mathbb{F}}(2)$ and $\zeta_{\mathbb{F}}(2m + 1)$.

## Source & Attribution

- **Title**: *An extension of Ramanujan-Guinand identity for the Dedekind zeta function and a new formula for $\zeta_\mathbb{F}(2)$ and $\zeta_\mathbb{F}(2m+1)$*
- **Author(s)**: Diksha Rani Bansal, Bibekananda Maji
- **Copyright**: Copyright © 2026 Diksha Rani Bansal, Bibekananda Maji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07094 (`arXiv:2608.07094`, formalized from `arXiv:2608.07094v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Faithfulness

- **Standard Lean axioms only**: Every theorem, corollary, lemma, and counterexample in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external conjectured axioms or axiomatized pillars.
- **Faithfulness & Repaired Discrepancies**: All compiled mathematical definitions, prerequisites (Sections 1 and 3), main identities, special cases, and odd/even zeta-value formulas (Section 2 and Section 4) are formalized over canonical `NumberField`, `TauCeti.LFunctions.dedekindZetaC`, `NumberField.Hecke.completedDedekindZeta`, `Complex.besselKC`, `Complex.steenLog`/`Complex.steenV`, and `ModularForm.eta` objects. Minor statement discrepancies in the source preprint (a sign error in Theorem 2.6, the principal-branch sector $|\mathrm{Arg}(x)| < \pi d / 2$ vs. $\mathrm{Re}(x) > 0$ / universal cover $|\mathrm{Im}(u)| < \pi d / 2$ for $d \ge 2$, the $\max(\mathrm{Re}(z), 0)$ exponent in the divisor-sum bound, excluded poles $\{0, 1, -1\}$ and $\{0, 1, -z, 1 - z\}$, and $x = -i z$ in Remark 2) are accompanied by formal counterexamples and repaired formulations; see [Formalization Notes](#formalization-notes).
- **Numerical Table**: Table 1 reports *Mathematica* floating-point approximations for five quadratic fields; those numerical evaluations are not proved formally, while the underlying symbolic identity for $\zeta_{\mathbb{F}}(2)$ (`dedekindZetaC_two_eq`) is proved for all number fields.

## Module Map

### Paper Modules (`Papers/arxiv_2608_07094/`)

- [`Papers/arxiv_2608_07094.lean`](Papers/arxiv_2608_07094/): root export module importing all seven paper modules.
- [`Defs.lean`](Papers/arxiv_2608_07094/Defs.lean): completed Riemann and Dedekind zeta functions (`riemannOmega`, `completedZetaOmega`), class-number Laurent invariants (`absDiscr`, `laurentLeadZero`, `zetaResidueOne`, `laurentSubleadZero`, `omegaZeroConst`), Eq. (3.7) Laurent expansion at $s = 0$, vertical-strip exponential decay, generalized divisor sums (`divisorSumC`, `fieldDivisorSum`), sharp growth bounds (`fieldDivisorSum_isBigO_rpow`, `fieldDivisorSum_isBigO_rpow_max`), and Dirichlet series (`hasSum_fieldDivisorSum_div_cpow`).
- [`SteenKernel.lean`](Papers/arxiv_2608_07094/SteenKernel.lean): evaluation of the 2-parameter Steen function via `Complex.besselKC`, number-field Steen parameters (`steenParamsF`), universal-cover and principal-branch kernels (`steenVFLog`, `steenVF`), duplicated Mellin–Barnes integral and forward Mellin transform (Lemma 3.1), parameter reflection symmetry (Lemma 3.2), and Legendre duplication reduction at $z = 1$.
- [`MainIdentity.lean`](Papers/arxiv_2608_07094/MainIdentity.lean): number-field Steen series (`fieldSteenSeriesLog`, `fieldSteenSeries`), uniform vertical decay, Mellin–Barnes integral representation, four-pole rectangular contour shift and residue calculation, Theorem 2.1 (`guinandIotaLog_eq`, `guinandIota_eq`), and Corollary 2.3 (`ramanujanGuinandLHS_eq`).
- [`Converse.lean`](Papers/arxiv_2608_07094/Converse.lean): non-circular proof of Theorem 2.2 (`omegaPairDirichlet`, `converseSplitContinuation`, `completedZetaOmega_mul_one_sub_of_guinandIota`) deriving $\Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z) = \Omega_{\mathbb{F}}(1 - s)\Omega_{\mathbb{F}}(1 - s - z)$ directly from the Ramanujan–Guinand transformation without invoking the Dedekind zeta functional equation.
- [`SpecialCases.lean`](Papers/arxiv_2608_07094/SpecialCases.lean): continuity in $z$, Theorem 2.4 (`guinandIotaZeroLog_eq`, `guinandIotaZero_eq`), Corollary 2.5 (`koshliakovLHS_eq`), repaired Theorem 2.6 (`guinandEtaSeriesLog_eq`, `guinandEtaSeries_eq`), Corollary 2.7 (`divisorSumExpSeries_sub_inv`), and Remark 2 (`eta_neg_inv_eq_cpow_mul_eta` for `ModularForm.eta`).
- [`ZetaValues.lean`](Papers/arxiv_2608_07094/ZetaValues.lean): Theorem 2.8 (`dedekindZetaC_two_mul_sinh_eq`, `dedekindZetaC_two_mul_sub_inv`), Remark 3 (`dedekindZetaC_two_eq`), Theorem 2.9 (`dedekindZetaC_two_mul_add_one_eq_log`, `dedekindZetaC_two_mul_add_one_eq`), Remark 4 (`dedekindZetaC_two_mul_add_one_eq_of_root`, `dedekindZetaC_five_eq`), and non-degenerate witnesses on $\mathbb{Q}$, `CyclotomicField 4 ℚ`, and `CyclotomicField 5 ℚ`.
- [`Errata.lean`](Papers/arxiv_2608_07094/Errata.lean): genuine-carrier counterexamples for the sign discrepancy in Theorem 2.6 (`printed_theorem26_false_rat`, `printed_theorem26_false_every_field`) and the printed principal-branch domain $|\mathrm{Arg}(x)| < \pi d / 2$ on `CyclotomicField 4 ℚ` and `CyclotomicField 5 ℚ` (`printed_theorem21_false_cyclotomic5`, `guinandEtaSeries_printed_domain_false_cyclotomic5`, `printed_theorem28_false_cyclotomic5`, `printed_lemma32_false_cyclotomic5`).

### Reusable Supporting Modules (`PaperLib/`)

- `PaperLib/Analysis/SpecialFunctions/ModifiedBessel/ComplexMellin.lean`: complex-order, complex-argument modified Bessel function `Complex.besselKC` on $\mathrm{Re}(z) > 0$, Basset–Macdonald integral, $K_{1/2}$ evaluation, Mellin transform, and Mellin–Barnes inversion.
- `PaperLib/Analysis/SpecialFunctions/SteenFunction.lean`: Steen function `Complex.steenLog` on $\{|\mathrm{Im}(u)| < \pi n / 2\}$ and `Complex.steenV` off $(-\infty, 0]$, contour shift invariance, holomorphy, rapid decay, Mellin transform, parameter shift, Legendre duplication, and exponential reduction.
- `PaperLib/NumberTheory/ClassFieldHecke/DedekindZetaZero.lean`: holomorphic continuation of `dedekindZetaC` on $\mathbb{C} \setminus \{1\}$, complex Laurent/Taylor expansions at $s = 1$ and $s = 0$, Chandrasekharan–Narasimhan bound `dedekindZetaCoeff_isBigO_rpow`, and vertical-strip exponential decay of `dedekindXi`.

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2608.07094v1`) | Lean Declaration (`Papers.arxiv_2608_07094.*`) | Notes |
| --- | --- | --- |
| Eq. (1.1) $\Omega(s) = \Omega(1-s)$ | `riemannOmega`, `riemannOmega_one_sub` | `Defs.lean` |
| Eqs. (1.7)–(1.8) $\Omega_{\mathbb{F}}(s) = \Omega_{\mathbb{F}}(1-s)$ | `completedZetaOmega`, `completedZetaOmega_one_sub` | `Defs.lean` |
| Eqs. (1.9)–(1.10) $C_{\mathbb{F}}$, $H_{\mathbb{F}}$ | `laurentLeadZero`, `zetaResidueOne`, `sqrt_absDiscr_mul_zetaResidueOne` | `Defs.lean` |
| Eq. (1.12) $\sigma_{\mathbb{F}, z}(n)$ | `fieldDivisorSum`, `fieldDivisorSum_eq_cpow_mul_neg` | `Defs.lean` |
| Eq. (1.13) $\sigma_{\mathbb{F}, z}(n) \ll n^{\mathrm{Re}(z)+\varepsilon}$ | `fieldDivisorSum_isBigO_rpow`, `fieldDivisorSum_isBigO_rpow_max` | Requires $\mathrm{Re}(z) \ge 0$ (`not_fieldDivisorSum_rat_isBigO_rpow`) |
| Eq. (1.14) Dirichlet series | `hasSum_fieldDivisorSum_div_cpow` | `Defs.lean` |
| Eqs. (1.15), (1.17) $V(x \mid a)$ and $V_{\mathbb{F}, z}$ | `Complex.steenLog`, `Complex.steenV`, `steenVFLog`, `steenVF` | `SteenFunction.lean`, `SteenKernel.lean` |
| Theorem 2.1 (Eqs. (2.1)–(2.2), $\mathcal{I}_{\mathbb{F}, z}(x) = \mathcal{I}_{\mathbb{F}, -z}(1/x)$) | `guinandIotaLog_eq`, `guinandIota_eq` | Repaired domain $\mathrm{Re}(x) > 0$ / $|\mathrm{Im}(u)| < \pi d / 2$, $z \notin \{0, \pm 1\}$ |
| Theorem 2.2 (Converse functional equation) | `completedZetaOmega_mul_one_sub_of_guinandIota` | Non-circular derivation on $\mathbb{C} \setminus \{0, 1, -z, 1 - z\}$ |
| Corollary 2.3 (Ramanujan–Guinand on $\mathbb{Q}$) | `ramanujanGuinandLHS_eq` | `MainIdentity.lean` |
| Theorem 2.4 ($z = 0$ specialization) | `guinandIotaZeroLog_eq`, `guinandIotaZero_eq` | `SpecialCases.lean` |
| Corollary 2.5 (Ramanujan–Koshliakov on $\mathbb{Q}$) | `guinandIotaZero_rat_eq_koshliakovLHS`, `koshliakovLHS_eq` | `SpecialCases.lean` |
| Theorem 2.6 (Eqs. (2.3)–(2.4), $z = 1$ specialization) | `guinandEtaSeriesLog_eq`, `guinandEtaSeries_eq` | Repaired `+` sign and domain (`Errata.lean`) |
| Corollary 2.7 (Eq. (2.5)) & Remark 2 ($\log \eta$) | `divisorSumExpSeries_sub_inv`, `eta_neg_inv_eq_cpow_mul_eta` | Uses $x = -i z$ on `UpperHalfPlane` |
| Theorem 2.8 (Eq. (2.6)) & Remark 3 ($\zeta_{\mathbb{F}}(2)$) | `dedekindZetaC_two_mul_sinh_eq`, `dedekindZetaC_two_mul_sub_inv`, `dedekindZetaC_two_eq` | `ZetaValues.lean` |
| Theorem 2.9 & Remark 4 ($\zeta_{\mathbb{F}}(2m + 1)$, $\zeta_{\mathbb{F}}(5)$) | `dedekindZetaC_two_mul_add_one_eq_log`, `dedekindZetaC_two_mul_add_one_eq`, `dedekindZetaC_two_mul_add_one_eq_of_root`, `dedekindZetaC_five_eq` | `ZetaValues.lean` |
| Eq. (3.7) Laurent series of $\Omega_{\mathbb{F}}(s)$ at $0$ | `omegaZeroConst`, `isBigO_completedZetaOmega_sub_laurent_zero` | `Defs.lean` |
| Lemma 3.1 (Mellin transform of $V_{\mathbb{F}, z}$) | `integrableOn_cpow_mul_steenVF_sq`, `mellin_steenVF_sq` | `SteenKernel.lean` |
| Lemma 3.2 (Eq. (3.9), $V_{\mathbb{F}, z}(x^2) = x^z V_{\mathbb{F}, -z}(x^2)$) | `steenVFLog_two_mul_eq`, `steenVF_sq_eq` | Repaired domain $\mathrm{Re}(x) > 0$ / $|\mathrm{Im}(u)| < \pi d / 2$ |

## Formalization Notes

All notes below concern `Number_field_analogue_of_Guinand_s_identity.tex` in `arXiv:2608.07094v1`. Every discrepancy is a minor repairable discrepancy: all definitions, prerequisites, and main results are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with repaired statements proved alongside formal counterexamples to the unamended source wording.

### 1. Sign Discrepancy in Theorem 2.6 (Eq. (2.3))

- **Source location**: Theorem 2.6, Eq. (2.3) (`Number_field_analogue_of_Guinand_s_identity.tex:338`) and derivation in Section 4 (`Number_field_analogue_of_Guinand_s_identity.tex:790`).
- **Printed statement**:
  $$\mathcal{L}_{\mathbb{F}}(x) = \mathcal{L}_{\mathbb{F}}\left(\frac{1}{x}\right) - 2^{2r_1 + 2r_2} \pi^{r_2} C_{\mathbb{F}}^2 \log(x).$$
- **Analysis**: In Eq. (4.18) (`Number_field_analogue_of_Guinand_s_identity.tex:779-780`), the logarithmic term appears on the left-hand side with coefficient $+2^{r_1+r_2}\sqrt{D} C_{\mathbb{F}} H_{\mathbb{F}}$. Substituting the class-number relation $\sqrt{D} H_{\mathbb{F}} = -2^{r_1}(2\pi)^{r_2} C_{\mathbb{F}}$ changes the sign on the left-hand side to $-2^{2r_1+2r_2}\pi^{r_2} C_{\mathbb{F}}^2 \log(x)$, which moves to the right-hand side with a **`+`** sign:
  $$\mathcal{L}_{\mathbb{F}}(x) = \mathcal{L}_{\mathbb{F}}\left(\frac{1}{x}\right) + 2^{2r_1 + 2r_2} \pi^{r_2} C_{\mathbb{F}}^2 \log(x).$$
  Notice that Theorem 2.8 (Eq. (2.6)) and Corollary 2.7 (Eq. (2.5)) already match the repaired `+` sign.
- **Formal disproofs**:
  - `Papers.arxiv_2608_07094.printed_theorem26_false_rat` (disproof over $\mathbb{Q}$ at $x = 2$),
  - `Papers.arxiv_2608_07094.printed_theorem26_false_every_field` (disproof over every number field $\mathbb{F}$ at $x = 2$),
  - `Papers.arxiv_2608_07094.not_forall_printed_theorem26`.
- **Repaired theorems**: `Papers.arxiv_2608_07094.guinandEtaSeriesLog_eq` and `Papers.arxiv_2608_07094.guinandEtaSeries_eq`.

### 2. Principal-Branch Domain $|\mathrm{Arg}(x)| < \pi d / 2$ for Degree $d \ge 2$

- **Source locations**: Theorem 2.1 (Eq. (2.1)), Theorem 2.4, Theorem 2.6 (Eq. (2.3)), Theorem 2.8 (Eq. (2.6)), Theorem 2.9, and Lemma 3.2 (Eq. (3.9)).
- **Printed statement**: Statements involving principal-branch powers $x^\alpha$ and $V_{\mathbb{F}, z}((\pi^d n x / D)^2)$ (or $V_{\mathbb{F}, z}(x^2)$) are stated for $x \neq 0$ with principal argument $|\mathrm{Arg}(x)| < \pi d / 2$ ($\mathrm{Arg}(x) \in (-\pi, \pi]$).
- **Analysis**: When $d = [\mathbb{F} : \mathbb{Q}] \ge 2$, the sector $|\mathrm{Arg}(x)| < \pi d / 2$ enters $\mathrm{Re}(x) \le 0$ (for $d = 2$ at $x = -1 + i$, where $\mathrm{Arg}(-1 + i) = 3\pi / 4 < \pi$, verified in `neg_one_add_I_mem_printed_domain_cyclotomic4` on `CyclotomicField 4 ℚ`; for $d \ge 3$ at $x = -1$, where $|\mathrm{Arg}(-1)| = \pi < \pi d / 2$, verified in `neg_one_mem_printed_domain_cyclotomic5` on `CyclotomicField 5 ℚ`). On $\mathrm{Re}(x) \le 0$, the squared argument $(\pi^d n x / D)^2$ (or $x^2$) crosses the branch cut $(-\infty, 0]$ of the principal logarithm so $\log(x^2) \neq 2\log(x)$ and $S_{\mathbb{F}, z}$, $V_{\mathbb{F}, z}(x^2)$, and $x^\alpha$ fail to analytically continue along the same sheet.
- **Formal disproofs on `CyclotomicField 5 ℚ` ($d = 4$, $x = -1$)**:
  - Theorem 2.1: `Papers.arxiv_2608_07094.printed_theorem21_false_cyclotomic5`, `not_forall_printed_theorem21_cyclotomic5`;
  - Theorem 2.6 (both `+` and `-` signs): `Papers.arxiv_2608_07094.guinandEtaSeries_printed_domain_false_cyclotomic5`;
  - Theorem 2.8: `Papers.arxiv_2608_07094.printed_theorem28_false_cyclotomic5`;
  - Lemma 3.2: `Papers.arxiv_2608_07094.printed_lemma32_false_cyclotomic5`.
- **Repaired theorems**: Every identity holds on the full universal cover $|\mathrm{Im}(u)| < \pi d / 2$ under $x = e^u$ (`guinandIotaLog_eq`, `guinandIotaZeroLog_eq`, `guinandEtaSeriesLog_eq`, `dedekindZetaC_two_mul_sinh_eq`, `dedekindZetaC_two_mul_add_one_eq_log`, `steenVFLog_two_mul_eq`) and on the principal-branch right half-plane $\mathrm{Re}(x) > 0$ (`guinandIota_eq`, `guinandIotaZero_eq`, `guinandEtaSeries_eq`, `dedekindZetaC_two_mul_sub_inv`, `dedekindZetaC_two_mul_add_one_eq`, `steenVF_sq_eq`).

### 3. Generalized Divisor Sum Bound (Eq. (1.13))

- **Source location**: Section 1, Eq. (1.13) (`Number_field_analogue_of_Guinand_s_identity.tex:246`).
- **Printed statement**: $\sigma_{\mathbb{F}, z}(n) \ll n^{\mathrm{Re}(z) + \varepsilon}$ for any $\varepsilon > 0$.
- **Analysis**: Because the $d = 1$ term contributes $\mathtt{a}_{\mathbb{F}}(n) \cdot 1^z = \mathtt{a}_{\mathbb{F}}(n)$ (and $\sigma_{\mathbb{Q}, z}(n) \ge 1$), $\sigma_{\mathbb{F}, z}(n)$ cannot be $O(n^{\mathrm{Re}(z) + \varepsilon})$ when $\mathrm{Re}(z) + \varepsilon < 0$ (disproved on $\mathbb{Q}$ in `Papers.arxiv_2608_07094.not_fieldDivisorSum_rat_isBigO_rpow`). The sharp estimate for all $z \in \mathbb{C}$ is $O(n^{\max(\mathrm{Re}(z), 0) + \varepsilon})$ (`fieldDivisorSum_isBigO_rpow_max`), and $O(n^{\mathrm{Re}(z) + \varepsilon})$ holds whenever $\mathrm{Re}(z) \ge 0$ (`fieldDivisorSum_isBigO_rpow`).

### 4. Excluded Poles at $z \in \{0, 1, -1\}$ in Theorem 2.1 and $s \in \{0, 1, -z, 1 - z\}$ in Theorem 2.2

- **Source locations**: Theorem 2.1 (`Number_field_analogue_of_Guinand_s_identity.tex:281-291`) and Theorem 2.2 (`Number_field_analogue_of_Guinand_s_identity.tex:298-304`).
- **Analysis**: Because $\Omega_{\mathbb{F}}(\pm z)$ has simple poles at $z \in \{0, 1, -1\}$ (which the paper resolves by taking limits in Section 4 for $z = 0$ and $z = 1$), `guinandIotaLog_eq` and `guinandIota_eq` assume $z \neq 0$, $z \neq 1$, $z \neq -1$, while the limiting identities at $z = 0$ and $z = 1$ are proved separately in `SpecialCases.lean`. Similarly, Theorem 2.2's functional equation $\Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z) = \Omega_{\mathbb{F}}(1 - s)\Omega_{\mathbb{F}}(1 - s - z)$ (`completedZetaOmega_mul_one_sub_of_guinandIota`) is formalized away from the simple poles $s \in \{0, 1, -z, 1 - z\}$.

### 5. Substitution in Remark 2 and Typographical Notes

- **Remark 2 (`Number_field_analogue_of_Guinand_s_identity.tex:373`)**: For $z \in \mathbb{H}$ (`UpperHalfPlane`), the substitution $x = i / z$ gives $\mathrm{Im}(-1/z)$ rather than $\mathrm{Re}(x) > 0$ with $e^{-2\pi n x} = e^{2\pi i n z}$. Setting $x = -i z$ (so $\mathrm{Re}(x) = \mathrm{Im}(z) > 0$, $x^{-1} = i/z = -i(-1/z)$, and $e^{-2\pi n x} = e^{2\pi i n z}$) gives the stated equivalence between Corollary 2.7 and $\log(\eta(-1/z)) - \log(\eta(z)) = \frac{1}{2}\log(-iz)$ (`divisorSumExpSeries_iff_etaLogSeries_transform`, `eta_neg_inv_eq_cpow_mul_eta`).
- **Remark 4 (`Number_field_analogue_of_Guinand_s_identity.tex:411`)**: The primitive $2(m + 1)$-th root of unity $x = e^{i\pi/(m+1)}$ has $\mathrm{Re}(x) > 0$ for $m \ge 2$ (`exp_pi_div_succ_re_pos`, `dedekindZetaC_five_eq`), while at $m = 1$ ($x = i$, $\mathrm{Re}(i) = 0$) the logarithmic-chart theorem (`dedekindZetaC_two_mul_add_one_eq_log_of_root`) still applies at $u = i\pi/2$ whenever $d \ge 2$.
- **Proof typos**: In Eq. (4.11) (proof of Theorem 2.4, line 709), $(\pi^d x / (Dx))^2$ appears for $(\pi^d n / (Dx))^2$ and outer brackets are omitted around the limit expression on line 712; in the first (unnumbered) displayed equation in the proof of Theorem 2.2 (line 653), `d x` appears for `d t`.
