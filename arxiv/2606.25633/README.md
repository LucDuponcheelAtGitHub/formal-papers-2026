# Complex Symmetric Generalized Product Type Operators on Weighted Bergman Spaces (`arXiv:2606.25633`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aakriti Sharma, *"Complex symmetric generalized product type operators on weighted Bergman spaces"*, `arXiv:2606.25633` (`math.FA`, 2026).

## Scope & Verification

Every compiled definition, construction, lemma, and theorem of `WDCO_on_Bergman_spaces.tex` (lines 1–567 up to `\end{document}`) is formalized inside `namespace Papers.arxiv_2606_25633` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero unproved hypotheses. Six mathematical discrepancies in the compiled preprint are documented in `## Formalization Notes` alongside compiling counterexamples on weighted Bergman spaces and sharp repaired characterizations.

## Canonical Carriers & Conventions

- **Weighted Bergman Hilbert space $\mathcal{A}_\beta^2$**: `Complex.DiskWeightedBergmanSpace 2 β` (`[Fact (-1 < β)]`) over the open unit disk `Metric.ball (0 : ℂ) 1` equipped with the normalized radial area measure `Complex.weightedDiskAreaMeasure β` (having reproducing kernel $K_\xi(z) = (\beta + 1)(1 - \overline{\xi} z)^{-(\beta + 2)}$; the constant factor $\beta + 1$ cancels identically in all operator identities, self-adjointness, complex symmetry, normality, and spectral statements).
- **Reproducing kernels & monomial Hilbert basis**: `Complex.DiskWeightedBergmanSpace.reproducingKernel β ξ hξ`, `Complex.DiskWeightedBergmanSpace.derivReproducingKernel β n ξ hξ`, `Complex.DiskWeightedBergmanSpace.monomial 2 β k`, and `Complex.DiskWeightedBergmanSpace.orthonormalBasis β`.
- **Weighted composition-differentiation operators $W_{u,\vartheta}^n$**: `Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ` and `Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW`.
- **Conjugations, operator classes & spectra**: `InnerProductSpace.IsConjugation`, `ContinuousLinearMap.IsCSymmetric`, `Complex.DiskWeightedBergmanSpace.flipConjugation β`, `Complex.DiskWeightedBergmanSpace.moebiusConjugation`, `IsSelfAdjoint`, `IsStarNormal`, `spectrum ℂ`, `Module.End.HasEigenvalue`, and `Module.End.HasEigenvector`.
- **Positive-integer convention in Theorem 5**: Throughout the paper (e.g., lines 243, 339, and 490), $\mathbb{N}$ denotes the positive integers $\{1, 2, \dots\}$, formalized as `1 ≤ n` in `theorem5_spectrum_and_eigenvalues`; `Spectrum.lean` also provides `theorem5_spectrum_of_norm_lt_one` for all `n : ℕ` (including `n = 0`) whenever `‖c‖ < 1 ∨ a = 0`.

## Module Map

- `Papers/arxiv_2606_25633.lean`: Umbrella module re-exporting all five formalization leaves.
- `Papers/arxiv_2606_25633/Basic.lean`: Section 1 Definitions 1 and 2 (`definition1_isConjugation_iff`, `definition2_cSymmetric_iff`, `definition2_selfAdjoint_iff`, `definition2_normal_iff`), Möbius conjugation involution criterion (`moebiusConjugation_isConjugation_iff`), Section 1 formalization notes 1 and 4 counterexamples, Section 2 Lemma 1 (`lemma1_adjoint_reproducingKernel`, `lemma1_adjoint_reproducingKernel_apply`), and shared kernel/analytic helpers.
- `Papers/arxiv_2606_25633/ComplexSymmetric.lean`: Section 2 Theorem 1 (`theorem1_complexSymmetric_iff`), Note 2 counterexamples (`erratum2_zeroWeight_counterexample`, `erratum2_missingFactorial_counterexample`), and joint non-vacuity witness (`theorem1_nonvacuity_witness`).
- `Papers/arxiv_2606_25633/SelfAdjoint.lean`: Section 2 Theorem 2 (`theorem2_selfAdjoint_iff`, `theorem2_selfAdjoint_coeffs`), Note 3 counterexamples (`erratum3_converse_counterexample`, `erratum3_forward_counterexample`), and joint non-vacuity witness (`theorem2_nonvacuity_witness`).
- `Papers/arxiv_2606_25633/Normality.lean`: Section 3 Theorems 3 and 4 (`theorem3_normal_iff`, `theorem4_normal_iff`, `theorem4_normal_zero_symbol_iff`), Formalization notes 5 and 6 counterexamples (`erratum5_theorem3_missingFactorial_counterexample`, `erratum6_theorem4_nonzeroConstSymbol_counterexample`, `erratum6_theorem4_firstDeriv_counterexample`), and joint non-vacuity witnesses (`theorem3_nonvacuity_witness`, `theorem4_nonvacuity_witness`).
- `Papers/arxiv_2606_25633/Spectrum.lean`: Section 3 Theorem 5 (`theorem5_spectrum_and_eigenvalues`, `theorem5_spectrum_of_norm_lt_one`, `theorem5_monomial_hasEigenvector`, `theorem5_iteratedDeriv_zero`, `theorem5_eigenvalue_mem`) and joint non-vacuity witness (`theorem5_nonvacuity_witness`).

## Source-to-Lean Correspondence

| Compiled Source (`WDCO_on_Bergman_spaces.tex`) | Lean Declarations (`namespace Papers.arxiv_2606_25633`) | Module |
|:--- |:--- |:--- |
| Section 1, Definition 1 (lines 143–153) | `definition1_isConjugation_iff` | `Basic.lean` |
| Section 1, Definition 2 (lines 155–162) | `definition2_cSymmetric_iff`, `definition2_selfAdjoint_iff`, `definition2_normal_iff`, `erratum4_norm_adjoint_eq_not_normal`, `erratum4_l2_norm_adjoint_eq_not_normal` | `Basic.lean` |
| Section 1, Conjugation $J W_{u_\alpha, \vartheta_\alpha}$ (lines 170–187) | `moebiusConjugation_isConjugation_iff`, `erratum1_swappedSymbol_not_mapsTo`, `erratum1_moebiusConjugation_not_isConjugation` | `Basic.lean` |
| Section 2, Lemma 1 (lines 200–206) | `lemma1_adjoint_reproducingKernel`, `lemma1_adjoint_reproducingKernel_apply` | `Basic.lean` |
| Section 2, Theorem 1 (`\label{1t}`, lines 208–217) | `theorem1_complexSymmetric_iff`, `erratum2_zeroWeight_counterexample`, `erratum2_missingFactorial_counterexample`, `theorem1_nonvacuity_witness` | `ComplexSymmetric.lean` |
| Section 2, Theorem 2 (`\label{2t}`, lines 316–322) | `theorem2_selfAdjoint_iff`, `theorem2_selfAdjoint_coeffs`, `erratum3_converse_counterexample`, `erratum3_forward_counterexample`, `theorem2_nonvacuity_witness` | `SelfAdjoint.lean` |
| Section 3, Theorem 3 (`\label{3}`, lines 398–404) | `theorem3_normal_iff`, `erratum5_theorem3_missingFactorial_counterexample`, `theorem3_nonvacuity_witness` | `Normality.lean` |
| Section 3, Theorem 4 (`\label{4}`, lines 432–438) | `theorem4_normal_iff`, `theorem4_normal_zero_symbol_iff`, `erratum6_theorem4_nonzeroConstSymbol_counterexample`, `erratum6_theorem4_firstDeriv_counterexample`, `theorem4_nonvacuity_witness` | `Normality.lean` |
| Section 3, Theorem 5 (`\label{5}`, lines 471–477) | `theorem5_spectrum_and_eigenvalues`, `theorem5_spectrum_of_norm_lt_one`, `theorem5_monomial_hasEigenvector`, `theorem5_iteratedDeriv_zero`, `theorem5_eigenvalue_mem`, `theorem5_nonvacuity_witness` | `Spectrum.lean` |

## Formalization Notes

**Paper**: Aakriti Sharma, *"Complex symmetric generalized product type operators on weighted Bergman spaces"*, `arXiv:2606.25633` (`WDCO_on_Bergman_spaces.tex`, lines 1–567 up to `\end{document}`).

Each entry below records a discrepancy in a compiled statement or formula of `arXiv:2606.25633` under the paper's standing assumptions, together with the verified counterexample(s) and amended theorem(s) proved under standard Lean axioms in `namespace Papers.arxiv_2606_25633`.

---

### 1. Section 1 (`WDCO_on_Bergman_spaces.tex`, lines 171–187): Transposed weight/symbol formulas and omitted involution relation for $J W_{u_\alpha, \vartheta_\alpha}$

- **Compiled source**: Displays
  $$u_\alpha(z) = \kappa \, \frac{\alpha - z}{1 - \overline{\alpha} z}, \qquad \vartheta_\alpha(z) = \frac{(1 - |\alpha|^2)^{(\beta + 2)/2}}{(1 - \overline{\alpha} z)^{\beta + 2}}$$
  with $\alpha \in \mathbb{D}$ and $|\kappa| = 1$, transposing the kernel-normalized weight and the disk automorphism from Zorboska (2018) and Jiang–Han–Zhou (2020), and omitting the involution condition $\kappa \alpha = \overline{\alpha}$ needed for $(J W_{u_\alpha, \vartheta_\alpha})^2 = I$. In Section 2 (lines 226–228 and 252), the proof of Theorem 1 uses the intended weight $u_\alpha(z) = (1 - |\alpha|^2)^{(\beta + 2)/2} / (1 - \overline{\alpha} z)^{\beta + 2}$, symbol $\vartheta_\alpha(z) = \kappa (\alpha - z) / (1 - \overline{\alpha} z)$, and relation $\kappa \alpha = \overline{\alpha}$.
- **Counterexamples (`Papers/arxiv_2606_25633/Basic.lean`)**:
  - `Papers.arxiv_2606_25633.erratum1_swappedSymbol_not_mapsTo`: for $\beta = 0$ and $\alpha = 1/2 \in \mathbb{D}$, the displayed $\vartheta_\alpha$ evaluates to $4/3 \notin \mathbb{D}$ at $z = 1/2$ and therefore is not a holomorphic self-map of $\mathbb{D}$.
  - `Papers.arxiv_2606_25633.erratum1_moebiusConjugation_not_isConjugation`: for $\beta = 0$, $\alpha = 1/2 \in \mathbb{D}$, and $\kappa = i$ ($|\kappa| = 1$, $\kappa \alpha \neq \overline{\alpha}$), the antiunitary operator $J W_{u_\alpha, \vartheta_\alpha}$ on $A_0^2(\mathbb{D})$ is not an involutive conjugation.
- **Formalized statement**: `Complex.DiskWeightedBergmanSpace.moebiusConjugation` and `Papers.arxiv_2606_25633.moebiusConjugation_isConjugation_iff` (`Basic.lean`), showing that $J W_{u_\alpha, \vartheta_\alpha}$ is a conjugation on $A_\beta^2(\mathbb{D})$ if and only if $\kappa \alpha = \overline{\alpha}$.

---

### 2. Section 1, Definition 2(3) (`WDCO_on_Bergman_spaces.tex`, line 160): Operator-norm equality $\|L\| = \|L^*\|$ in place of pointwise norm equality

- **Compiled source**: Defines a bounded linear operator $L$ on a complex Hilbert space $\mathcal{H}$ to be normal if $L L^* = L^* L$, *"or equivalently, $\|L\| = \|L^*\|$"*, whereas operator-norm equality $\|L\| = \|L^*\|$ holds for every bounded linear operator (normality is equivalent to $\|L x\| = \|L^* x\|$ for all $x \in \mathcal{H}$).
- **Counterexamples (`Papers/arxiv_2606_25633/Basic.lean`)**:
  - `Papers.arxiv_2606_25633.erratum4_norm_adjoint_eq_not_normal`: the bounded weighted composition operator $W_{1, 1/2}^0$ on $A_0^2(\mathbb{D})$ satisfies $\|W_{1, 1/2}^0\| = \|(W_{1, 1/2}^0)^*\|$ yet is not normal.
  - `Papers.arxiv_2606_25633.erratum4_l2_norm_adjoint_eq_not_normal`: unilateral backward-shift witness on $\ell^2(\mathbb{N}, \mathbb{C})$.
- **Formalized statement**: `Papers.arxiv_2606_25633.definition2_normal_iff` (`IsStarNormal`, `Basic.lean`).

---

### 3. Section 2, Theorem 1 (`\label{1t}`, `WDCO_on_Bergman_spaces.tex`, lines 208–217 and 260–264): Omitted $u \not\equiv 0$ hypothesis and $1 / n!$ Taylor factor

- **Compiled source**: Characterizes $J W_{u_\alpha, \vartheta_\alpha}$-complex symmetry of $W_{u,\vartheta}^n$ on $A_\beta^2(\mathbb{D})$ without assuming $u \not\equiv 0$ (unlike Theorems 2–4, which state that $u$ is non-zero; line 243 factors $u(z) = (z - \overline{\alpha})^j g(z)$ with $g(\overline{\alpha}) \neq 0$) and identifies $g(\overline{\alpha})$ on line 264 with $u^{(n)}(\overline{\alpha})$ rather than $u^{(n)}(\overline{\alpha}) / n!$, alongside the omitted conjugation condition $\kappa \alpha = \overline{\alpha}$.
- **Counterexamples (`Papers/arxiv_2606_25633/ComplexSymmetric.lean`)**:
  - `Papers.arxiv_2606_25633.erratum2_zeroWeight_counterexample`: for $\beta = 0$, $n = 1$, $\alpha = 0$, $\kappa = 1$, $u \equiv 0$, and $\vartheta(z) = z^2$, $W_{0, z^2}^1 = 0$ is bounded and complex symmetric on $A_0^2(\mathbb{D})$, whereas $\vartheta(1/2) = 1/4 \neq 0$ does not satisfy formula (2.3).
  - `Papers.arxiv_2606_25633.erratum2_missingFactorial_counterexample`: for $\beta = 0$, $n = 2$, $\alpha = 0$, $\kappa = 1$, $u(z) = z^2$, and $\vartheta(z) = z / 2$, $W_{u,\vartheta}^2$ is bounded and complex symmetric on $A_0^2(\mathbb{D})$, whereas omitting $1 / 2!$ in formula (2.2) yields $u''(0)(1/2)^2 = 1/2 \neq 1/4 = u(1/2)$.
- **Formalized statement**: `Papers.arxiv_2606_25633.theorem1_complexSymmetric_iff` (`ComplexSymmetric.lean`), incorporating $u \not\equiv 0$, $\kappa \alpha = \overline{\alpha}$, and $u^{(n)}(\overline{\alpha}) / n!$.

---

### 4. Section 2, Theorem 2 (`\label{2t}`, `WDCO_on_Bergman_spaces.tex`, lines 316–322 and 363–378): Missing factor $z$ in $\vartheta$, unconjugated $c_1$ in denominators, and omitted $c_1 \in \mathbb{D}$

- **Compiled source**: States that a bounded $W_{u,\vartheta}^n$ ($u \not\equiv 0$) on $A_\beta^2(\mathbb{D})$ is self-adjoint if and only if
  $$u(z) = \frac{c_0 z^n}{(1 - c_1 z)^{\beta + n + 2}}, \qquad \vartheta(z) = c_1 + \frac{c_2}{1 - c_1 z}$$
  with $c_0, c_2 \in \mathbb{R}$, $c_0 \neq 0$, and $c_1 \in \mathbb{C}$. Between line 363 ($\vartheta(\xi) = \vartheta(0) + \xi \overline{\vartheta'(0)} / (1 - \overline{\vartheta(0)} \xi)$) and lines 371–378, the factor $\xi$ in the numerator of $\vartheta$ is dropped, $\overline{\vartheta(0)} = \overline{c_1}$ in both denominators is replaced by $c_1$, and the disk condition $c_1 = \vartheta(0) \in \mathbb{D}$ is omitted.
- **Counterexamples (`Papers/arxiv_2606_25633/SelfAdjoint.lean`)**:
  - `Papers.arxiv_2606_25633.erratum3_converse_counterexample` (converse direction): for $\beta = 0$, $n = 1$, $c_0 = 1$, $c_1 = 0$, and $c_2 = 1/2$, the displayed formulas give $u(z) = z$ and $\vartheta(z) = 1/2$, for which $W_{z, 1/2}^1$ is bounded on $A_0^2(\mathbb{D})$ with $u \not\equiv 0$ yet is not self-adjoint.
  - `Papers.arxiv_2606_25633.erratum3_forward_counterexample` (forward direction): for $\beta = 0$, $n = 1$, $u(z) = z / (1 - (i/4) z)^3$, and $\vartheta(z) = -i/4 + \frac{1}{8} z / (1 - (i/4) z)$ ($c_0 = 1, c_1 = -i/4, c_2 = 1/8$), $W_{u,\vartheta}^1$ is bounded and self-adjoint on $A_0^2(\mathbb{D})$ with $u \not\equiv 0$, yet $(u, \vartheta)$ admits no representation of the displayed unconjugated form.
- **Formalized statement**: `Papers.arxiv_2606_25633.theorem2_selfAdjoint_iff` and `Papers.arxiv_2606_25633.theorem2_selfAdjoint_coeffs` (`SelfAdjoint.lean`), establishing $u(z) = c_0 z^n / (1 - \overline{c_1} z)^{\beta + n + 2}$ and $\vartheta(z) = c_1 + c_2 z / (1 - \overline{c_1} z)$ with $c_0, c_2 \in \mathbb{R}$, $c_0 \neq 0$, and $c_1 \in \mathbb{D}$.

---

### 5. Section 3, Theorem 3 (`\label{3}`, `WDCO_on_Bergman_spaces.tex`, lines 398–404): Omitted $1 / n!$ Taylor factor in $u(z) = (u^{(n)}(0) / n!) z^n$

- **Compiled source**: Under $\vartheta(\overline{\alpha}) = \overline{\alpha}$ and $J W_{u_\alpha, \vartheta_\alpha}$-complex symmetry, characterizes normality of $W_{u,\vartheta}^n$ by $u(z) = \alpha z^n$ and $\vartheta(z) = c z$ with $\alpha = u^{(n)}(0)$ and $c = \vartheta'(0)$, omitting the $1 / n!$ factor inherited from Theorem 1 (as well as $\kappa \alpha = \overline{\alpha}$).
- **Counterexample (`Papers/arxiv_2606_25633/Normality.lean`)**:
  - `Papers.arxiv_2606_25633.erratum5_theorem3_missingFactorial_counterexample`: for $\beta = 0$, $n = 2$, $\alpha = 0$, $\kappa = 1$, $u(z) = z^2$, and $\vartheta(z) = z / 2$, $W_{u,\vartheta}^2$ is bounded, normal, and $J W_{u_0, \vartheta_0}$-complex symmetric on $A_0^2(\mathbb{D})$ with $\vartheta(\overline{0}) = \overline{0}$, while $u(1/2) = 1/4 \neq 1/2 = u''(0)(1/2)^2$.
- **Formalized statement**: `Papers.arxiv_2606_25633.theorem3_normal_iff` (`Normality.lean`), proving $u(z) = (u^{(n)}(0) / n!) z^n$ and $\vartheta(z) = \vartheta'(0) z$.

---

### 6. Section 3, Theorem 4 (`\label{4}`, `WDCO_on_Bergman_spaces.tex`, lines 432–444): Non-zero constant symbols under $\vartheta'(\overline{\alpha}) = 0$ and $u'(0)$ in place of $u^{(n)}(0) / n!$

- **Compiled source**: Assumes $W_{u,\vartheta}^n$ ($u \not\equiv 0$) is bounded, $J W_{u_\alpha, \vartheta_\alpha}$-complex symmetric, and satisfies $\vartheta'(\overline{\alpha}) = 0$, and asserts that $W_{u,\vartheta}^n$ is normal if and only if $u(z) = u'(0) z^n$ and $\vartheta(z) = \vartheta'(0) z$. By Theorem 1, $\vartheta'(\overline{\alpha}) = 0$ forces $\vartheta(z) \equiv \vartheta(\overline{\alpha}) = \vartheta(0)$ to be constant on $\mathbb{D}$ (as noted on line 443), so $\vartheta(z) = \vartheta'(0) z = 0$ fails whenever $\vartheta(0) \neq 0$: in that case $W_{u,\vartheta}^n$ is the rank-one operator $f \mapsto f^{(n)}(\vartheta(0))\, u = \langle K_{\vartheta(0)}^{(n)}, f \rangle u$, which is normal if and only if $u$ is a scalar multiple of $K_{\vartheta(0)}^{(n)}$, namely $u(z) = (u^{(n)}(0) / n!) z^n / (1 - \overline{\vartheta(0)} z)^{\beta + n + 2}$. In addition, even when $\vartheta(0) = 0$ and $n \ge 2$, the first derivative $u'(0)$ vanishes whereas $u^{(n)}(0) / n! \neq 0$.
- **Counterexamples (`Papers/arxiv_2606_25633/Normality.lean`)**:
  - `Papers.arxiv_2606_25633.erratum6_theorem4_nonzeroConstSymbol_counterexample`: for $\beta = 0$, $n = 1$, $\alpha = 0$, $\kappa = 1$, $\vartheta(z) = i/4$, and $u(z) = z / (1 + (i/4) z)^3$, $W_{u,\vartheta}^1$ is bounded, self-adjoint (hence normal), and $J W_{u_0, \vartheta_0}$-complex symmetric on $A_0^2(\mathbb{D})$ with $\vartheta'(\overline{0}) = 0$, yet $\vartheta(1/2) = i/4 \neq \vartheta'(0)(1/2) = 0$ and $u(1/2) \neq u'(0)(1/2)$.
  - `Papers.arxiv_2606_25633.erratum6_theorem4_firstDeriv_counterexample`: for $\beta = 0$, $n = 2$, $\alpha = 0$, $\kappa = 1$, $\vartheta \equiv 0$, and $u(z) = z^2$, $W_{u,\vartheta}^2$ is bounded, normal, and $J W_{u_0, \vartheta_0}$-complex symmetric on $A_0^2(\mathbb{D})$ with $\vartheta'(\overline{0}) = 0$, yet $u'(0) = 0$ so $u(1/2) = 1/4 \neq u'(0)(1/2)^2 = 0$.
- **Amended formulations**: `Papers.arxiv_2606_25633.theorem4_normal_iff` (general constant-symbol rank-one characterization) and `Papers.arxiv_2606_25633.theorem4_normal_zero_symbol_iff` (recovering the monomial formula when $\vartheta(\overline{\alpha}) = 0$) in `Normality.lean`.

## Source & Attribution

- **Title**: *Complex symmetric generalized product type operators on weighted Bergman spaces*
- **Author(s)**: Aakriti Sharma
- **Copyright**: Copyright © 2026 Aakriti Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25633 (`arXiv:2606.25633v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
