# The Distribution of $k$-Free Ideals in Ray Class Groups (`arXiv:2608.13509v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The distribution of $k$-free ideals in ray class groups* by Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, and Michael Wijaya (`arXiv:2608.13509v2`).

## Formalization Notes

- **Paper**: Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, and Michael Wijaya, *"The distribution of $k$-free ideals in ray class groups"*, `arXiv:2608.13509v2` (2026).

None.

## Source & Attribution

- **Title**: *The distribution of $k$-free ideals in ray class groups*
- **Author(s)**: Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, Michael Wijaya
- **Copyright**: Copyright © 2026 Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, Michael Wijaya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13509v2 (`arXiv:2608.13509v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers/arxiv_2608_13509/` lives inside `namespace Papers.arxiv_2608_13509` and states its definitions and theorems directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`NumberField K`, `𝓞 K`, `ClassGroup (𝓞 K)`, `NumberField.NarrowClassGroup K`, `TauCeti.GlobalNumberFields.Modulus K`, `RayClassGroup 𝔪`, `NumberField.dedekindZeta`, `riemannZeta`).

- **Results proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - **Section 2 (Ray class groups, zeta functions, and Lang/Landau–Narkiewicz asymptotics)**: $k$-free integers, $k$-free ideals, relatively $k$-free $r$-tuples, the ray class number and Euler totient formulas (eq. 2.1), ray class and global modulus zeta series and Euler-product factorizations (eqs. 2.2–2.4), the analytic ray-residue regulator formula (eq. 2.9), residue limits at $s = 1^+$ (Remark 2.6), Dedekind–Weber (eq. 2.6) and Lang ideal-counting asymptotics (**Theorem 2.5(i)**, eqs. 2.8 & 2.10), ray class groups over $\mathbb{Q}$ isomorphic to $(\mathbb{Z}/q\mathbb{Z})^{\times}$ (Example 2.2), reduced arithmetic progressions via rational ray classes (Example 2.3), Definitions 2.4 & 2.7, and the $O(X^{1 - 2/(d+1)})$ Landau–Narkiewicz remainder bound for ordinary ($\mathfrak{m} = (1)$) and narrow ($\mathfrak{m} = \mathfrak{m}_{\infty}^{\mathrm{full}}$) ideal classes (**Theorem 2.5(ii)**, eq. 2.11) via `PaperLib.NumberField.landau_narkiewicz_rayClassIdealCountingFunction_sub` in `PaperLib/NumberTheory/NumberField/LandauIdealCount.lean`.
  - **Section 3 (Möbius sieve, partial summation, general asymptotic engine, and ray-class/class-group specializations)**: divisibility-restricted ray-class bijection (Lemma 3.1), finite inclusion–exclusion (Proposition 3.2 and Remark 3.3), Möbius sieve identity for $Q_K^{k,r}(X; \boldsymbol{\mathfrak{A}})$ (**Proposition 3.4**), truncated Dirichlet-series estimates across all three exponent regimes (**Lemma 3.5**), Möbius Dirichlet-series approximation to $\zeta_K(s; \mathfrak{m})^{-1}$ (**Lemma 3.6**), uniform $r$-fold ray-class product asymptotics (eq. 3.9), the general $\delta$-parameterized tuple asymptotic theorem, the unified **Theorem 1.1** (eqs. 1.8–1.9) and **Remark 3.7** (incorporating the Landau–Narkiewicz exponent $\delta_d(\mathfrak{m})$), equidistribution across ray classes and ideal classes (Remark 1.2), Sittinger's asymptotic density formula (Remarks 1.3 & 2.8), **Theorem 1.4** across all degrees and exponents, **Corollary 1.5** (Gegenbauer's formula for $k$-free integers and the Cohen–Robinson formula for $k$-free integers in arithmetic progressions), **Theorem 1.6**, and **Corollary 1.7**.
  - **Section 1.3 (Worked examples and Galois symmetry)**: general Galois-automorphism invariance of ray-class counting functions (Remark 1.10); all algebraic invariants, monogenicity, discriminant $-1323$, signature $(1, 1)$, fundamental unit $2 - \sqrt[3]{7}$, regulator $\log(4 + 2\sqrt[3]{7} + \sqrt[3]{49})$, class group decomposition $h_K = 3$ with explicit classes $\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$, and specialized Landau-exponent asymptotic error bounds for $K = \mathbb{Q}(\sqrt[3]{7})$ (**Example 1.8**) instantiated on `RatAdjoinCbrt7`; and all invariants, ray class group of order $h_K^{\mathfrak{m}} = 4$, explicit classes $\mathfrak{A}_1,\dots,\mathfrak{A}_4$, ray residue, Galois identity $Q_K^k(X; \mathfrak{A}_2) = Q_K^k(X; \mathfrak{A}_4)$, and specialized asymptotic formulas for $K = \mathbb{Q}(\sqrt{5})$ with $\mathfrak{m} = \langle 4 \rangle \infty_1 \infty_2$ (**Example 1.9**) instantiated on `RatAdjoinGoldenRatio`.
- **Numerical illustrations**:
  - Finite-cutoff `SageMath` tables (Tables 1–4) and Figure 1 in Section 1.3 are numerical illustrations at sample values of $X$; all mathematical statements, invariants, exact class decompositions, Galois count-symmetries, and asymptotic formulas in Examples 1.8 and 1.9 are proved in Lean.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_13509/Defs.lean` | $k$-free integers/ideals/tuples, bounded-norm sets and counting functions, $\delta_d(\mathfrak{m})$, ray class number & totient formulas (eq. 2.1), ray/global modulus zeta functions (eqs. 2.2–2.4), ray residue formula (eq. 2.9), Dedekind–Weber & Lang asymptotics (Theorem 2.5(i), eqs. 2.6, 2.8 & 2.10, Remark 2.6, Definitions 2.4 & 2.7) |
| `Papers/arxiv_2608_13509/MoebiusSieve.lean` | Ideal Möbius function $\mu_K$, divisibility bijection (Lemma 3.1), inclusion–exclusion (Proposition 3.2 & Remark 3.3), Möbius sieve formula for $Q_K^{k,r}(X; \boldsymbol{\mathfrak{A}})$ (Proposition 3.4) |
| `Papers/arxiv_2608_13509/PartialSummation.lean` | Truncated norm-power partial summation bounds (Lemma 3.5), Möbius Dirichlet-series approximation to $\zeta_K(s; \mathfrak{m})^{-1}$ (Lemma 3.6), uniform $r$-fold ray-class product bound (eq. 3.9), Landau–Narkiewicz asymptotic (Theorem 2.5(ii), eqs. 2.11 & 3.7) |
| `Papers/arxiv_2608_13509/GaloisAndRatModulus.lean` | Rational ray class group $\mathrm{Cl}_{\mathbb{Q}}^{(q)\infty} \cong (\mathbb{Z}/q\mathbb{Z})^{\times}$ (Example 2.2), arithmetic-progression bijection over $\mathbb{Q}$ (Example 2.3), Galois symmetry of ray classes and $k$-free counts (Remark 1.10) |
| `Papers/arxiv_2608_13509/MainTheorem.lean` | General $\delta$-parameterized asymptotic engine, Lang specialization, Theorem 1.1 & eqs. (1.8)–(1.9) regimes, Remark 3.7 ($d \ge 2, r \ge 2$), ray-class equidistribution (Remark 1.2), Sittinger's limit (Remarks 1.3 & 2.8) |
| `Papers/arxiv_2608_13509/Specializations.lean` | Theorem 1.4 (general ray classes), Corollary 1.5 (Gegenbauer & Cohen–Robinson over $\mathbb{Q}$), Theorem 1.6 (ordinary & narrow class groups), Corollary 1.7 (number-field Gegenbauer formula) |
| `Papers/arxiv_2608_13509/ExampleCbrt7Invariants.lean` | Concrete model `RatAdjoinCbrt7`, monogenicity, $d_K = -1323$, signature $(1, 1)$, fundamental unit $2 - \sqrt[3]{7}$, and regulator $\log(4 + 2\sqrt[3]{7} + \sqrt[3]{49})$ for $\mathbb{Q}(\sqrt[3]{7})$ (Example 1.8) |
| `Papers/arxiv_2608_13509/ExampleCbrt7ClassGroup.lean` | Minkowski bound, prime-ideal factorizations over $2, 3, 5, 7$, $h_K = 3$, and pairwise distinct classes $\mathfrak{A}_1, \mathfrak{A}_2, \mathfrak{A}_3$ exhausting $\mathrm{Cl}_K$ for $\mathbb{Q}(\sqrt[3]{7})$ (Example 1.8) |
| `Papers/arxiv_2608_13509/ExampleSqrt5.lean` | Concrete model `RatAdjoinGoldenRatio`, modulus $\langle 4 \rangle \infty_1 \infty_2$, unit index $12$, $h_K^{\mathfrak{m}} = 4$, explicit classes $\mathfrak{A}_1,\dots,\mathfrak{A}_4$, ray residue, and Galois symmetry $Q_K^k(X; \mathfrak{A}_2) = Q_K^k(X; \mathfrak{A}_4)$ for $\mathbb{Q}(\sqrt{5})$ (Example 1.9, Remark 1.10) |
| `Papers/arxiv_2608_13509/ExampleAsymptotics.lean` | Specialized asymptotic formulas for $\mathbb{Q}(\sqrt{5})$ (Example 1.9) and $\mathbb{Q}(\sqrt[3]{7})$ (Example 1.8), plus concrete intended-domain witnesses across all three error regimes of Theorem 1.1 |
| `PaperLib/NumberTheory/NumberField/LandauIdealCount.lean` | Paper-independent Landau–Narkiewicz ideal-counting theorem, ordinary/narrow class counting bridges, and degree-one specialization and sharpness witnesses |
