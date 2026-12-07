# Formalization of `arXiv:2603.29284v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shruthi C. Bhat and B. R. Srivatsa Kumar, *On new identities connecting Ramanujan-Göllnitz-Gordon continued fraction and Ramanujan's continued fraction of order four* (`arXiv:2603.29284v2`; compiled source: `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex`).

## Source & Attribution

- **Title**: *On new identities connecting Ramanujan-Göllnitz-Gordon continued fraction and Ramanujan's continued fraction of order four*
- **Author(s)**: Shruthi C. Bhat, B. R. Srivatsa Kumar
- **Copyright**: Copyright © 2026 Shruthi C. Bhat, B. R. Srivatsa Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.29284 (`arXiv:2603.29284v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All compiled definitions, intermediate identities, continued-fraction convergence theorems, octic $\Gamma_1, \Gamma_2, \Gamma_3$ identities, and Section 2 & Section 4 Lambert series identities in `arXiv:2603.29284v2` are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

Four statement discrepancies verified against the compiled `arXiv:2603.29284v2` text—an exponent typo (`k = l^{2m+1}` vs. `k = l q^{2m+1}`) and omitted pole exclusions in Entry 12 (Eq. (1)), an omitted minus sign in Theorem 3.1 (i) (Eq. (24)) and Eqs. (33)–(35), and an omitted oddness restriction on $N$ in the Section 4 Fourier and Euler-derivative expansions of $F_1(q)$—are repaired in the Lean statements with explicit compiling counterexamples in [Formalization Notes](#formalization-notes).

### Canonical Carriers Reused

- `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`: finite and infinite $q$-Pochhammer symbols
- `QCalculus`: $q$-binomial theorem, Jacobi triple product, Bailey pairs, and Heine transformations
- `ModularForm.eta`: Dedekind $\eta(\tau)$ on the upper half-plane
- `jacobiTheta₂`, `jacobiTheta₂_term`: Mathlib's two-variable Jacobi theta function
- `GenContFract ℂ`: generalized continued fractions and continuant recurrences
- `legendreSym`: Legendre symbol modulo $3$
- `Nat.divisors`, `sigmaAntidiagonalEquivProd`: divisor sums and Lambert-series reindexing

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2603.29284v2`) |
| :--- | :--- |
| [`ThetaPrelims.lean`](Papers/arxiv_2603_29284/ThetaPrelims.lean) | `ramanujanF` (Eq. (3)), `ramanujanPhi`, `ramanujanPsi`, theta identities Eqs. (8)–(11), Lebesgue's identity, `qParam`, `eta_eq_qPochhammerInf` (Eq. (7)), `ramanujanH`, `ramanujanI`, and Eqs. (4)–(5). |
| [`Entry12.lean`](Papers/arxiv_2603_29284/Entry12.lean) | Generalized continued fraction `entry12GCF` and Poincaré–Perron + $q$-hypergeometric convergence (Eq. (1)) on $\lVert k l \rVert < 1$, $\lVert q \rVert < 1$ away from denominator zeros. |
| [`Entry12Terminating.lean`](Papers/arxiv_2603_29284/Entry12Terminating.lean) | Exact terminating evaluations for $k = l q^{2m+1}$ ($m \in \mathbb{Z}$), non-vacuity witness, and Entry 12 counterexamples (`erratum_pow_typo_counterexample`, `erratum_pole_counterexample`). |
| [`ContinuedFractions.lean`](Papers/arxiv_2603_29284/ContinuedFractions.lean) | Convergence of the Ramanujan–Göllnitz–Gordon continued fraction `ramanujanHGCF` (Eq. (2)) and order-four continued fraction `ramanujanIGCF` (Eq. (6)) on $\lVert q \rVert < 1$. |
| [`JacobiThetaEight.lean`](Papers/arxiv_2603_29284/JacobiThetaEight.lean) | Jacobi's odd theta function `jacobiTheta₁` (Eqs. (12)–(14)), eighth-period identities Eqs. (15)–(19), $\Gamma_1, \Gamma_2, \Gamma_3$ (Eqs. (20)–(23)), holomorphic fractional powers `etaHolPow`, `ramanujanHSqrt`, `ramanujanIFourthRoot`, and imaginary-axis `cpow` bridges. |
| [`GammaIdentities.lean`](Papers/arxiv_2603_29284/GammaIdentities.lean) | Trigonometric dissections `coeffB₁`–`coeffB₃`, Eqs. (30)–(46) (including Eqs. (32) and (38)), Theorem 3.1 `(i)`–`(vi)` (Eqs. (24)–(29), both globally on $\mathbb{H}$ and with literal `Complex.cpow` on $\tau = it$), witness at $\tau = 2i$, and `erratum_theorem_3_1_i_sign_counterexample`. |
| [`Ramanujan1Psi1.lean`](Papers/arxiv_2603_29284/Ramanujan1Psi1.lean) | Proof of Ramanujan's ${}_1\psi_1$ summation (Eq. (47)) via Ismail's analytic continuation and shifted integer-power specializations. |
| [`Eisenstein1Psi1.lean`](Papers/arxiv_2603_29284/Eisenstein1Psi1.lean) | Absolute convergence of all Section 4 Lambert series, Theorem 4.1 (Eqs. (48)–(49)), Corollary 4.2 (Eq. (50)), and Theorem 4.3 `(i)`–`(iii)` (Eqs. (51)–(53)) via Chaudhary–Vanitha Theorem 3.1 `(i)`–`(iii)`. |
| [`EisensteinTwisted.lean`](Papers/arxiv_2603_29284/EisensteinTwisted.lean) | Theorem 4.4 `(i)`–`(ii)` (Eqs. (54)–(55), including Chaudhary–Vanitha Theorem 3.3 `(i)`–`(ii)`, `qParam_cpow_half_of_re_mem`, and unconditional fundamental-strip `cpow` forms) and non-vacuity witnesses at $\tau = i$. |
| [`LambertSeries.lean`](Papers/arxiv_2603_29284/LambertSeries.lean) | Section 2 analytic Lambert series `lambertSeries` and divisor-sum expansion `lambertSeries_eq_tsum_divisors`, Section 4 generalized Lambert series `lambertF₁`, character `chiModEight`, repaired odd-index Fourier and Euler-derivative expansions (`lambertF₁_eq_tsum`, `lambertF₁_eq_tsum_odd`, `hasDerivAt_lambertF₁`, `mul_deriv_lambertF₁_eq_tsum`), non-vacuity witnesses, and `erratum_F1_fourier_counterexample`. |

## Formalization Notes

The items below document discrepancies in the compiled source `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex` (`arXiv:2603.29284v2`) relative to the paper's standing assumptions, together with the repaired Lean statements and compiling counterexamples in `Papers.arxiv_2603_29284`.

### 1. Missing factor $q^{2m+1}$ in Entry 12 terminating condition

- **Source location**: Section 1, Eq. (1) (`Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex:44`, `arXiv:2603.29284v2`).
- **Printed statement**: "Let $k,l,q \in \mathbb{C}$ with $|kl|<1$ and $|q|<1$ or that $k=l^{2m+1}$ for some $m\in \mathbb{Z}$."
- **Discrepancy**: In the terminating clause $k = l^{2m+1}$, the factor $q^{2m+1}$ was omitted (nor is $|q| < 1$ repeated on that branch, and $q \ne 0$ is needed when $m < 0$). In Entry 12 of Ramanujan's second notebook (Berndt, *Ramanujan's Notebooks, Part III*, p. 24), the terminating condition is $k = l q^{2m+1}$ (or $l = k q^{2m+1}$) with $|q| < 1$. Under the literal condition $k = l^{2m+1}$, even when $|q| < 1$ and the infinite products are nonzero—for example at $(k, l, q, m) = (2, 2, 0, 0)$—the continued fraction converges to $-1 / 4$ whereas the $q$-Pochhammer quotient equals $1$.
- **Counterexample**: `Papers.arxiv_2603_29284.erratum_pow_typo_counterexample` in [`Entry12Terminating.lean`](Papers/arxiv_2603_29284/Entry12Terminating.lean).
- **Repaired formalization**: `entry12GCF_convs_terminating`, `entry12GCF_convs_terminating_symm`, `entry12GCF_convs_terminating_int` (unconditional finite-convergent evaluations at the terminating depth under $k = l q^{2m+1}$ and $|q| < 1$, with $q \ne 0$ if $m < 0$), and `tendsto_entry12GCF_terminating_int` (asymptotic limit when additionally $\lVert k l \rVert \ne 1$).

### 2. Omitted nonvanishing denominator condition in Entry 12 (Eq. (1))

- **Source location**: Section 1, Eq. (1) (`Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex:44-48`, `arXiv:2603.29284v2`).
- **Printed statement**: States the equality for all $k, l, q \in \mathbb{C}$ with $|kl| < 1$ and $|q| < 1$, without excluding zeros of the denominator $(k^2 q; q^4)_\infty (l^2 q; q^4)_\infty$.
- **Discrepancy**: The hypotheses $|kl| < 1$ and $|q| < 1$ allow $(k^2 q; q^4)_\infty = 0$ or $(l^2 q; q^4)_\infty = 0$, e.g. at $(k, l, q) = (2, 0, 1/4)$. At these parameter values, the numerator continuants converge to a nonzero limit while the denominator continuants converge to $0$, so the continued fraction diverges.
- **Counterexample**: `Papers.arxiv_2603_29284.erratum_pole_counterexample` in [`Entry12Terminating.lean`](Papers/arxiv_2603_29284/Entry12Terminating.lean).
- **Repaired formalization**: `tendsto_entry12GCF` in [`Entry12.lean`](Papers/arxiv_2603_29284/Entry12.lean) (explicitly requiring `TauCeti.qPochhammerInf (k ^ 2 * q) (q ^ 4) ≠ 0` and `TauCeti.qPochhammerInf (l ^ 2 * q) (q ^ 4) ≠ 0`).

### 3. Omitted minus sign in Theorem 3.1 (i) (Eq. (24)) and Eqs. (33)–(35)

- **Source location**: Section 3, Theorem 3.1 (i) (Eq. (24), `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex:211`) and proof equations Eqs. (33)–(35) (`Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex:283, 288, 293`, `arXiv:2603.29284v2`).
- **Printed statement**:
  $$\Gamma_1^2(q^{1/2})\Gamma_3(q^{1/2}) - \Gamma_1(q^{1/2})\Gamma_3^2(q^{1/2}) = \frac{2\sqrt{2}\, q^{-3/32} \eta^{1/2}(4\tau)\eta^{1/4}(\tau)\eta(8\tau)}{\eta(\tau/2)\eta^{3/4}(2\tau)}\sqrt{\mathfrak{H}(q)}\sqrt[4]{\mathfrak{I}(q)}$$
  (and likewise Eqs. (33)–(35) write $+2\sqrt{2}$ on the right-hand side).
- **Discrepancy**: Substituting Eq. (32) ($f(-q^2, -q^{14}) = f(q^{20}, q^{44}) - q^2 f(q^{12}, q^{52})$) into Eq. (31) ($2\sqrt{2}\, q^{9/8} (q^2 f(q^{12}, q^{52}) - f(q^{20}, q^{44}))$) yields $-2\sqrt{2}\, q^{9/8} f(-q^2, -q^{14})$, so the minus sign was omitted in Eqs. (33)–(35) and Theorem 3.1 (i) (Eq. (24)). At $\tau = 2i$, the left-hand side of (i) is strictly negative while the printed principal-branch right-hand side is strictly positive; moreover, for any choice of nonvanishing complex fractional roots $P, H_2, I_4 \in \mathbb{C}$, the printed $+2\sqrt{2}$ identity in (i) is algebraically inconsistent with Theorem 3.1 (vi) (`-\sqrt{2}\cdot\text{(i)} - \text{(vi)}` gives $8 P H_2 I_4 = 0$). Parts (ii)–(vi) hold as printed.
- **Counterexample**: `Papers.arxiv_2603_29284.erratum_theorem_3_1_i_sign_counterexample` in [`GammaIdentities.lean`](Papers/arxiv_2603_29284/GammaIdentities.lean).
- **Repaired formalization**: `tsum_coeffB₁_eq_ramanujanF`, `gamma₁_sub_gamma₃`, `gamma₁_sq_gamma₂_gamma₃_sub`, `theorem_3_1_i`, and `theorem_3_1_i_imag_cpow` in [`GammaIdentities.lean`](Papers/arxiv_2603_29284/GammaIdentities.lean) carry the corrected $-2\sqrt{2}$ factor.

### 4. Omitted oddness condition on $N$ in the Section 4 Fourier and Euler-derivative expansions of $F_1(q)$

- **Source location**: Section 4, `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex:478-501` (`arXiv:2603.29284v2`).
- **Printed statement**: Defines $F_1(q) := \sum_{n \ge 1,\, n \equiv 1 \pmod 2} \frac{q^n + q^{3n} - q^{5n} - q^{7n}}{1 - q^{8n}}$ and states $F_1(q) = \sum_{N \ge 1} a(N) q^N$ and $q \frac{d}{dq} F_1(q) = \sum_{N \ge 1} N a(N) q^N$ where $a(N) = \sum_{d \mid N,\, d\text{ odd}} \chi(d)$ with $\chi(d) = 1$ for $d \equiv 1, 3 \pmod 8$, $-1$ for $d \equiv 5, 7 \pmod 8$, and $0$ otherwise.
- **Discrepancy**: Expanding $F_1(q) = \sum_{n \ge 1,\, n \text{ odd}} \sum_{d \ge 1,\, d \text{ odd}} \chi(d) q^{dn}$ produces only odd powers of $q$ (in particular $F_1(-q) = -F_1(q)$), so the $q^N$ coefficient vanishes for every even $N$. However, $a(2k) = a(k)$ for all $k \ge 1$, so $a(2) = \chi(1) = 1 \ne 0$, and the printed series satisfy $\sum_{N \ge 1} a(N) q^N = F_1(q) + \sum_{N \ge 1} a(N) q^{2N}$ and $\sum_{N \ge 1} N a(N) q^N = q \frac{d}{dq} F_1(q) + 2 \sum_{N \ge 1} N a(N) q^{2N}$. At $q = 1 / 4$, both printed equalities fail (`lambertF₁ (1 / 4) ≠ printedF₁Series (1 / 4)` and `(1 / 4) * deriv lambertF₁ (1 / 4) ≠ printedF₁DerivSeries (1 / 4)`).
- **Counterexample**: `Papers.arxiv_2603_29284.erratum_F1_fourier_counterexample` in [`LambertSeries.lean`](Papers/arxiv_2603_29284/LambertSeries.lean).
- **Repaired formalization**: `lambertF₁Coeff` (`if Odd N then printedF₁Coeff N else 0`, proved equal to $\sum_{d \mid N,\, N/d \text{ odd}} \chi(d)$ in `lambertF₁Coeff_eq_sum_odd_quot`), `lambertF₁_eq_tsum`, `lambertF₁_eq_tsum_odd`, `hasDerivAt_lambertF₁`, `mul_deriv_lambertF₁_eq_tsum`, and `mul_deriv_lambertF₁_eq_tsum_odd` in [`LambertSeries.lean`](Papers/arxiv_2603_29284/LambertSeries.lean).
