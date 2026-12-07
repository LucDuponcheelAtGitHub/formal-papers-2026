# Formalization of *Generalization of Ramanujan's Continued Fractions for Even Order* (`arXiv:2607.13600`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Generalization of Ramanujan's Continued Fractions for Even Order*
- **Author(s)**: Dipika Sarkar, S. N. Fathima, M. P. Thejitha
- **Copyright**: Copyright © 2026 Dipika Sarkar, S. N. Fathima, M. P. Thejitha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13600 (`arXiv:2607.13600v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This repository directory formalizes Sections 1–6 of `document.tex` (`arXiv:2607.13600`, dated `2026-07-15`) in Lean 4 inside `namespace Papers.arxiv_2607_13600`, reusing canonical $q$-Pochhammer, $q$-series, Bailey-pair, and weighted/colored partition infrastructure from `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer`, `PaperLib.Analysis.QCalculus.{QBinomial, QGauss, Summation, ClassicalBaileyPairs, AnalyticBailey}`, and `PaperLib.Combinatorics.Enumerative.{ColoredPartition, WeightedPartition, WeightedPartitionAnalytic}`).

- **Source statement repairs**: Four printed claims in `document.tex` contain sign, color-count, residue-class, or progression discrepancies as written: Theorem 4.1 (Eqs. (4.1)–(4.9)), Theorem 5.1 & Remark 5.1, Theorem 5.2, and row 10 of the Section 6 table. For each of these four items, we prove a counterexample/disproof theorem against the literal printed claim under standard Lean axioms and formalize the sharp repaired theorem along with all downstream identities. See [Formalization Notes](#formalization-notes) for exact line citations, counterexamples, and repaired statements.
- **Proof-exposition and typesetting notes**:
  - In the informal proof of Theorem 1.1 (`document.tex:430-444`), Eqs. (3.9)–(3.10) mix the signs inside $f(\mp q^{2i-1}, \pm q^{k/4-(2i-1)})$ when squaring Eq. (3.5) and write $+2 q^{2i-1}$ for $-2 q^{2i-1}$; the formal proof in `ContinuedFractions.lean` derives Theorems 1.1–1.3 directly without square roots via `masterVal_sub_inv` and `masterVal_add_inv`.
  - In Section 5 (`document.tex:523, 576-577`), minor display typos in the proofs (`(q^{38\pm}; q^{38})_\infty^6` and `q^{20\pm}`) do not affect the formal product derivations in `Order76Identities.lean`.
  - In Section 6 (`document.tex:607-650`), table rows 2, 4, 6, 8, and 10 repeat `q^{-n} Y_n(q)` and its product on the $1 / Y_n^*(q)$ lines; `VanishingCoefficients.lean` proves the reciprocal identity `inv_order76YStar_eq_qPochhammerInf` and `inv_order76YStar_eq_pow_mul_inv` and establishes the power-series expansions `hasSum_inv_order76YStar` for `(order76YStar n q)⁻¹`.

## Module Map

| Module | Source Scope | Main Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2607_13600.lean` | Root re-export | Publicly re-exports all nine submodules below |
| [`ThetaIdentities.lean`](Papers/arxiv_2607_13600/ThetaIdentities.lean) | Sec. 1 Eq. (1.1), Sec. 2 (Eqs. (2.1)–(2.8), Lemmas 2.1–2.3) | `qPochhammerInf₂`, `qPochhammerInf₃`, `ramanujanTheta`, `ramanujanPhi`, `ramanujanPsi`, `ramanujanFNeg`, `ramanujanChi`, `ramanujanTheta_eq_qPochhammerInf`, `ramanujanTheta_even_odd_decomp`, `ramanujanTheta_mul_psi`, `ramanujanTheta_mul_neg`, `ramanujanTheta_sq`, `theta_nonvacuous_witness` |
| [`Entry12Series.lean`](Papers/arxiv_2607_13600/Entry12Series.lean) | Sec. 1 Eq. (1.2) auxiliary series | `e12Term`, `e12Phi`, `e12S`, `continuousAt_e12Phi`, `e12Phi_q_sq`, `e12Phi_one_sub`, `e12Phi_zero` |
| [`Entry12Recurrence.lean`](Papers/arxiv_2607_13600/Entry12Recurrence.lean) | Sec. 1 Eq. (1.2) continued fraction & Pincherle invariants | `entry12Pair`, `entry12CF`, `entry12CF_comm`, `e12Phi_three_term`, `e12F`, `entry12_dens_inv`, `entry12_nums_inv` |
| [`Entry12.lean`](Papers/arxiv_2607_13600/Entry12.lean) | Sec. 1 Eq. (1.2) (Ramanujan Entry 12) | `entry12_tendsto_of_norm_lt_one`, `entry12_tendsto_of_eq_mul_zpow`, `entry12_tendsto`, `entry12_nonvacuous_witness` |
| [`ContinuedFractions.lean`](Papers/arxiv_2607_13600/ContinuedFractions.lean) | Sec. 1 Eqs. (1.3)–(1.11), Sec. 3 (Theorems 1.1–1.3) | `masterVal`, `masterCF`, `evenOrderS`, `evenOrderSCF`, `theorem_1_1_sub`, `theorem_1_1_add`, `evenOrderT`, `evenOrderTCF`, `theorem_1_2_sub`, `theorem_1_2_add`, `evenOrderU`, `evenOrderUCF`, `theorem_1_3_sub`, `theorem_1_3_add`, `continuedFractions_nonvacuous_witness` |
| [`RogersRamanujan.lean`](Papers/arxiv_2607_13600/RogersRamanujan.lean) | Sec. 1 Eq. (1.1) (Rogers–Ramanujan continued fraction) | `rogersRamanujanR`, `rogersRamanujanCF`, `rogersRamanujanR_eq_theta`, `rogersRamanujanCF_tendsto`, `rogersRamanujan_nonvacuous_witness` |
| [`Order76Identities.lean`](Papers/arxiv_2607_13600/Order76Identities.lean) | Sec. 4 (Theorem 4.1, Eqs. (4.1)–(4.9)), Sec. 5 $Y_9$ products | `order76Y`, `order76YCF`, `order76YStar`, `qPochhammerInfPM`, `theorem_4_1_sub`, `theorem_4_1_add`, `theorem_4_1_literal_disproof`, `order76Y9_sub_prod`, `order76Y9_add_prod`, `order76_nonvacuous_witness` |
| [`ColoredPartitions.lean`](Papers/arxiv_2607_13600/ColoredPartitions.lean) | Sec. 5 (Theorem 5.1, Remark 5.1, Theorem 5.2, Remark 5.2) | `partCount`, `partCount_four`, `coloredPartCount`, `coloredPartCount_two_three`, `coloredPartCount_tsum_eq`, `k1Count`, `k2Count`, `k3Count`, `theorem_5_1_repaired`, `remark_5_1_repaired`, `theorem_5_1_literal_disproof`, `f1Count`, `f2Count`, `f3Count`, `theorem_5_2_repaired`, `remark_5_2_repaired`, `theorem_5_2_literal_disproof`, `coloredPartitions_nonvacuous_witness` |
| [`VanishingCoefficients.lean`](Papers/arxiv_2607_13600/VanishingCoefficients.lean) | Sec. 6 table (rows 1–14, vanishing progressions $\alpha, \alpha', \dots, \sigma$) | `yStarSeries`, `yStarCoeff`, `hasSum_order76YStar`, `hasSum_inv_order76YStar`, `yStarQuot_mul_qFactor_eq_lambert`, `yStarCoeff_vanishing_of_odd`, `alphaCoeff`–`sigmaCoeff`, `section6_vanishing_coefficients`, `zetaPrimeCoeff_261`, `zetaPrimeCoeff_literal_false`, `vanishingCoefficients_nonvacuous_witness` |

## Section 6 Vanishing-Coefficient Progression Summary

- Sound rows (`1`–`9`, `11`–`14`):
  - $Y_1^*(q)$: $\alpha_{38m+35} = 0$ (`alphaCoeff_vanishing`)
  - $1/Y_1^*(q)$: $\alpha'_{38m+37} = 0$ (`alphaPrimeCoeff_vanishing`)
  - $Y_2^*(q)$: $\beta_{38m+28} = 0$ (`betaCoeff_vanishing`)
  - $1/Y_2^*(q)$: $\beta'_{38m+32} = 0$ (`betaPrimeCoeff_vanishing`)
  - $Y_3^*(q)$: $\gamma_{38m+17} = 0$ (`gammaCoeff_vanishing`)
  - $1/Y_3^*(q)$: $\gamma'_{38m+23} = 0$ (`gammaPrimeCoeff_vanishing`)
  - $Y_4^*(q)$: $\delta_{38m+2} = 0$ (`deltaCoeff_vanishing`)
  - $1/Y_4^*(q)$: $\delta'_{38m+10} = 0$ (`deltaPrimeCoeff_vanishing`)
  - $Y_5^*(q)$: $\zeta_{38m+21} = 0$ (`zetaCoeff_vanishing`)
  - $Y_6^*(q)$: $\eta_{38m+36} = 0$ (`etaCoeff_vanishing`)
  - $Y_7^*(q)$: $\xi_{38m+9} = 0$ (`xiCoeff_vanishing`)
  - $Y_8^*(q)$: $\lambda_{38m+16} = 0$ (`lambdaCoeff_vanishing`)
  - $Y_9^*(q)$: $\sigma_{38m+19} = 0$ (`sigmaCoeff_vanishing`)
- Repaired row (`10`):
  - $1/Y_5^*(q)$: $\zeta'_{38m+31} = 0$ (`zetaPrimeCoeff_vanishing_repaired`; printed $\zeta'_{38m+33} = 0$ fails at $m = 6$ with $\zeta'_{261} = 1$ by `zetaPrimeCoeff_261` and `zetaPrimeCoeff_literal_false`).

## Formalization Notes

This section records the mathematical discrepancies identified during the Lean 4 formalization of Dipika Sarkar, S. N. Fathima, and M. P. Thejitha, *Generalization of Ramanujan's Continued Fractions for Even Order* (`arXiv:2607.13600`, `2026-07-15`; source `document.tex`). All four items below admit direct sharp repairs under which every downstream theorem holds and is formally proved, and every literal printed claim is disproved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Sign Reversal in Theorem 4.1 (Eqs. (4.1)–(4.9), `document.tex:454-485`)

- **Printed statement**: For $n \in \{1, \dots, 9\}$, Theorem 4.1 writes
  $$\frac{1}{Y_n(q)} \pm Y_n(q) = \frac{\phi(\pm q^{19})\, f(\pm q^{2n}, \pm q^{38 - 2n})}{q^n \psi(q^{38})\, f(-q^{19 - 2n}, -q^{19 + 2n})},$$
  pairing $1/Y_n(q) - Y_n(q)$ with $\phi(-q^{19})$ and $1/Y_n(q) + Y_n(q)$ with $\phi(+q^{19})$.
- **Discrepancy**: Theorem 4.1 is stated as the specialization $k = 76$, $i = (n + 1)/2$ of Theorem 1.1 (Eqs. (1.6)–(1.7), `document.tex:271-278`), where the difference $1/S_n - S_n$ carries $\phi(+q^{k/4}) = \phi(+q^{19})$ and the sum $1/S_n + S_n$ carries $\phi(-q^{k/4}) = \phi(-q^{19})$. Thus the signs on $\phi(\pm q^{19})$ in Eqs. (4.1)–(4.9) are reversed relative to Theorem 1.1.
- **Formal counterexamples**: `Papers.arxiv_2607_13600.theorem_4_1_literal_sub_false`, `Papers.arxiv_2607_13600.theorem_4_1_literal_add_false`, and the combined `Papers.arxiv_2607_13600.theorem_4_1_literal_disproof` (`Order76Identities.lean`) prove that both literal printed equations fail at $q = 1 / 2$ for every $1 \le n \le 9$.
- **Sharp repair**: `Papers.arxiv_2607_13600.theorem_4_1_sub` ($\phi(q^{19})$ for $1/Y_n - Y_n$) and `Papers.arxiv_2607_13600.theorem_4_1_add` ($\phi(-q^{19})$ for $1/Y_n + Y_n$), from which the Section 5 product identities `order76Y9_sub_prod` and `order76Y9_add_prod` follow.

---

### 2. Residue Classes and Color Counts in Theorem 5.1 & Remark 5.1 (`document.tex:511-558`)

- **Printed statement**: For $n \ge 18$, Theorem 5.1 defines:
  - $K_1(n)$ using parts $\equiv \pm 1, \pm 18, \pm 20, \pm 38 \pmod{76}$ with parts $\equiv \pm 1$ and $\pm 38 \pmod{76}$ having $2$ colors;
  - $K_2(n)$ using parts $\equiv \pm 18, \pm 20, \pm 37, \pm 38 \pmod{76}$ with parts $\equiv \pm 33$ and $\pm 38 \pmod{76}$ having $2$ colors;
  - $K_3(n)$ using parts $\equiv \pm 1, \pm 17, \pm 37 \pmod{76}$ with $2$ colors,
  and claims $K_1(n) - K_2(n - 18) - K_3(n) = 0$ (and Remark 5.1 illustrates $K_1(18) = 20, K_2(0) = 1, K_3(18) = 19$).
- **Discrepancy**: In the underlying generating-function identity (`document.tex:538-540`, matching `order76Y9_sub_prod`),
  1. $(q^{38\pm}; q^{76})_\infty^2 = (q^{38}, q^{38}; q^{76})_\infty^2 = (q^{38}; q^{76})_\infty^4$ gives parts $\equiv 38 \pmod{76}$ **four** colors rather than two in both $K_1$ and $K_2$ (because $+38 \equiv -38 \pmod{76}$);
  2. in $K_2$, the 2-colored odd residue class is $\pm 37 \pmod{76}$, not $\pm 33 \pmod{76}$;
  3. in $K_3$, the middle 2-colored residue class is $\pm 19 \pmod{76}$, not $\pm 17 \pmod{76}$.
- **Formal counterexample**: Using the literal printed weights (`k1CountLit`, `k2CountLit`, `k3CountLit`), `Papers.arxiv_2607_13600.theorem_5_1_literal_disproof` (`ColoredPartitions.lean`) proves at $n = 18$ that $K_1^{\mathrm{lit}}(18) = 20$, $K_2^{\mathrm{lit}}(0) = 1$, and $K_3^{\mathrm{lit}}(18) = 23 \neq 19$, so $K_1^{\mathrm{lit}}(18) - K_2^{\mathrm{lit}}(0) - K_3^{\mathrm{lit}}(18) = -4 \neq 0$.
- **Sharp repair**: Under the repaired weights `k1Weight`, `k2Weight`, `k3Weight` (`k1Count`, `k2Count`, `k3Count`), `Papers.arxiv_2607_13600.theorem_5_1_repaired` and `theorem_5_1_repaired_nat` prove $K_1(n) - K_2(n - 18) - K_3(n) = 0$ for all $n \ge 18$, and `remark_5_1_repaired` verifies $K_1(18) = 20$, $K_2(0) = 1$, and $K_3(18) = 19$.

---

### 3. Residue Classes, Modulus, and Color Counts in Theorem 5.2 (`document.tex:559-586`)

- **Printed statement**: For $n \ge 18$, Theorem 5.2 defines:
  - $F_1(n)$ using parts $\equiv \pm 1, \pm 19, \pm 36, \pm 38 \pmod{76}$ with parts $\equiv \pm 1, \pm 19 \pmod{76}$ having $2$ colors;
  - $F_2(n)$ using parts $\equiv \pm 19, \pm 36, \pm 37, \pm 38 \pmod{76}$ with parts $\equiv \pm 19, \pm 37 \pmod{76}$ having $2$ colors;
  - $F_3(n)$ using parts $\equiv \pm 1, \pm 18, \pm 20, \pm 37 \pmod{76}$ with parts $\equiv \pm 1$ and $\pm 33 \pmod{68}$ having $2$ colors,
  and claims $F_1(n) + F_2(n - 18) = F_3(n)$.
- **Discrepancy**: In the underlying generating-function identity (`document.tex:574-577`, matching `order76Y9_add_prod`),
  1. $(q^{38\pm}; q^{76})_\infty = (q^{38}, q^{38}; q^{76})_\infty = (q^{38}; q^{76})_\infty^2$ gives parts $\equiv 38 \pmod{76}$ **two** colors rather than one in both $F_1$ and $F_2$;
  2. in $F_3$, the 2-colored residue classes are $\pm 1$ and $\pm 37 \pmod{76}$ (matching $(q^{1\pm}, q^{37\pm}; q^{76})_\infty^2$), not $\pm 1$ and $\pm 33 \pmod{68}$.
- **Formal counterexample**: Using the literal printed weights (`f1CountLit`, `f2CountLit`, `f3CountLit`), `Papers.arxiv_2607_13600.theorem_5_2_literal_disproof` (`ColoredPartitions.lean`) proves at $n = 37$ that $F_1^{\mathrm{lit}}(37) = 78$, $F_2^{\mathrm{lit}}(19) = 2$, and $F_3^{\mathrm{lit}}(37) = 79$, so $F_1^{\mathrm{lit}}(37) + F_2^{\mathrm{lit}}(19) = 80 \neq 79 = F_3^{\mathrm{lit}}(37)$.
- **Sharp repair**: Under the repaired weights `f1Weight`, `f2Weight`, `f3Weight` (`f1Count`, `f2Count`, `f3Count`), `Papers.arxiv_2607_13600.theorem_5_2_repaired` proves $F_1(n) + F_2(n - 18) = F_3(n)$ for all $n \ge 18$, and `remark_5_2_repaired` verifies $F_1(18) = 19$, $F_2(0) = 1$, and $F_3(18) = 20$.

---

### 4. Vanishing Progression in Section 6 Table, Row 10 (`document.tex:607-650`)

- **Printed statement**: Row 10 of the Section 6 table (`document.tex:647-650`) writes
  $$\frac{1}{Y_5^*(q)} = \sum_{n=0}^{\infty} \zeta'_n q^n, \qquad \zeta'_{38n + 33} = 0.$$
  (Additionally, in rows 2, 4, 6, 8, and 10 at `document.tex:607-650`, the middle expressions on the $\frac{1}{Y_n^*(q)}$ lines copy-paste $q^{-n} Y_n(q)$ and its $q$-product rather than the reciprocal $q^n / Y_n(q)$.)
- **Discrepancy**: Because $1 / Y_5^*(q) = \frac{(q^{29}, q^{47}; q^{76})_\infty}{(q^9, q^{67}; q^{76})_\infty}$ (`Papers.arxiv_2607_13600.inv_order76YStar_eq_qPochhammerInf` at $n = 5$), the mod-38 involution parameter is $a = 19 + 2 \cdot 5 = 29$, which yields the vanishing residue
  $$29 \cdot \frac{39 - 29}{2} = 29 \cdot 5 = 145 \equiv 31 \pmod{38},$$
  not $33 \pmod{38}$.
- **Formal counterexample**: `Papers.arxiv_2607_13600.zetaPrimeCoeff_261`, `zetaPrimeCoeff_38_mul_add_33_ne_zero`, and `zetaPrimeCoeff_literal_false` (`VanishingCoefficients.lean`) compute $\zeta'_{38 \cdot 6 + 33} = \zeta'_{261} = 1 \neq 0$, refuting $\forall n \in \mathbb{N},\; \zeta'_{38n + 33} = 0$.
- **Sharp repair**: `Papers.arxiv_2607_13600.zetaPrimeCoeff_vanishing_repaired` proves $\zeta'_{38m + 31} = 0$ for all $m \in \mathbb{N}$, matching the unified theorem `yStarCoeff_vanishing_of_odd`.
