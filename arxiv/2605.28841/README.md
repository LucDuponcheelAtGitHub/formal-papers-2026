# Formalization of `arXiv:2605.28841`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dipika Sarkar and S. N. Fathima, *On Ramanujan's $q$-Continued Fractions of Order Thirty-Four and Sixty-Eight*, `arXiv:2605.28841` (2026).

## Scope

All results in this formalization are proved **solely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

Every sound definition, continued-fraction identity, theta-function identity, vanishing-coefficient theorem, colored partition identity, and numerical example in Sections 1--4 is proved faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. One key result (**Theorem 2.3**) is irreparably false as stated in `arXiv:2605.28841` and is formally disproved under standard Lean axioms (with a public non-vacuity witness and the exact corrected product formula); three repairable discrepancies (Theorem 2.4 sign factor, Theorem 3.2 / Remarks 3.1--3.2 reciprocal display typos, and Theorems 4.1--4.2 color multiplicities at residue $34 \pmod{68}$) are accompanied by both sharp repairs and formal counterexamples to the literal text. See [Formalization Notes](#formalization-notes) for full details.

## Module Map

### Paper Modules (`Papers/arxiv_2605_28841/`)
- `Papers/arxiv_2605_28841.lean`: Top-level umbrella re-exporting all five paper modules.
- `Papers/arxiv_2605_28841/Defs.lean`: Ramanujan theta shorthands $\phi(q), \chi(q)$ (Eqs. `(1.4)`, `(1.7)`), normalized quotients $X_i^*(q), Y_i^*(q)$, values $X_i, Y_i$, `GenContFract` continued fractions `XContFract`/`YContFract`, and Section 4 colored partition multiplicities and counts (`D1`..`D3`, `K1`..`K3`, plus literal variants for counterexamples) on `Combinatorics.ColoredPartition`.
- `Papers/arxiv_2605_28841/ContinuedFractions.lean`: Rogers--Ramanujan continued fraction link Eq. `(1.8)`, Ramanujan Entry 12 link Eq. `(1.9)`, and all 16 continued-fraction convergence identities Eqs. `(1.10)`--`(1.25)` for $X_1, \dots, X_8$ and $Y_1, \dots, Y_8$.
- `Papers/arxiv_2605_28841/ThetaIdentities.lean`: Theta-function representations of $X_i, Y_i$, all 16 identities of **Theorem 2.1**(a)--(p), all 16 identities of **Theorem 2.2**(a)--(p), the formal disproof, non-vacuity witness, and true product formulas for **Theorem 2.3**, and the sharp repair and counterexample for **Theorem 2.4**.
- `Papers/arxiv_2605_28841/VanishingCoefficients.lean`: Analytic power-series existence on $|q| < 1$, **Theorem 3.1**, all 7 rows of **Remark 3.1**, **Theorem 3.2**, all 15 rows of **Remark 3.2** (24 vanishing-coefficient theorems in total), plus concrete counterexamples for the uninverted reciprocal displays (`X_8^*`, `Y_7^*`, `Y_8^*`).
- `Papers/arxiv_2605_28841/ColorPartitions.lean`: Colored partition generating functions Eqs. `(4.1)`--`(4.3)` (and $C_2(3) = 10$), Eqs. `(4.5)`--`(4.10)`, repaired **Theorem 4.1** and **Theorem 4.2**, **Example 4.1** ($D_1(16) = 18, D_2(0) = 1, D_3(16) = 17$), **Example 4.2** ($K_1(18) = 23, K_2(2) = 0, K_3(18) = 23$), and the $n = 34$ counterexamples to the literal wording on residue $34 \pmod{68}$.

### Reusable Background Modules (`PaperLib/`)
- `PaperLib/NumberTheory/QSeries/RamanujanEntry12.lean`: Elementary proof of Bailey--Daum ($q$-Kummer) summation and Ramanujan's general continued fraction identity (Berndt, *Ramanujan's Notebooks, Part III*, Ch. 16, Entry 12, p. 24) on `GenContFract ℂ`.
- `PaperLib/NumberTheory/QSeries/AndrewsBressoud.lean`: Proof of the Andrews--Bressoud $w$-dissection identity (1979) from Ramanujan's bilateral Lambert identity (`QCalculus.tsum_bilateral_lambert`), together with holomorphy of $q$-Pochhammer quotients and the general vanishing-coefficient criterion.

## Source & Attribution

- **Title**: *On Ramanujan's $q$-Continued Fractions of Order Thirty-Four and Sixty-Eight*
- **Author(s)**: Dipika Sarkar, S. N. Fathima
- **Copyright**: Copyright © 2026 Dipika Sarkar, S. N. Fathima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.28841 (`arXiv:2605.28841v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Dipika Sarkar and S. N. Fathima, *On Ramanujan's $q$-Continued Fractions of Order Thirty-Four and Sixty-Eight*, `arXiv:2605.28841` (`main.Dipika.tex`).

All disproofs, counterexamples, and repairs below are formally verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 2.3 (`main.Dipika.tex:763-781`, proof `783-820`) — Irreparably False Product Identity (0 Downstream Dependents)

- **Compiled statement**: For every non-negative integer $n \equiv 0 \pmod{4}$ and every $i \in \{1, \dots, 8\}$,
  $$X_i^n(q)\, X_i^n(-q) = (-1)^{n/4} X_i^n(q^2).$$
- **Mathematical discrepancy**: In the proof for $i = 1$ (Eq. `(2.15)`, `main.Dipika.tex:786-794`), substituting $q \mapsto -q$ into $f(-q^8, -q^{26})$ is written as $f(q^8, q^{26})$, overlooking that both exponents $8$ and $26$ are even: $(-(-q)^8, -(-q)^{26}) = (-q^8, -q^{26})$, not $(q^8, q^{26})$. More generally, for every $i \in \{1, \dots, 8\}$, one of the two exponent pairs $(9-i, 25+i)$ and $(8+i, 26-i)$ consists of even integers while the modulus $34$ is even, so replacing $q$ by $-q$ leaves that pair unchanged instead of flipping its sign. As a result, $X_i^*(q) X_i^*(-q)$ differs from $X_i^*(q^2)$ by a non-trivial $q$-product factor:
  - for odd $i \in \{1, 3, 5, 7\}$,
    $$X_i^{4k}(q) X_i^{4k}(-q) = (-1)^k X_i^{4k}(q^2) \left(\frac{(q^{9-i}, q^{25+i}; q^{34})_\infty}{(-q^{9-i}, -q^{25+i}; q^{34})_\infty}\right)^{4k};$$
  - for even $i \in \{2, 4, 6, 8\}$,
    $$X_i^{4k}(q) X_i^{4k}(-q) = (-1)^k X_i^{4k}(q^2) \left(\frac{(-q^{8+i}, -q^{26-i}; q^{34})_\infty}{(q^{8+i}, q^{26-i}; q^{34})_\infty}\right)^{4k}.$$
  For every real $q \in (0, 1)$, every $i \in \{1, \dots, 8\}$, and every positive multiple $n = 4k$ ($k \ge 1$), the extra ratio is strictly less than $1$ (for odd $i$) or strictly greater than $1$ (for even $i$), so the claimed identity fails identically on $(0, 1)$ (for instance, at $i = 1$, $n = 4$, $q = 1/2$).
- **Lean formalization** (in `Papers/arxiv_2605_28841/ThetaIdentities.lean`):
  - Disproof of the literal statement: `Papers.arxiv_2605_28841.theorem_2_3_disproof`
  - Pointwise disproof for every $i \in \{1,\dots,8\}$, $k \ge 1$, and $r \in (0, 1)$: `Papers.arxiv_2605_28841.theorem_2_3_disproof_real`
  - Joint non-vacuity witness of the standing hypotheses: `Papers.arxiv_2605_28841.theorem_2_3_standing_hypotheses_nonempty`
  - Exact product formulas: `Papers.arxiv_2605_28841.theorem_2_3_actual_product_even_idx` and `Papers.arxiv_2605_28841.theorem_2_3_actual_product_odd_idx`
- **Downstream impact**: None. No subsequent theorem, remark, or example in Sections 3--4 uses Theorem 2.3.

---

### 2. Theorem 2.4 (`main.Dipika.tex:825-835`) — Missing Sign Factor for Even $i$

- **Compiled statement**: For every non-negative integer $n$ and every $i \in \{1, \dots, 8\}$,
  $$Y_i^n(q)\, Y_i^n(-q) = (-1)^n Y_i^n(q^2).$$
- **Mathematical discrepancy**: Because all four product exponents in $Y_i^*(q)$ are odd while the base exponent $68$ is even, $Y_i^*(q) Y_i^*(-q) = Y_i^*(q^2)$ holds for all $i \in \{1, \dots, 8\}$. However, the leading prefactor is $q^{in} (-q)^{in} = (-1)^{in} (q^2)^{in}$, so the true identity is
  $$Y_i^n(q)\, Y_i^n(-q) = (-1)^{in} Y_i^n(q^2).$$
  The paper's statement holds for odd $i \in \{1, 3, 5, 7\}$ (and all even $n$), but fails with the opposite sign for every even $i \in \{2, 4, 6, 8\}$, every odd $n$, and every $q$ with $0 < |q| < 1$.
- **Lean formalization** (in `Papers/arxiv_2605_28841/ThetaIdentities.lean`):
  - Sharp repair for all $i, n$: `Papers.arxiv_2605_28841.theorem_2_4_repaired`
  - Original sign for odd $i$: `Papers.arxiv_2605_28841.theorem_2_4_odd_indices`
  - Counterexample for even $i$ and odd $n$: `Papers.arxiv_2605_28841.theorem_2_4_counterexample` and `Papers.arxiv_2605_28841.theorem_2_4_literal_false`

---

### 3. Theorem 3.2 (`main.Dipika.tex:1164-1175`) and Remarks 3.1--3.2 (`main.Dipika.tex:1117-1157, 1275-1362`) — Uninverted Reciprocal Displays

- **Compiled statement**: In the reciprocal rows of Remark 3.1 ($1/X_2^*, 1/X_4^*, 1/X_6^*, 1/X_8^*$), Theorem 3.2 ($1/Y_7^*$), and Remark 3.2 ($1/Y_1^*, \dots, 1/Y_6^*, 1/Y_8^*$), the left-hand side is written as $1/X_{2k}^*(q)$ or $1/Y_i^*(q)$, but the middle and right-hand $q$-product quotients are copied verbatim from $X_{2k}^*(q)$ or $Y_i^*(q)$ without inverting the numerator and denominator (e.g., Theorem 3.2 writes $\frac{1}{Y_7^*(q)} = q^{-7} Y_7(q) = \frac{(q^3, q^{65}; q^{68})_\infty}{(q^{31}, q^{37}; q^{68})_\infty}$). (In addition, line 1178 in the proof of Theorem 3.2 prints $x = 64$ instead of $x = 68$, while Eq. `(3.4)` immediately below uses $x = 68$ and the inverted quotient $(q^{31}, q^{37}; q^{68})_\infty / (q^3, q^{65}; q^{68})_\infty$.)
- **Mathematical discrepancy**: The stated vanishing congruences hold for the genuine reciprocals $1/X_{2k}^*(q)$ and $1/Y_i^*(q)$ (as proved in Eq. `(3.4)` for Theorem 3.2), and fail for the uninverted series printed on the right-hand side:
  - In $X_8^*(q) = \sum c_n q^n$, $c_{16} = 1 \neq 0$ (whereas $1/X_8^*$ satisfies $c'_{17n+16} = 0$).
  - In $Y_7^*(q) = \sum c_n q^n$, $c_{62} = 1 \neq 0$ (whereas $1/Y_7^*$ satisfies $\xi_{34n+28} = 0$, and $62 = 34 \cdot 1 + 28$).
  - In $Y_8^*(q) = \sum c_n q^n$, $c_{33} = 1 \neq 0$ (whereas $1/Y_8^*$ satisfies $\lambda'_{34n+33} = 0$).
- **Lean formalization** (in `Papers/arxiv_2605_28841/VanishingCoefficients.lean`):
  - All 24 vanishing coefficient theorems on the intended series ($X_{2k-1}^*, 1/X_{2k}^*, Y_i^*, 1/Y_i^*$): `theorem_3_1`, `remark_3_1_*`, `theorem_3_2`, `remark_3_2_*`
  - Counterexamples for the uninverted displays: `Papers.arxiv_2605_28841.remark_3_1_X8_uninverted_counterexample`, `Papers.arxiv_2605_28841.theorem_3_2_Y7_uninverted_counterexample`, and `Papers.arxiv_2605_28841.remark_3_2_Y8_uninverted_counterexample`

---

### 4. Theorems 4.1 and 4.2 (`main.Dipika.tex:1415-1421, 1475-1489`) — Color Multiplicity on Residue $34 \equiv -34 \pmod{68}$

- **Compiled statements**:
  - Theorem 4.1 defines $D_1(n)$ and $D_2(n)$ with parts $\equiv \pm 34 \pmod{68}$ having $2$ colors and claims $D_1(n) - D_2(n-16) - D_3(n) = 0$ for all $n \ge 16$.
  - Theorem 4.2 defines $K_1(n)$ and $K_2(n)$ with parts $\equiv \pm 34 \pmod{68}$ having $1$ color (uncolored) and claims $K_1(n) + K_2(n-16) = K_3(n)$ for all $n \ge 16$.
- **Mathematical discrepancy**: Because $34 \equiv -34 \pmod{68}$, the shorthand $(q^{r\pm}; q^{68})_\infty := (q^r, q^{68-r}; q^{68})_\infty$ (Eq. `(4.4)`) satisfies
  $$(q^{34\pm}; q^{68})_\infty = (q^{34}; q^{68})_\infty^2, \qquad (q^{34\pm}; q^{68})_\infty^2 = (q^{34}; q^{68})_\infty^4.$$
  Consequently, the generating functions established in Eqs. `(4.7)` and `(4.9)` give parts $\equiv 34 \pmod{68}$ **4 colors** (not 2) in $D_1, D_2$, and **2 colors** (not 1) in $K_1, K_2$. For $n < 34$ (including Examples 4.1 at $n = 16$ and 4.2 at $n = 18$), no part $\equiv 34 \pmod{68}$ can appear, so the literal and repaired counts coincide. At $n = 34$, the literal counts fail:
  - $D_1^{\mathrm{lit}}(34) = 77$, $D_2^{\mathrm{lit}}(18) = 1$, $D_3(34) = 78$, so $D_1^{\mathrm{lit}}(34) - D_2^{\mathrm{lit}}(18) - D_3(34) = -2 \neq 0$ (whereas the repaired count has $D_1(34) = 79$, giving $79 - 1 - 78 = 0$).
  - $K_1^{\mathrm{lit}}(34) = 78$, $K_2^{\mathrm{lit}}(18) = 0$, $K_3(34) = 79$, so $K_1^{\mathrm{lit}}(34) + K_2^{\mathrm{lit}}(18) = 78 \neq 79 = K_3(34)$ (whereas the repaired count has $K_1(34) = 79$, giving $79 + 0 = 79$).
- **Lean formalization** (in `Papers/arxiv_2605_28841/ColorPartitions.lean`):
  - Repaired Theorems 4.1 and 4.2 (matching Eqs. `(4.7)` and `(4.9)`): `Papers.arxiv_2605_28841.theorem_4_1`, `Papers.arxiv_2605_28841.theorem_4_1_int`, `Papers.arxiv_2605_28841.theorem_4_2`
  - Examples 4.1 and 4.2: `Papers.arxiv_2605_28841.example_4_1`, `Papers.arxiv_2605_28841.example_4_2`
  - Counterexamples at $n = 34$: `Papers.arxiv_2605_28841.theorem_4_1_literal_counterexample`, `Papers.arxiv_2605_28841.theorem_4_1_literal_false`, `Papers.arxiv_2605_28841.theorem_4_2_literal_counterexample`, and `Papers.arxiv_2605_28841.theorem_4_2_literal_false`
