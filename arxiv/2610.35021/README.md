# Formalization of `arXiv:2610.35021v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karl Dilcher and Christophe Vignat, *Multiple harmonic star sums involving
central binomial coefficients as weights* (`arXiv:2610.35021v1`), from
`harmonic4.tex`.

## Source & Attribution

- **Title**: *Multiple harmonic star sums involving central binomial coefficients as weights*
- **Author(s)**: Karl Dilcher, Christophe Vignat
- **Copyright**: Copyright © 2026 Karl Dilcher, Christophe Vignat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.35021 (`arXiv:2610.35021v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

Every compiled definition, lemma, theorem, displayed identity, and remark in
`harmonic4.tex` (`arXiv:2610.35021v1`) is formalized under standard
Lean axioms with zero `sorry`s:

- **Direct proofs of Section 2 identities**: In the source paper, Lemmas 2.1 and 2.3 quote infinite
  series evaluations (Eq. (2.2), Eq. (2.3), Eq. (2.6), Eq. (2.7)) from preprints
  `[DV1]` (`arXiv:2511.18032`) and `[DV2]` (`arXiv:2511.00109`). In this formalization, Lemmas 2.1
  and 2.3 are proved combinatorially from Lemmas 2.2 and 2.4, and the quoted infinite series
  identities Eq. (2.2), Eq. (2.3), Eq. (2.6), and Eq. (2.7) are also proved
  directly via Gosper telescoping and the $r = 0$, $x = 1$ case of the $(\arcsin x)^2$ Maclaurin
  series, avoiding any unproved preprint hypotheses.
- **Discrepancies and repairs**: Minor typographical discrepancies in displayed equations
  Eq. (1.6), Eq. (2.11), Eq. (4.2), and Eq. (4.3) (the latter two carry raw TeX equation labels
  `5.2` and `5.3` in Section 4 of `harmonic4.tex`, which compile as Eq. (4.2) and Eq. (4.3) under
  `\numberwithin{equation}{section}`) are refuted by concrete counterexamples and proved in sharp
  corrected form under `## Formalization Notes` below.

## Formalization Notes

All notes below refer to the compiled source `harmonic4.tex`
(`arXiv:2610.35021v1`). In each case, the discrepancy is a minor typographical slip in a displayed
formula; both the concrete counterexample and the sharp repaired identity are proved in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Equation (1.6) (`harmonic4.tex:120-123`, `arXiv:2610.35021v1`)

- **Compiled statement**:
  $$t_n^*(\{2\}^r) = \frac{n\binom{2n}{n}}{2^{4n-3}}
  \sum_{k=1}^n \binom{2n-1}{nk} \frac{(-1)^{k-1}}{(2k-1)^{2r}}.$$
- **Notes**: The lower binomial index prints `nk` rather than `n - k`, and the denominator
  exponent prints `2r` rather than `2r + 1`.
- **Lean declarations (`Papers/arxiv_2610_35021/IntroAndTaurasoZhao.lean`)**:
  - `Papers.arxiv_2610_35021.eq_1_6_literal_false`: disproves the literal formula at
    $n = 2, r = 1$ ($\frac{10}{9} \ne \frac{9}{8}$).
  - `Papers.arxiv_2610_35021.eq_1_6_even_pow_false`: disproves the variant with $\binom{2n-1}{n-k}$
    and exponent $2r$ at $n = 2, r = 1$ ($\frac{10}{9} \ne \frac{13}{12}$).
  - `Papers.arxiv_2610_35021.eq_1_6_repaired`: proves the sharp corrected formula for all
    $n \ge 1$ and $r \ge 0$ with $\binom{2n-1}{n-k}$ and $(2k-1)^{2r+1}$.

### 2. Equation (2.11) (`harmonic4.tex:263-266`, `arXiv:2610.35021v1`)

- **Compiled statement**:
  $$\binom{2n-1}{n-\ell} = \binom{2n+1}{n+1-\ell}\frac{(n-\ell+1)(n-\ell)}{2n(2n+1)}.$$
- **Notes**: The second numerator factor prints $(n - \ell)$ instead of $(n + \ell)$. In the
  following induction step (`harmonic4.tex:282`), the paper uses the intended factor
  $4(n - \ell + 1)(n + \ell)$.
- **Lean declarations (`Papers/arxiv_2610_35021/CombinatorialIdentities.lean`)**:
  - `Papers.arxiv_2610_35021.eq_2_11_literal_false`: disproves the literal formula at
    $n = 1, \ell = 1$ ($1 \ne 0$).
  - `Papers.arxiv_2610_35021.choose_two_mul_pred_eq`: proves the sharp corrected identity with
    $(n - \ell + 1)(n + \ell)$ for all $1 \le \ell \le n$.

### 3. Equation (4.2) (raw TeX label `5.2`, `harmonic4.tex:349-351`, `arXiv:2610.35021v1`)

- **Compiled statement**:
  $$H_n^*(\{1\}^r) = \sum_{k=1}^n \binom{n}{k} \frac{(-1)^k}{k^r}.$$
- **Notes**: In Section 4 of `harmonic4.tex`, the raw TeX equation labels `5.1`–`5.3` compile as
  Eq. (4.1)–(4.3) under `\numberwithin{equation}{section}`. Setting $x = -1$ in Eq. (4.1) produces
  $(1 + (-1))^{k_1} - 1 = -1$ (for $k_1 \ge 1$) on the left-hand side, reversing the sign and
  requiring $(-1)^{k-1}$ in place of $(-1)^k$.
- **Lean declarations (`Papers/arxiv_2610_35021/IntroAndTaurasoZhao.lean`)**:
  - `Papers.arxiv_2610_35021.eq_5_2_literal_false`: disproves the literal formula at
    $n = 1, r = 1$ ($1 \ne -1$).
  - `Papers.arxiv_2610_35021.eq_5_2_repaired`: proves the sharp identity with $(-1)^{k-1}$ for
    all $n \ge 0$ and $r \ge 1$.

### 4. Equation (4.3) (raw TeX label `5.3`, `harmonic4.tex:355-359`, `arXiv:2610.35021v1`)

- **Compiled statement**:
  $$\sum_{1 \le k_1 \le \cdots \le k_r \le n} \frac{(1+x)^{k_1}}{k_1 \cdots k_r}
  (-1)^{k_r} \binom{n}{k_r} = \sum_{k=1}^n \frac{x^k - 1}{k^r}.$$
- **Notes**: As noted above, the raw TeX equation label `5.3` in Section 4 compiles as Eq. (4.3)
  under `\numberwithin{equation}{section}`. With $(1 + x)^{k_1}$ on the left-hand side, the
  right-hand side numerator is $(-x)^k - 1$ rather than $x^k - 1$ (equivalently, $(1 - x)^{k_1}$
  on the left-hand side with $x^k - 1$ on the right-hand side).
- **Lean declarations (`Papers/arxiv_2610_35021/IntroAndTaurasoZhao.lean`)**:
  - `Papers.arxiv_2610_35021.eq_5_3_literal_false`: disproves the literal formula at
    $n = 1, r = 1, x = -1$ ($0 \ne -2$).
  - `Papers.arxiv_2610_35021.eq_5_3_repaired`: proves the sharp identity with $((-x)^k - 1)/k^r$
    over any field of characteristic zero for all $n \ge 0$ and $r \ge 1$.

### 5. Minor Proof and Remark Index Notes

- `harmonic4.tex:260`: The proof of Lemma 2.4 writes `"The base case \ell=1 is clear"`, meaning the
  induction base case $n = \ell$; formalized at $n = \ell$ in `lemma_2_4`.
- `harmonic4.tex:308`: The display inside the proof of Theorem 1.1 prints an extra `=` between
  `\frac{4}{(2k+1)^{2r-2}}` and `\frac{\binom{2n}{n-2k-1}}{\binom{2n}{n}(2k+1)^2}` in place of
  multiplication; formalized as multiplication in `theorem_1_1_weighted`.
- `harmonic4.tex:392`: The remark following Theorem 4.1 writes $a_{j,\ell} = (2j+1)^2/(2\ell+1)^2$
  to recover Eq. (2.10) (an index shift of $+1$, formalized directly in
  `theorem_4_1_recover_even_shifted`); the sequence recovering Eq. (2.10) unshifted for
  $1 \le \ell \le n$ is $a_{j,\ell} = (2j-1)^2/(2\ell-1)^2$, formalized in `theorem_4_1_recover_even`.

## Module Structure

| Module | Contents | Source coverage |
| :--- | :--- | :--- |
| `Papers/arxiv_2610_35021/Defs.lean` | Bridges to `Mathlib`/`PaperLib` harmonic sums, monotone-tuple characterizations, `weightedStarSum` | Section 1 (Eq. (1.1)–(1.4)) |
| `Papers/arxiv_2610_35021/CombinatorialIdentities.lean` | Finite and infinite central-binomial identities, Eq. (2.11) counterexample and repair, Eq. (2.12) | Section 2 (Lemmas 2.1–2.4; Eq. (2.1), Eq. (2.4)–(2.12)) |
| `Papers/arxiv_2610_35021/IntroAndTaurasoZhao.lean` | Background star identity Eq. (1.5), repaired Eq. (1.6), Tauraso–Zhao identities | Section 1 (Eq. (1.5), Eq. (1.6)), Section 4 Item 1 (Eq. (4.1)–(4.3), raw TeX labels `5.1`–`5.3`) |
| `Papers/arxiv_2610_35021/Theorem4AndArcsin.lean` | Maclaurin series for $(\arcsin x)^{2r+1}$ and $(\arcsin x)^{2r+2}$ on `|x| ≤ 1`, Theorem 4.1 over any field, recoveries of Eq. (2.4) and Eq. (2.10) | Section 4 Items 2–3 (Theorem 4.1, Eq. (4.4)) |
| `Papers/arxiv_2610_35021/MainTheorems.lean` | Infinite series Eq. (2.2) and Eq. (2.3), Theorems 1.1 and 1.2 in weighted and monotone forms, Eq. (3.1) and Eq. (3.2), concrete `n = 2, r = 2` checks | Section 1 (Theorems 1.1 and 1.2; Eq. (1.7), Eq. (1.8)), Section 2 (Eq. (2.2), Eq. (2.3)), Section 3 (Eq. (3.1), Eq. (3.2)) |
| `Papers/arxiv_2610_35021.lean` | Root umbrella module re-exporting the five modules above | Full paper |

## Source-to-Lean Correspondence

- **Equation (1.1)** (`harmonic4.tex:68`): `harmonic_cast_eq_genHarmonic`,
  `harmonic_cast_eq_sum_Icc`
- **Equation (1.2)** (`harmonic4.tex:76`): `multipleHarmonicSum`,
  `multipleHarmonicSum_eq_sum_strictMono`, `multipleHarmonicSum_eq_multipleHarmonic`
- **Equation (1.3)** (`harmonic4.tex:81`): `multipleHarmonicStarSum`,
  `multipleHarmonicStarSum_eq_sum_monotone`, `multipleHarmonicStarSum_eq_unsignedHarmonicStar`
- **Equation (1.4)** (`harmonic4.tex:87-90`): `multipleTHarmonicSum`,
  `multipleTHarmonicStarSum`, `multipleTHarmonicSum_singleton_eq_oddHarmonic`,
  `multipleTHarmonicStarSum_singleton_eq_oddHarmonic`
- **Equation (1.5)** (`harmonic4.tex:116-118`): `eq_1_5`
- **Equation (1.6)** (`harmonic4.tex:120-123`): `eq_1_6_literal_false`,
  `eq_1_6_even_pow_false`, `eq_1_6_repaired` (see `## Formalization Notes`)
- **Theorem 1.1** (displayed as Eq. (1.7); induction step Eq. (3.1); `harmonic4.tex:128-135, 291-312`):
  `theorem_1_1_weighted`, `theorem_1_1`, `eq_3_1`, `theorem_1_1_n2_r2`
- **Theorem 1.2** (displayed as Eq. (1.8); induction step Eq. (3.2); `harmonic4.tex:141-148, 314-335`):
  `theorem_1_2_weighted`, `theorem_1_2`, `eq_3_2`, `theorem_1_2_n2_r2`
- **Lemma 2.1** (displayed as Eq. (2.1); `harmonic4.tex:170-176`): `lemma_2_1`
- **Equations (2.2) and (2.3)** (`harmonic4.tex:181-196`): `eq_2_2`, `eq_2_3`,
  `eq_2_3_combined`
- **Lemma 2.2** (displayed as Eq. (2.4); `harmonic4.tex:201-207`): `lemma_2_2`
- **Lemma 2.3** (displayed as Eq. (2.5); `harmonic4.tex:215-221`): `lemma_2_3`
- **Equations (2.6)–(2.9)** (`harmonic4.tex:225-246`):
  `eq_2_6`, `eq_2_7`, `eq_2_8`, `centralBinom_pred_nat`, `centralBinom_pred_div`
- **Lemma 2.4** (displayed as Eq. (2.10); proof displays Eq. (2.11) and Eq. (2.12); `harmonic4.tex:251-287`):
  `lemma_2_4`, `eq_2_11_literal_false`, `choose_two_mul_pred_eq`, `lemma_2_4_step`, `eq_2_12`
- **Section 4 Item 1: Equations (4.1)–(4.3)** (raw TeX labels `5.1`–`5.3`, compiled as Eq. (4.1)–(4.3) under `\numberwithin{equation}{section}`; `harmonic4.tex:339-360`): `eq_5_1`,
  `eq_5_1_monotone`, `eq_5_2_literal_false`, `eq_5_2_repaired`, `eq_5_3_literal_false`,
  `eq_5_3_base`, `eq_5_3_succ`, `eq_5_3_repaired` (see `## Formalization Notes`)
- **Section 4 Item 2** (unnumbered arcsine power series displays; `harmonic4.tex:361-374`): `arcsinOddTerm`,
  `arcsinEvenTerm`, `hasSum_arcsin_odd_pow`, `hasSum_arcsin_even_pow_succ`,
  `hasSum_arcsin_even_pow`, `hasSum_four_pow_div_centralBinom_mul_sq`
- **Theorem 4.1** (Section 4 Item 3, displayed as Eq. (4.4); `harmonic4.tex:376-395`): `theorem_4_1`,
  `theorem_4_1_real`, `theorem_4_1_complex`, `theorem_4_1_recover_odd`, `theorem_4_1_recover_even`,
  `theorem_4_1_recover_even_shifted`

## Verification

Run the scoped build, linter, and module-system checks from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2610_35021
```
