# Solutions for Hecke Sum Questions of Banerjee and Bringmann (`arXiv:2605.15107`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George E. Andrews and Mohamed El Bachraoui, *Solutions for Hecke Sum
Questions of Banerjee and Bringmann* (`arXiv:2605.15107`, May 2026 preprint
`Solution_Bnrj-Brng_conjectture.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: Solutions for Hecke Sum Questions of Banerjee and Bringmann
- **Authors**: George E. Andrews, Mohamed El Bachraoui
- **Copyright**: Copyright © 2026 George E. Andrews and Mohamed El Bachraoui
- **Source**: <https://arxiv.org/abs/2605.15107> (`arXiv:2605.15107v2`, May 2026,
  `Solution_Bnrj-Brng_conjectture.tex`)
- **Source Paper License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The underlying preprint is distributed by its authors under CC BY 4.0
  without warranties or representations (Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: This directory and [`Papers/arxiv_2605_15107.lean`](Papers/arxiv_2605_15107/)
  (`README.md`, `formalization.yaml`, and the Lean 4 modules) are an AI-generated formalization
  adapted from the source preprint by translating its definitions, lemmas, theorems, and corollaries
  into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

All five numbered statements in `Solution_Bnrj-Brng_conjectture.tex` (Theorem 1, Corollaries 2 and
3, and Lemmas 1 and 2) are formalized inside `namespace Papers.arxiv_2605_15107` using complex
$q$-Pochhammer products (`TauCeti.qPochhammer` and `TauCeti.qPochhammerInf`), Gaussian $q$-binomial
coefficients (`QAnalogue.qBinom`), formal power series (`PowerSeries`), and complex analytic
summation (`HasSum`, `Summable`, `tsum`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- The sieve operator $|\mathcal{S}_{N, r}$ is formalized both algebraically on formal power series
  (`Papers.arxiv_2605_15107.sieve`, connected to `PowerSeries.expand` and `PowerSeries.dissect`) and
  analytically on complex functions via discrete Fourier averaging over $N$-th roots of unity
  (`Papers.arxiv_2605_15107.sieveFilter`), bridged explicitly by
  `Papers.arxiv_2605_15107.sieveFilter_eq_tsum_coeff_sieve` and
  `Papers.arxiv_2605_15107.hasSum_coeff_sieve`.
- MacMahon's finite Jacobi triple product
  (`Papers.arxiv_2605_15107.prod_qPochhammer_eq_sum_qBinom_Icc`) and the finite pentagonal sum
  identity (`Papers.arxiv_2605_15107.shiftedFinitePentagonalSum_eq`,
  `Papers.arxiv_2605_15107.finitePentagonalSum_eq`) are proved algebraically over general fields and
  commutative rings before specialization to $\mathbb{C}$.

## Statement Map

| Paper statement | Lean declaration(s) (in `Papers.arxiv_2605_15107`) | Module |
|:--- |:--- |:--- |
| Theorem 1 (Section 1, Eqs. (2)–(3); proved in Section 3) | `sieveFilter_two_zero_heckePa`, `sieveFilter_two_one_heckePa` | [`TwoVarTheorem.lean`](Papers/arxiv_2605_15107/TwoVarTheorem.lean) |
| Corollary 2 (Section 1, Eq. (4); proved in Section 3) | `sieveFilter_two_zero_heckeP` | [`Corollaries.lean`](Papers/arxiv_2605_15107/Corollaries.lean) |
| Corollary 3 (Section 1, Eq. (5); proved in Section 3) | `sieveFilter_two_one_heckeP` | [`Corollaries.lean`](Papers/arxiv_2605_15107/Corollaries.lean) |
| Lemma 1 (Section 2, Eqs. (13)–(15)) | `finitePentagonalSum_eq`, `finitePentagonalSum_rec`, `shiftedFinitePentagonalSum_eq`, `shiftedFinitePentagonalSum_rec` | [`ElementaryLemmas.lean`](Papers/arxiv_2605_15107/ElementaryLemmas.lean) |
| Lemma 2 (Section 2, Eqs. (16)–(17)) | `tsum_tail_eq`, `hasSum_tail`, `hasSum_tail_rhs` | [`ElementaryLemmas.lean`](Papers/arxiv_2605_15107/ElementaryLemmas.lean) |

## Module Map

| Source section / items | Description | Module |
|:--- |:--- |:--- |
| Section 1 (Eq. (1)), Section 2 (Eqs. (6)–(8)), plus companion definitions & symmetries | Sieve operators (`sieve`, `sieveFilter`), series $S, S_a, P_a$, summability on $\lVert q \rVert < 1$, conjugate Bailey pairs, Bailey's transform, and additional parameter symmetries and companion series ($S_{r, N}, T, U, V, C_r, D_r$) | [`Defs.lean`](Papers/arxiv_2605_15107/Defs.lean) |
| Section 2 (Eq. (12), Lemma 1 / Eqs. (13)–(15), Lemma 2 / Eqs. (16)–(17)) | Finite Euler pentagonal sum $D_N(q)$, denominator-cleared polynomial form, 3-step recurrence, Euler tail expansion, and conjugate Bailey tail summation identity | [`ElementaryLemmas.lean`](Papers/arxiv_2605_15107/ElementaryLemmas.lean) |
| Section 1 (Theorem 1 / Eqs. (2)–(3)) & Section 3 (Eqs. (18)–(29)) | MacMahon's finite Jacobi identity (Eq. (18)) and symmetric forms (Eqs. (19)–(20)), two-variable Bailey pair (Eqs. (21)–(22)) and Lovejoy's conjugate Bailey pair (Eqs. (23)–(25)), bilateral master identity (Eq. (26)), parity separation (Eqs. (27)–(29)), and proof of Theorem 1 | [`TwoVarTheorem.lean`](Papers/arxiv_2605_15107/TwoVarTheorem.lean) |
| Section 1 & Section 3 (Corollaries 2–3 / Eqs. (4)–(5)), plus additional specializations | Specializations at $a = 1$ (Corollaries 2 and 3 for $S(q)$), plus additional proved consequences for modulo-4 odd residue separation ($S_{1, 4} = 0$, $S_{3, 4} = S_{1, 2}$) and cyclotomic specializations ($a = i, e^{\pi i / 3}, e^{2 \pi i / 3}$) | [`Corollaries.lean`](Papers/arxiv_2605_15107/Corollaries.lean) |
| Umbrella | Public re-export of all four modules | [`arxiv_2605_15107.lean`](Papers/arxiv_2605_15107/) |

## Formalization Notes

- **Sieve operator bridge**: The preprint defines $F(q) \mid \mathcal{S}_{N, r}$ on power series
  $\sum_{n \ge 0} A(n) q^n$. The formalization provides both the algebraic operator `sieve` on
  `PowerSeries R` and the analytic discrete Fourier average `sieveFilter` on `ℂ → ℂ`, and proves
  their agreement on absolutely convergent power series in `sieveFilter_eq_tsum_coeff_sieve` and
  `hasSum_coeff_sieve`.
- **Explicit side conditions**: In Lemma 1, the paper's sum $D_N(q)$ contains negative powers of $q$,
  so `finitePentagonalSum_eq` and `finitePentagonalSum_rec` take $q \ne 0$ over any field $K$; the
  denominator-cleared polynomial identity `shiftedFinitePentagonalSum_eq` holds for all $q$ in any
  commutative ring $R$. Similarly, Theorem 1 (`sieveFilter_two_zero_heckePa`,
  `sieveFilter_two_one_heckePa`) takes $a \ne 0$ and $\lVert q \rVert < 1$, matching the paper's
  assumption that $a$ is a nonzero complex number and $|q| < 1$.
- **Additional proved consequences**: Beyond the five numbered statements of
  `Solution_Bnrj-Brng_conjectture.tex`, `Defs.lean` and `Corollaries.lean` include proved parameter
  symmetries ($a \leftrightarrow a^{-1}$ and $a \leftrightarrow -a$), modulo-4 odd residue
  separation for $(q^4; q^4)_\infty S(q)$ and $S(q)$, and cyclotomic specializations of Theorem 1 at
  $a = i$, $a = e^{\pi i / 3}$, and $a = e^{2 \pi i / 3}$.
