# On Congruences modulo powers of 3 for Simultaneously $l$-Regular and $t$-Distinct Partitions in $k$-Colors (`arXiv:2607.11499v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Anjelin Mariya Johnson and S. N. Fathima,
*On Congruences modulo powers of 3 for Simultaneously $l$-Regular and $t$-Distinct Partitions in
$k$-Colors*, `arXiv:2607.11499v3`, proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). All paper-local declarations live inside
`namespace Papers.arxiv_2607_11499`.

## Source & Attribution

- **Title**: *On Congruences modulo powers of 3 for Simultaneously $l$-Regular and $t$-Distinct
  Partitions in $k$-Colors*
- **Authors**: Anjelin Mariya Johnson, S. N. Fathima
- **Copyright**: Copyright © 2026 Anjelin Mariya Johnson and S. N. Fathima (retained by the
  authors under the license below)
- **Source**: [arXiv:2607.11499](https://arxiv.org/abs/2607.11499) (formalized version:
  `arXiv:2607.11499v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper and this adapted work are provided as-is,
  without warranties or representations of any kind (see Section 5 of the
  [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2607_11499/` and
  `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint,
  translating its definitions, $q$-series and Laurent-series identities, $3$-adic valuation
  arguments, and congruence theorems into machine-checked proofs.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

Every formalizable definition, lemma, theorem, and corollary in the compiled source
(`Huffing-s_regular_t_distinct_in_3_colors.tex`, up to `\end{document}`) is formalized
unconditionally with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), inside `namespace Papers.arxiv_2607_11499`:

- **Simultaneously $l$-regular and $t$-distinct colored partitions**: `rdCount`, `rdSeries`,
  `rdColored`, `rdColoredSeries`, Keith's generating function, the $k$-colored generating function
  $\left(\frac{E_l E_t}{E_1 E_{lt}}\right)^k$ (Eq. (1.1)), and benchmark counts $RD^{3,3}(5) = 3$
  and $RD_3^{3,3}(2) = 9$.
- **Hirschhorn's $3$-dissection and the Huffing operator $H_3$**: the bilateral series $P(q)$,
  $E_1^3 = P(q^3) - 3q E_9^3$ (Eq. (2.1)), the cubic identity $P(q)^3 E_3^3 = E_1^{12} + 27 q E_3^{12}$,
  the modular equation $\zeta^3 + 9\zeta^2 + 27\zeta - T = 0$ (Eq. (2.6)), the expansion
  $H_3(\zeta^{-i}) = \sum_{j=1}^i m_{i,j} / T^j$ (Eq. (2.9)), uniqueness of $m_{i,j}$, and the
  shifted Huffing transition identities (Lemma 2.1, Eqs. (2.10)–(2.11)).
- **Main generating functions and congruences modulo powers of $3$**:
  - $RD_3^{3,3}(3^k n + (3^k + 1)/2)$ generating functions for all $k \ge 1$ (Theorem 1.1,
    Eqs. (1.2)–(1.3)), with $k = 1, 2$ specializations (Eqs. (1.4)–(1.5)) and congruence
    $RD_3^{3,3}(3^k n + (3^k + 1)/2) \equiv 0 \pmod{3^{k+1}}$ (Corollary 1.2, Eq. (1.6)).
  - $RD_3^{3,27}(3n + 2)$ and $RD_3^{3,27}(9n + 2)$ identities (Theorem 1.3, Eqs. (1.7)–(1.8))
    and mod-$9$ congruence (Corollary 1.4).
  - $RD_3^{3,27}(3^k n + (3^k + 13)/2)$ generating functions for all $k \ge 3$ (Theorem 1.5) and
    congruence $RD_3^{3,27}(3^k n + (3^k + 13)/2) \equiv 0 \pmod{3^{k+1}}$ (Corollary 1.6).
  - Tang's $3$-adic valuation bound $\nu_3(m_{i,j}) \ge \lfloor (9j - 3i - 1)/2 \rfloor$ and the
    inductive valuation bounds on $a_{i,j}$, $x_{k+1,j}$, and $y_{k+1,j}$ ($k \ge 2$)
    (Section 4, Eqs. (4.1)–(4.2)).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_11499/Partitions.lean` | Section 1 Euler products, single-color & $k$-colored $(l,t)$-regular-distinct partitions, and generating functions |
| `Papers/arxiv_2607_11499/HuffingOperator.lean` | Section 2 bilateral pentagonal series $P(q)$, cubic identity, $H_3$ operator, $\zeta$, $T$, and modular equation |
| `Papers/arxiv_2607_11499/Matrices.lean` | Sections 1, 2, and 4 matrices $M$, $A$, $B$, vectors $x_k$, $y_k$, and $3$-adic valuation lower bounds |
| `Papers/arxiv_2607_11499/MainTheorems.lean` | Sections 1–4 expansion of $H_3(\zeta^{-i})$, Lemma 2.1, Theorems 1.1, 1.3, 1.5, Corollaries 1.2, 1.4, 1.6, and concrete checks |

## Formalization Notes

- **Lemma 2.1 (Eq. (2.11), `Huffing-s_regular_t_distinct_in_3_colors.tex:444-461`)**: The shifted
  factor $q^{i-2}$ is formalized in `K⸨X⸩` using the signed integer exponent `(i : ℤ) - 2`
  (`huffingThree_qVar_zpow_sub_two_mul_eulerProd_div`), so $i = 1$ yields $q^{-1}$ directly without
  natural-number subtraction truncation, and the bound summation index $j$ ranges over
  `Finset.Icc 1 (3 * i - 1)` (the prose line "For integers $i,j \geq 1$" introduces $j$ as the
  summation dummy index in Eqs. (2.10)–(2.11)).
- **Theorem 1.5 proof (`Huffing-s_regular_t_distinct_in_3_colors.tex:577`)**: In the inductive step
  of Theorem 1.5, the printed summand index $y_{k+1,i}$ is a typographical slip for $y_{k+1,j}$;
  `rdColored_three_twentySeven_generating` formalizes the intended sum with $y_{k+1,j}$.
- **Section 4 (Eq. (4.2), `Huffing-s_regular_t_distinct_in_3_colors.tex:606-610`)**: The $3$-adic
  valuation lower bound $\nu_3(y_{k+1,j}) \ge k + 2 + \lfloor (9j - 9)/2 \rfloor$
  (`le_threeAdicVal_coeffVecY`) is formalized in the standing $k \ge 2$ regime ($k + 1 \ge 3$) used
  to derive Corollary 1.6 from Theorem 1.5; at $k = 1, j = 1$, $y_{2,1} = 3^2$ has valuation $2$
  (recorded in `threeAdicVal_coeffVecY_two_one`).
- **Dual series formulations**: All main generating-function identities are provided both in
  $\mathbb{Z}\llbracket X \rrbracket$ (using `Ring.inverse` on Euler-product units) and in the
  formal Laurent series field $K(\!(X)\!)$ over an arbitrary field $K$.
