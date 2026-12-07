# Analytic Proofs of Andrews--Bachraoui Identities Related to Two-Color Partitions (`arxiv-2607.07079`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Source**: Gaurab Bardhan and Nipen Saikia, *"Analytic proofs of Andrews-Bachraoui identities
related to two-color partitions with evens in one color"*, `arXiv:2607.07079`
(`2-color-ident.tex`).

None.

## Source & Attribution

- **Title**: *Analytic proofs of Andrews-Bachraoui identities related to two-color partitions with evens in one color*
- **Author(s)**: Gaurab Bardhan, Nipen Saikia
- **Copyright**: Copyright © 2026 Gaurab Bardhan, Nipen Saikia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07079 (`arXiv:2607.07079v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes Sections 1--4 of `2-color-ident.tex`
(`arXiv:2607.07079`) in Lean 4 inside `namespace Papers.arxiv_2607_07079`, covering every
definition, preliminary lemma, analytic $q$-series identity, congruence theorem, corollary, and
remarked family of explicit congruences in the compiled preprint. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms or external megatheorems.

## Module Structure

- [`Papers/arxiv_2607_07079.lean`](Papers/arxiv_2607_07079/): Root umbrella re-exporting all six
  modules below.
- [`Partitions.lean`](Papers/arxiv_2607_07079/Partitions.lean): Combinatorial definition of two-color partitions with odd
  parts in red or blue and even parts in blue (`PartColor`, `TwoColorPartition`), counting
  functions $F(n)$ (`twoColorCount`), $F_0(n)$ (`evenRedCount`), $F_1(n)$ (`oddRedCount`), and
  $H(n)$ (`colorDistinctCount`), the Remark 1.1 $n = 6$ enumeration witness ($F_0(6) = 24$,
  $F_1(6) = 16$, $F(6) = 40$), the odd-argument equality $F_0(2n+1) = F_1(2n+1)$, overpartition
  identities `(1.5)`--`(1.7)`, formal generating series, and analytic infinite-product generating
  functions `(1.3)`--`(1.4)`, `(1.8)`--`(1.9)`, and the generating functions of $F(n)$ and $H(n)$
  on $\lVert q \rVert < 1$.
- [`Preliminaries.lean`](Papers/arxiv_2607_07079/Preliminaries.lean): Section 2 prerequisites, including formal and
  analytic product representations `(2.1)`--`(2.3)` for $\varphi(q)$, $\psi(q)$, and $f(-q)$
  (plus $\varphi(-q)$), the $2$-dissections `(2.14)`--`(2.16)` (Lemmas 2.3 and 2.4) of
  $\varphi(q)$, $\varphi(q)^2$, $1 / f_1^2$, and $1 / f_1^4$, the binomial $2^t$-congruence
  `(2.17)` (Lemma 2.5), the formal Lambert series for $\sigma(n)$ modulo $2$, and the
  quadratic-form representation counts $r_2(n)$ and $r_{1,2}(n)$ with their generating-function,
  divisor-sum, and Jacobi-symbol formulas `(2.4)`--`(2.13)` (Lemmas 2.1 and 2.2).
- [`AnalyticIdentities.lean`](Papers/arxiv_2607_07079/AnalyticIdentities.lean): Section 3 analytic telescoping proofs of
  the Andrews--Bachraoui $q$-series identities `(1.1)` (`openProblemOne_eq`) and `(1.2)`
  (`openProblemTwo_eq`) over any complete normed field on $\lVert q \rVert < 1$, together with the
  finite partial-sum identities, `HasSum` / `tsum` formulations, and concrete real and complex
  witnesses.
- [`CongruencesModTwoFour.lean`](Papers/arxiv_2607_07079/CongruencesModTwoFour.lean): Section 4 congruences modulo $2$ and
  $4$: the parity characterization of $F_i(n) \pmod 2$ (Theorem 4.1), the arithmetic-progression
  characterization via quadratic and doubled-quadratic residues $\mathcal{Q}_M$ (Corollary 4.2),
  the odd-prime-power congruence modulo $2$ (Corollary 4.3), the divisor-sum recurrences for
  $n F_0(n)$ and $n F_1(n)$ modulo $2$ (Theorem 4.4), the four-case characterization of $F_0(n)$
  and $F_1(n)$ modulo $4$ (Theorem 4.5), the modulo-$4$ arithmetic-progression criterion (Corollary
  4.6), all $28$ explicit modulo-$4$ congruences of Remark 4.7, and the odd-prime-power congruence
  modulo $4$ (Corollary 4.8).
- [`CongruencesModEightEven.lean`](Papers/arxiv_2607_07079/CongruencesModEightEven.lean): Section 4 congruences modulo $8$
  on even arguments: the four-case characterizations of $F_0(2n)$ and $F_1(2n)$ modulo $8$
  (Theorem 4.9), the arithmetic-progression characterization $8 \mid F_i(2(Mn+r))$ (Corollary 4.10),
  all $28$ explicit modulo-$8$ congruences across moduli $8, 12, 14, 16, 18, 20, 24, 28, 30$
  (Remark 4.11), and concrete four-case witnesses.
- [`CongruencesModEightOdd.lean`](Papers/arxiv_2607_07079/CongruencesModEightOdd.lean): Section 4 congruences modulo $8$
  on odd arguments: the pronic indicator $\varepsilon(n)$ (`pronicIndicator`), the Jacobi divisor
  sum $\mathcal{D}(n)$ (`jacobiDivisorSum`), the modulo-$8$ formula and four-case characterization
  of $F_i(4n+1)$ (Theorem 4.12), the characterization of $8 \mid F_i(4n+1)$ (Corollary 4.13), the
  pentagonal representation-parity characterization of $F_i(4n+3) \pmod 8$ (Theorem 4.14), and
  concrete witnesses realizing every residue branch.
