# Formalization of *On one type of ud-preserving mapping*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers, theorem/equation numbers, and point numbers refer to the compiled LaTeX source
`Buckudtiterationsnew.tex` (`arXiv:2603.18121v3`). Every discrepancy below is witnessed on genuine
mathematical carriers satisfying all standing assumptions of the paper (pairwise coprime radices
$m_i \ge 2$ and full-length cyclic coordinate permutations $\pi_i$) in
[`ErrataCounterexamples.lean`](Papers/arxiv_2603_18121/ErrataCounterexamples.lean).

### 1. Carry propagation in coordinatewise iteration, singleton null-density, and Buck equidistribution (Section 2: Theorem 1, Eq. (4), and Point 9; lines 189–195, 271–273)

- **Compiled source**: Under pairwise coprime radices $m_i$ and full-length cyclic permutations
  $\pi_i$ on $\mathbb{Z}_{m_i}$, Eq. (4) (lines 189–192) defines
  $T_{\boldsymbol{\pi}}^{(n)}(\alpha) = \sum_{j=0}^{\infty} \pi_j^n(b_j(\alpha)) / B_{j+1}$;
  Theorem 1 (lines 193–195) states that for every $\alpha \in [0, 1)$, the iterate sequence
  $v(n) = T_{\boldsymbol{\pi}}^n(\alpha)$ is Buck uniformly distributed modulo $1$; and Point 9
  (lines 271–273) asserts that $v^{-1}(\{x\})$ is Buck measurable with Buck density $0$ for every
  $x \in [0, 1]$. (In v3, Theorem 2 restricts $T_{\boldsymbol{\pi}}^n(\alpha) =
  T_{\boldsymbol{\pi}}^{(n)}(\alpha)$ to $\alpha \in \mathbb{I} = [0, 1] \setminus
  \bigcup_{n=1}^{\infty} T_{\boldsymbol{\pi}}^{-n}(\mathbb{Q})$, whereas Theorem 1 and Point 9
  remain stated for all $\alpha \in [0, 1)$.)
- **Discrepancy and repair**: When $\pi_j^n(b_j(\alpha)) = m_j - 1$ for all sufficiently large $j$,
  the permuted tail sums by telescoping to $1 / B_N$, triggering a carry into lower coordinates so
  that the canonical Cantor digits of $T_{\boldsymbol{\pi}}^n(\alpha)$ no longer agree with
  $\pi_j^n(b_j(\alpha))$. Two sharp amended formulations hold in
  [`IterationsAndUD.lean`](Papers/arxiv_2603_18121/IterationsAndUD.lean):
  - **Form A (carry-free locus)**: Restricting to points satisfying `IsOrbitCarryFree m π α`—whose
    complement in $[0, 1)$ is countable and has Lebesgue measure zero
    (`countable_not_isOrbitCarryFree`, `volume_not_isOrbitCarryFree_eq_zero`)—yields
    `iterate_udPermMap_eq_cantorSeriesSum`, `isBuckEquidistributedModOne_iterate_of_isOrbitCarryFree`,
    and `iterate_preimage_singleton_buckMeasurable_zero_of_isOrbitCarryFree`.
  - **Form B (zero-tail carry-free permutations)**: Whenever `IsZeroTailCarryFree m π` holds
    (satisfied in particular by the standard cyclic shifts `finRotate`,
    `isZeroTailCarryFree_finRotate`), every orbit starting at any $\alpha \in [0, 1]$
    eventually enters a carry-free orbit (`exists_iterate_isOrbitCarryFree_of_isZeroTailCarryFree`),
    giving unconditional Buck equidistribution (`isBuckEquidistributedModOne_iterate_of_isZeroTailCarryFree`)
    and singleton null-density (`iterate_preimage_singleton_buckMeasurable_zero_of_isZeroTailCarryFree`),
    instantiated on odd prime radices in `isBuckEquidistributedModOne_iterate_nth_prime_finRotate`.
- **Counterexamples** (`ErrataCounterexamples.lean`): Taking odd prime radices `oddPrimeRadix`
  ($3, 5, 7, 11, \dots$) and inverse cyclic shifts `(finRotate (oddPrimeRadix i))⁻¹`
  ($x \mapsto (x - 1) \bmod m_i$, full-length cyclic via `cycleType_finRotate_of_le` and
  `Equiv.Perm.cycleType_inv`), $\alpha = 1/3 \in [0, 1)$ has proper digits $(1, 0, 0, \dots)$ mapped
  to $(0, m_1 - 1, m_2 - 1, \dots)$, making $1/3$ a fixed point of `udPermMap`
  (`udPermMap_finRotate_inv_one_third`, `iterate_udPermMap_finRotate_inv_one_third`). This refutes
  unrestricted coordinatewise equality $T_{\boldsymbol{\pi}}^n(\alpha) = T_{\boldsymbol{\pi}}^{(n)}(\alpha)$
  at $n = 2$ (`counterexample_eq_suma`; note that $1/3 \notin \mathbb{I}$ since
  $T_{\boldsymbol{\pi}}(1/3) = 1/3 \in \mathbb{Q}$), Point 9 at $x = 1/3$ where the preimage equals
  $\mathbb{N}$ of Buck density $1$ (`counterexample_point_seven`), and Theorem 1
  (`counterexample_thm_iter`).

### 2. Euclidean continuity and uniform continuity on $[0, 1]$ (Section 2: Point 2; lines 185–186)

- **Compiled source**: Following the definition of $T_{\boldsymbol{\pi}}$, Point 2 (lines 185–186)
  asserts that $T_{\boldsymbol{\pi}}$ is uniformly continuous on $[0, 1]$.
- **Discrepancy and repair**: The cylinder characterization of Point 5 gives uniform oscillation at
  most $1 / B_n$ on each half-open cylinder $I_j^{(n)}$
  (`abs_udPermMap_sub_le_of_mem_cantorCylinder`) and Euclidean continuity at every $\alpha \in [0, 1)$
  with infinitely many nonzero Cantor digits (`continuousAt_udPermMap_of_frequently_pos` in
  [`Mapping.lean`](Papers/arxiv_2603_18121/Mapping.lean)). Across adjacent cylinders meeting at a Cantor rational
  $k / B_{k+1} \in (0, 1)$, however, continuity in the Euclidean topology would force
  $\pi_k(c + 1) - \pi_k(c)$ to take a constant integer value $\delta \in \{1, -1\}$ for all
  $c < m_k - 1$, making $\pi_k$ either the identity or an involution for $m_k \ge 3$, contradicting
  full-length cyclicity (`(π k).cycleType = {m k}`).
- **Counterexamples** (`ErrataCounterexamples.lean`): `not_continuousOn_udPermMap` and
  `not_uniformContinuousOn_udPermMap` prove that for every pairwise coprime radix sequence $m$ and
  full-length cyclic family $\pi$, `udPermMap m π` is neither continuous nor uniformly continuous on
  `[0, 1]`.

### 3. Sign at $a_s = 0$ and derivative typo in the integer derivative formula (Section 3: Point 11; lines 371–374)

- **Compiled source**: Point 11 (lines 371–374) writes that if $T_{\boldsymbol{\pi}}$ has a
  derivative at $\alpha \in [0, 1]$, then "$T_{\boldsymbol{\pi}}(\alpha)$ is integer and its value
  is $\pi_s(a_s) - \pi_s(a_s - 1)$ for sufficiently large $s$ where $a_s \neq 0$, or
  $\pi_s(0) - \pi_s(1)$ if for infinitely many $s$ we have $a_s = 0$."
- **Discrepancy and repair**: Beyond the typographical omission of the prime in
  $T_{\boldsymbol{\pi}}(\alpha)$ for $T'_{\boldsymbol{\pi}}(\alpha)$, substituting $a_s = 0$ and
  $\ell_s = 1$ into Eq. (11) (lines 365–369) gives denominator $a_s - \ell_s = -1$, so the secant
  quotient is $(\pi_s(0) - \pi_s(1)) / (0 - 1) = \pi_s(1) - \pi_s(0)$ rather than
  $\pi_s(0) - \pi_s(1)$. The sharp formula across all $\alpha \in [0, 1]$ is proved in
  `hasDerivWithinAt_udPermMap_int_formula` and `hasDerivAt_udPermMap_int_formula`
  ([`MonotonicityAndDerivative.lean`](Papers/arxiv_2603_18121/MonotonicityAndDerivative.lean)).
- **Counterexample** (`ErrataCounterexamples.lean`): For the pairwise coprime prime radices
  `fifthPrimeRadix` ($5, 7, 11, \dots$) and explicit full-length cyclic permutations
  `zigzagAntitonePerm` (`cycleType_zigzagAntitonePerm`),
  `hasDerivWithinAt_udPermMap_zigzagAntitonePerm_zero` and `counterexample_point_nine_sign` prove
  that `udPermMap` has derivative $-1$ within $[0, 1]$ at $\alpha = 0$ (where $a_s = 0$ for all
  $s$), whereas $\pi_s(0) - \pi_s(1) = +1 \neq -1$ for every $s \in \mathbb{N}$.

### 4. Point 12 secant-limit-$1$ hypothesis at maximal digits under $\pi_s = (0\,1\,\dots\,m_s - 1)$ (Section 3: Points 12–13; lines 384–393)

- **Compiled source**: Point 13 (lines 391–393) asserts that the hypothesis of Point 12
  (lines 384–387)—that for every sequence of digits $(a_s)_{s \in S}$ there exist
  $\ell_s \in \mathbb{Z}_{m_s} \setminus \{a_s\}$ whose discrete secants
  $(\pi_s(a_s) - \pi_s(\ell_s)) / (a_s - \ell_s)$ from Eq. (11) converge to $1$ along $S$—is
  satisfied whenever $\pi_s = (0\,1\,2\,3\,\dots\,m_s - 1)$ for infinitely many $s$.
- **Discrepancy and repair**: When $a_s = m_s - 1$ (realized in particular at $\alpha = 1$),
  $\pi_s(a_s) = 0$ and $\pi_s(\ell_s) = \ell_s + 1$ for every $\ell_s \in \mathbb{Z}_{m_s} \setminus
  \{m_s - 1\}$, making every discrete secant quotient $-(\ell_s + 1) / (m_s - 1 - \ell_s) < 0$. The
  secant-limit-$1$ criterion holds for all digit sequences satisfying $a_s < m_s - 1$ on $S$
  (`finRotate_secant_tendsto_one_of_lt_pred`), and nowhere-differentiability on $[0, 1]$ holds
  unconditionally whenever `π s = finRotate (m s)` infinitely often
  (`not_differentiable_udPermMap_of_frequently_finRotate` in
  [`MonotonicityAndDerivative.lean`](Papers/arxiv_2603_18121/MonotonicityAndDerivative.lean)).
- **Counterexample** (`ErrataCounterexamples.lean`): `counterexample_point_eleven_secant` (paired
  with `maxOddPrimeDigit_eq_cantorDigit_one`) proves that for `m = oddPrimeRadix`,
  `π s = finRotate (oddPrimeRadix s)`, `S = Set.univ`, and `a s = maxOddPrimeDigit s`, no choice
  of `ℓ s ≠ a s` has discrete secant quotients converging to $1$.

## Source & Attribution

- **Title**: *On one type of ud-preserving mapping*
- **Author(s)**: Milan Pasteka
- **Copyright**: Copyright © 2026 Milan Pasteka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18121 (`arXiv:2603.18121v3`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2603_18121` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no extra axioms, and no
assumed open conjectures.

The formalization covers Sections 1–3 of Milan Paštéka's compiled LaTeX source
(`Buckudtiterationsnew.tex`, `arXiv:2603.18121v3`; compiled title *On one type of ud-preserving
mapping*), including Point 1 (`cantor_expansion_frequently_lt_pred_of_irrational`), Theorem 1
(with counterexample and carry-free / zero-tail carry-free repairs), Theorem 2
(`irrationalOrbitSet`, `iterate_udPermMap_eq_cantorSeriesSum_of_mem_irrationalOrbitSet`), Theorem 3,
Theorem 4, and the four mathematical discrepancies documented with genuine-carrier counterexamples
and sharp amended theorems in `## Formalization Notes`. In addition,
`iterate_udPermMap_eq_cantorSeriesSum` in `IterationsAndUD.lean` proves the coordinatewise iteration
identity on the strictly larger carry-free locus `IsOrbitCarryFree m π α` in $[0, 1)$, and
`countable_Icc_diff_irrationalOrbitSet` / `volume_Icc_diff_irrationalOrbitSet_eq_zero` show that
$[0, 1] \setminus \mathbb{I}$ is countable and Lebesgue-null.

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [`Papers.arxiv_2603_18121`](Papers/arxiv_2603_18121/) | Package modules | Standalone modules under `Papers.arxiv_2603_18121` |
| [`Mapping`](Papers/arxiv_2603_18121/Mapping.lean) | Section 1; Section 2 (Points 1, 3–8) | Buck measure density criteria, Cantor series uniqueness, irrational condition `(c)` unicity (`cantor_expansion_frequently_lt_pred_of_irrational`), `udPermMap`, cylinder oscillation, single-digit perturbations, cyclic CRT congruences |
| [`IterationsAndUD`](Papers/arxiv_2603_18121/IterationsAndUD.lean) | Section 2 (Theorems 1–2, Eq. (4), Points 9–10) | Carry-free locus (`IsOrbitCarryFree`), irrational orbit locus (`irrationalOrbitSet`), zero-tail carry-freeness (`IsZeroTailCarryFree`), iteration formulas, Buck equidistribution of orbits, Weyl u.d. preservation, prime-radix `finRotate` instantiation |
| [`MonotonicityAndDerivative`](Papers/arxiv_2603_18121/MonotonicityAndDerivative.lean) | Section 3 (Theorems 3–4, Eq. (11), Points 11–13) | Nowhere-monotonicity on positive-length subintervals, discrete digit secant quotients, integer derivative formula on `[0, 1]`, Darboux non-differentiability, and nowhere-differentiability criteria |
| [`ErrataCounterexamples`](Papers/arxiv_2603_18121/ErrataCounterexamples.lean) | Sections 2–3 discrepancies | Genuine-carrier counterexamples on `oddPrimeRadix` and `fifthPrimeRadix` for all four discrepancies in `## Formalization Notes` |

## Shared Upstream Foundations

General mathematical infrastructure is imported from `Mathlib`, `TauCeti`, and `PaperLib`:
- `Mathlib`: `finRotate` and `Equiv.Perm.cycleType` for standard cyclic shifts and full-length cyclic permutations.
- `PaperLib.NumberTheory.Equidistribution.BuckDensity`: Buck outer measure density
  `Nat.buckOuterDensity`, Buck measurable sets `Nat.IsBuckMeasurable`, and Buck equidistribution
  modulo one `Real.IsBuckEquidistributedModOne`.
- `PaperLib.NumberTheory.Equidistribution.CantorSeries`: Mixed-radix Cantor base products
  `Real.cantorBaseProd`, Cantor series sums `Real.cantorSeriesSum`, canonical digits
  `Real.cantorDigit`, cylinder intervals `Real.cantorCylinder`, and prefix equivalences
  `Real.cantorPrefixEquiv`.
- `PaperLib.NumberTheory.Equidistribution.Basic`,
  `PaperLib.NumberTheory.Equidistribution.IntervalDensity`, and
  `PaperLib.Probability.Exchangeability.AsymptoticDensity`: Weyl equidistribution modulo one and
  asymptotic natural density APIs.
