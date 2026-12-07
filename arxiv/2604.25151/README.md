# Zero Coefficients of Rational Power Series and Rational Lambert Series

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Igor Rivin, *Zero coefficients of rational power series and
rational Lambert series* (arXiv metadata title: *Linear recurrences and rational Lambert series*,
`arXiv:2604.25151v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no external axioms or `sorry`.

## Scope and Mathematical Summary

Every compiled definition, lemma, proposition, theorem, corollary, remark refinement, and example
in `lambert_recurrence_paper_with_sml_prime_update.tex` is
formalized inside `namespace Papers.arxiv_2604_25151` on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`LinearRecurrence`, `LinearRecurrence.IsCFinite`,
`LinearRecurrence.IsSkolemZeroSet`, `LinearRecurrence.IsNondegenerate`, `PowerSeries`,
`LaurentSeries`, `RatFunc`, `lambertSeries`, `PowerSeries.properPart`,
`Localization.Away`, `Algebra.FiniteType`, and `Nat.fib`):

1. **Eventual linear recurrences & Skolem–Mahler–Lech (Section 2)**: equivalence between
   rationality of `∑_{n ≥ 0} u_n z^n` and eventual constant-coefficient linear recurrence with
   nonzero trailing coefficient, backward-solving decompositions `u = v + f`
   (Lemma 2.1), the Skolem–Mahler–Lech structure and eventual periodicity
   of zero sets of rational power series (Theorem 2.2), and finiteness of zero sets
   for nonzero solutions of nondegenerate recurrences (Remark 2.3).
2. **Prime-index vanishing & dominant-pole obstructions (Section 3)**: decomposition of rational
   power series vanishing at all sufficiently large prime indices into a polynomial plus a finite
   sum of rational functions in proper powers `z^{d_j}` (`d_j > 1`, Proposition 3.1),
   refutation of the single-exponent form via `z^4 / (1 - z^2) + z^9 / (1 - z^3)`
   (Example 3.2), dominant-pole root-of-unity pairing under infinitely many zero
   coefficients (Proposition 3.3, with the polynomial boundary condition and
   counterexample `F(z) = 1 + z` documented in `## Formalization Notes`), and coexisting
   irrationally related and root-of-unity-related dominant poles (Example 3.4).
3. **Finite specialization & periodicity over finite fields (Section 4)**: reduction of
   localizations `A[s⁻¹]` of finitely generated `ℤ`-domains to finite fields
   (Lemma 4.1), pure periodicity of recurrences with nonzero trailing
   coefficient over finite fields, and eventual periodicity of arbitrary eventual recurrences over
   finite fields (Lemma 4.2).
4. **Lambert-series rigidity (Sections 1 & 5)**: arithmetic rigidity proving that if `γ` and its
   divisor-sum sequence `b_n = ∑_{d ∣ n} γ_d` are both eventually linearly recurrent, then `γ` is
   finitely supported (Theorem 1.1), together with the generating-function
   characterization for `Γ_γ(z)` and `L_γ(z)` (Corollary 1.2).
5. **Further corollaries & examples (Section 6)**: prime and prime-square coefficient vanishing via
   the prime-support decomposition (Proposition 6.1), the formal operator
   `(T_γ G)(z) = ∑_{n ≥ 1} γ_n G(z^n)` and its rigidity on `z / (1 - z)` and on rational functions
   with poles at roots of unity (Corollary 6.3), vanishing of periodic sequences with
   rational Lambert series, and irrationality of the Fibonacci Lambert series.

## Module Structure

* [`Papers/arxiv-2604.25151.lean`](Papers/arxiv_2604_25151/): umbrella module exporting all
  submodules.
* [`Papers/arxiv-2604.25151/LinearRecurrence.lean`](Papers/arxiv_2604_25151/LinearRecurrence.lean): eventual linear
  recurrences, reversed-index equivalences, C-finite bridge, closure properties, and
  backward-solving decompositions `u = v + f`.
* [`Papers/arxiv-2604.25151/RationalSeries.lean`](Papers/arxiv_2604_25151/RationalSeries.lean): rational formal power
  series, regularity at `0`, `toPowerSeriesAtZero`, proper-power substitution `substXPow`,
  Lemma 2.1, Theorem 2.2, and Remark 2.3.
* [`Papers/arxiv-2604.25151/PrimeSupport.lean`](Papers/arxiv_2604_25151/PrimeSupport.lean): Proposition 3.1
  (prime-index vanishing proper-power decomposition) and Example 3.2.
* [`Papers/arxiv-2604.25151/DominantPoles.lean`](Papers/arxiv_2604_25151/DominantPoles.lean): finite poles,
  minimum-modulus poles, Proposition 3.3 (dominant-pole root-of-unity pairing, sharp
  non-polynomial characterization, and polynomial witness `1 + X`), and Example 3.4.
* [`Papers/arxiv-2604.25151/FiniteSpecialization.lean`](Papers/arxiv_2604_25151/FiniteSpecialization.lean): Lemma 4.1
  (finite-field specialization of `Localization.Away s`) and Lemma 4.2 (periodicity and eventual
  periodicity over finite fields).
* [`Papers/arxiv-2604.25151/LambertRigidity.lean`](Papers/arxiv_2604_25151/LambertRigidity.lean): prime-square divisor-sum
  identity, Theorem 1.1, Corollary 1.2, and positive/negative witnesses.
* [`Papers/arxiv-2604.25151/Corollaries.lean`](Papers/arxiv_2604_25151/Corollaries.lean): Proposition 6.1, formal
  operator `T_γ` and Corollary 6.3, periodic coefficients corollary, and Fibonacci Lambert-series
  corollary.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_25151'
lake exe axioms --module 'Papers.arxiv_2604_25151'
```

## Formalization Notes

Source file: `lambert_recurrence_paper_with_sml_prime_update.tex`
(Igor Rivin, *Zero coefficients of rational power series and rational Lambert series*,
`arXiv:2604.25151v1`).

### 1. Polynomial boundary case in Proposition 3.3

- **Location**: Section 3, Proposition 3.3 (lines 230–236 of
  `lambert_recurrence_paper_with_sml_prime_update.tex`).
- **Statement in source**: Let $F(z) = \sum_{n \ge 0} a_n z^n \in \mathbb{C}(z)$ and suppose that
  $a_n = 0$ for infinitely many $n$. Then among the poles of $F$ having minimum modulus, at least
  two have quotient a root of unity.
- **Note**: As stated, the proposition does not exclude polynomials $F \in \mathbb{C}[z]$.
  Any polynomial $F(z) = \sum_{n=0}^d a_n z^n$ satisfies $a_n = 0$ for all $n > d$ (hence for
  infinitely many $n$), yet has no finite poles in $\mathbb{C}$. In the source proof, the
  exponential-polynomial expansion $a_n = \sum_{i=1}^s P_i(n) \lambda_i^n$ has $s = 0$ after
  discarding finitely many initial terms, so $\rho := \max_i |\lambda_i|$ is taken over the empty
  set and no pair of minimum-modulus poles exists.
- **Counterexample**: For $F(z) = 1 + z$, we have $a_n = 0$ for every $n \ge 2$ while the finite
  pole set of $F$ is empty. Formalized in
  `Papers.arxiv_2604_25151.not_exists_minModulusPole_isOfFinOrder_one_add_X`
  ([`DominantPoles.lean`](Papers/arxiv_2604_25151/DominantPoles.lean)).
- **Formalization**:
  - **Unconditional universal form**: every minimum-modulus pole $p_1$ of $F$ admits a distinct
    minimum-modulus pole $p_2$ of $F$ such that $p_1 / p_2$ is a root of unity
    (`Papers.arxiv_2604_25151.exists_isMinModulusPole_ne_and_isOfFinOrder`, and more generally
    for every finite pole in
    `Papers.arxiv_2604_25151.exists_mem_poleSet_ne_and_norm_eq_and_isOfFinOrder`).
  - **Sharp existential form**: assuming additionally that $F$ is not a polynomial (equivalently,
    that $a_n \ne 0$ for infinitely many $n$, or that $F$ has at least one finite pole), $F$ has at
    least two distinct minimum-modulus poles whose quotient is a root of unity
    (`Papers.arxiv_2604_25151.exists_ne_isMinModulusPole_and_isOfFinOrder_of_forall_algebraMap_ne`,
    `Papers.arxiv_2604_25151.exists_ne_isMinModulusPole_and_isOfFinOrder_of_infinite_ne_zero`,
    and the exact equivalence
    `Papers.arxiv_2604_25151.exists_ne_isMinModulusPole_and_isOfFinOrder_iff`).

## Source & Attribution

- **Title**: *Zero coefficients of rational power series and rational Lambert series* (arXiv metadata title: *Linear recurrences and rational Lambert series*)
- **Author(s)**: Igor Rivin
- **Copyright**: Copyright © 2026 Igor Rivin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25151v1 (`arXiv:2604.25151v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
