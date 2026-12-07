# Formalization of *Properties of two Chebyshev-like polynomial sequences* (`arXiv:2607.16940v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical preprint *Properties of two Chebyshev-like polynomial sequences* by Karl Dilcher, Seon-Hong Kim, and Kenneth B. Stolarsky (`arXiv:2607.16940v1`). All paper declarations live inside `namespace Papers.arxiv_2607_16940`.

## Source & Attribution

- **Title**: *Properties of two Chebyshev-like polynomial sequences*
- **Authors**: Karl Dilcher, Seon-Hong Kim, and Kenneth B. Stolarsky
- **Source**: https://arxiv.org/abs/2607.16940v1 (`arXiv:2607.16940v1`, e-print `chebyshev-like8.tex`, 2026)
- **Copyright**: Copyright © 2026 Karl Dilcher, Seon-Hong Kim, and Kenneth B. Stolarsky, retained under the Creative Commons Attribution 4.0 International License.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Consistent with Section 5 of CC BY 4.0, the source work and this adapted formalization are provided "as-is" and "as-available", without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2607_16940.lean` and `Papers/arxiv_2607_16940/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint `arXiv:2607.16940v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement, sponsorship, or approval by Karl Dilcher, Seon-Hong Kim, Kenneth B. Stolarsky, or any institution affiliated with the original authors.

## Mathematical Scope & Verification Status

All definitions, explicit tables (Tables 1–3), lemmas, propositions, theorems, corollaries, and formalizable remarks across Sections 1–7 of `arXiv:2607.16940v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external `megatheorem` axioms, open conjectures, or conditional assumptions are used; the computer-algebra partial-fraction identity in Section 2 and the Wilf–Zeilberger / symbolic summation identities in Section 6 (Lemma 6.6 and equation (6.28)) are proved algebraically from first principles.

## Formalization Notes

1. **Analytic square-root domains and division guards**: Rational and square-root identities involving denominators such as `z`, `z - 1`, `z + 1`, `z^2 - 1`, `x`, or `√(1 - z^2)` carry explicit non-vanishing hypotheses over general fields or `ℂ` (`z ≠ 0`, `z ≠ ±1`, `x ≠ 0`, `x^2 ≠ 1`) and principal-branch positivity bounds over `ℝ` (`|z| < 1` or `1 < |x|` / `1 ≤ |x|`), alongside unconditional division-free polynomial formulations over arbitrary commutative rings `R` via even reciprocal homogenization (`Polynomial.evenRecipLift`).
2. **Integer-indexed Chebyshev polynomial at `n = 0` in Proposition 3.4**: In equation (3.14), the term `U_{2n-1}(x)` at `n = 0` denotes `U_{-1}(x) = 0`, modeled directly via Mathlib's integer-indexed `Polynomial.Chebyshev.U K (2 * (n : ℤ) - 1)`.
3. **Negative exponents at boundary indices in Section 5**: In Proposition 5.3 (`Res(p_n, q_n)`, equation (5.11)) at `n = 0` and Proposition 5.4 (`Disc(p_n)`, equation (5.19)) at `n = 1`, the exponents `2n - 2 = -2` and `2n - 3 = -1` are negative (`Res(p_0, q_0) = 1`, `Disc(p_1) = -32`). Both formulas are formalized at full `n ≥ 0` (respectively `n ≥ 1`) generality over characteristic-zero fields (`ℚ`, `ℂ`) using integer powers (`zpow`), together with exact `ℤ` formulations for `n ≥ 1` (and `n ≥ 2` / cleared `(n + 1) * Disc(p_n)` for `n ≥ 1`).
4. **Reversed Eisenstein convention in Section 6**: In Theorem 6.7, the paper calls `f_{p-2}(x)` "$p$-Eisenstein" when `p` divides every positive-degree coefficient, `p ∤ f_{p-2}(0)`, and `p^2 ∤ lc(f_{p-2})` (i.e., `f_{p-2}` is reversed Eisenstein at `(p)`, equivalent to `f_{p-2}.reverse` satisfying `Polynomial.IsEisensteinAt`), formalized via `Polynomial.IsReversedEisensteinAt`.

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Key Contents |
|:--- |:--- |:--- |
| Sections 1 & 2 | `Papers/arxiv_2607_16940/Basic.lean` | Generating series `F(z, t)` and `F(-z, t)` (`fGenSeries`, `fGenSeriesNeg`), Chebyshev `U_n` Cauchy-product identities, `p_n(z)` (`pPoly`), Table 1 (`0 ≤ n ≤ 5`), reciprocity and evaluations at `±1`, recurrences (Proposition 2.1), closed rational and partial-fraction formulas (Proposition 2.2), explicit binomial coefficients (Proposition 2.3), quadratic identity and Turán's inequality (Proposition 2.4). |
| Section 3 | `Papers/arxiv_2607_16940/Chebyshev.lean` | Homogenized and factored `U_k` sum for `p_n(z)` (Proposition 3.1), recurrence and closed relations with `U_{2n+3}` (Proposition 3.2), symmetric decompositions `p_n(z) ± p_n(-z)` (Lemma 3.3), Chebyshev representations in `T_{2n+2}`, `U_{2n+1}`, and `U_{2n-1}` (Proposition 3.4), and Fibonacci/Lucas evaluations at `z = ±√5` (Corollary 3.5). |
| Section 4 | `Papers/arxiv_2607_16940/Companion.lean` | Companion sequence `q_n(z)` (`qPoly`), Table 2 (`0 ≤ n ≤ 5`), rational generating functions, linear identities with `p_n(z)` (Proposition 4.1), degree, reciprocity, and evaluations at `-1, 0, 1` (Corollary 4.2), linear recurrences, and explicit binomial coefficients (Proposition 4.3). |
| Section 5 | `Papers/arxiv_2607_16940/Resultants.lean` | Euclidean resultant reduction (Lemma 5.1), `Res(p_n, p_{n+1})` (Proposition 5.2), `Res(p_n, q_{n+1})` and `Res(p_n, q_n)` (Proposition 5.3), derivative formula for `p_n'(z)` (Lemma 5.5), root-derivative product identities, and `Disc(p_n)` (Proposition 5.4). |
| Section 6 | `Papers/arxiv_2607_16940/Irreducibility.lean` | Joukowsky image polynomials `f_n(x)` and Chebyshev `T_k(x/2)` expansion (Lemma 6.2), Cafure–Cesaratto irreducibility criterion (Theorem 6.3), integer content of `p_n`, `p_{n-1}`, and `q_n` via Lucas's congruence (Lemma 6.4 and Remark), explicit odd-index image polynomials `f_{2m+1}(x)` (`fPoly`) and Table 3 (Lemma 6.5), alternating binomial sum identities (Lemma 6.6 and equation (6.28)), reversed `p`-Eisenstein property of `f_{p-2}(x)` (Theorem 6.7), and irreducibility of `p_{p-2}(x)` over `ℚ` for odd primes `p` (Theorem 6.1). |
| Section 7 | `Papers/arxiv_2607_16940/Factorization.lean` | Even and odd parts `p_n^e`, `p_n^o`, `q_n^e`, `q_n^o` (`pPolyEven`, `pPolyOdd`, `qPolyEven`, `qPolyOdd`), `q_{n+1}^o(z) = 2 z p_n^e(z)` (Lemma 7.1), Chebyshev `T_{n+1}`–`U_n` factorization of `p_n^e(z)` (Proposition 7.2), and canonical factorization `p_n^e(z) = r_n(z) s_n(z)` into even integer polynomials of degrees `(n, n)` for even `n` and `(n + 1, n - 1)` for odd `n` (Corollary 7.3). |
| Umbrella | `Papers/arxiv_2607_16940.lean` | Public re-export of all six section modules. |
