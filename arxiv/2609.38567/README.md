# On $c$-Polynomial Factorisations (`arXiv:2609.38567v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, corollaries, and remarks in
Harry Hylock, Matthew C. Lettington, and Karl Michael Schmidt, *"On c-polynomial factorisations"*,
`arXiv:2609.38567` (`arXiv:2609.38567v2`, staged TeX source `cPFJOF_arXiv.tex`).

## Formalization Notes

Source inspected: `cPFJOF_arXiv.tex` (`arXiv:2609.38567`,
`arXiv:2609.38567v2`).

### 1. Note

#### Section 2, Lemma 2 (`cPFJOF_arXiv.tex`, lines 276–280): positive exponent $a \ge 1$

- **Compiled source statement**:
  > *"Let $f, a$ be non-negative integers, $f > 1$. Then the polynomial $C_{\langle f \rangle}(x^a)$ is $c$-irreducible if and only if $f$ is prime."*
- **Note**: Because the statement allows $a \in \mathbb{N}_0$ ("non-negative integers"), it includes the boundary exponent $a = 0$. Evaluating $C_{\langle f \rangle}(x) = \sum_{j=0}^{f-1} x^j$ at $x^0 = 1$ gives the constant polynomial
  $$C_{\langle f \rangle}(x^0) = \sum_{j=0}^{f-1} 1 = f \in \mathbb{Z}[x].$$
  For every integer $f > 1$ — in particular for the prime $f = 2$ — the constant polynomial $f$ has constant coefficient $f \notin \{0, 1\}$, so it is not a $c$-polynomial (Definition 1, lines 129–137) and admits no factorisation into $c$-polynomials (Definition 2, lines 145–148). In the proof of Lemma 2 (lines 295–304), the step deducing $C_{\langle f \rangle} = C_{\tilde A} C_{\tilde B}$ from $C_{\langle f \rangle}(x^a) = C_{\tilde A}(x^a) C_{\tilde B}(x^a)$ implicitly uses injectivity of $P(x) \mapsto P(x^a)$, which holds if and only if $a \ge 1$. Note that in Section 2, Theorem 1 (line 211) and Lemma 1 (line 225), Lemma 2 is invoked only at positive exponents $a = F_l = \prod_{s=1}^{l-1} f_s \ge 1$, so all downstream results in the paper are unaffected.
- **Formalized repair and verified counterexample** (`Papers/arxiv_2609_38567/CIrreducibility.lean`, under standard Lean axioms):
  - Repaired equivalence for $a \ge 1$: `Papers.arxiv_2609_38567.isCIrreducible_consecCPoly_comp_X_pow_iff_of_one_lt` (`{f a : ℕ} (hf : 1 < f) (ha : 1 ≤ a)`) and `Papers.arxiv_2609_38567.isCIrreducible_consecCPoly_comp_X_pow_iff` (`{f a : ℕ} (ha : 1 ≤ a)`).
  - Verified counterexample at $a = 0$: `Papers.arxiv_2609_38567.lemma2_counterexample_at_zero` ($f = 2$ prime, $1 < 2$, yet $C_{\langle 2 \rangle}(x^0) = 2 \in \mathbb{Z}[x]$ is not $c$-irreducible), together with `Papers.arxiv_2609_38567.not_isCPoly_consecCPoly_comp_X_pow_zero` and `Papers.arxiv_2609_38567.not_exists_cPoly_prod_eq_consecCPoly_comp_X_pow_zero` for all $f > 1$.

### 2. Formalization Conventions and Minor Prose Notes

- **Positive-integer convention $\mathbb{N}$ vs. $\mathbb{N}_0$**: Throughout `cPFJOF_arXiv.tex`, the authors write $\mathbb{N} = \{1, 2, 3, \dots\}$ for positive integers and $\mathbb{N}_0 = \{0, 1, 2, \dots\}$ for non-negative integers (compare lines 136, 168, 278, 515, 1272, and 1399). Because Lean's `ℕ` includes `0`, hypotheses written $L, m \in \mathbb{N}$ in the source correspond to explicit positivity hypotheses `1 ≤ L` and `1 ≤ m` in Lean, avoiding truncated-subtraction artifacts in expressions such as $L - 1$ and $m - 1$.
- **Minor prose slips in Section 4**: In Theorem 4 (`cPFJOF_arXiv.tex`, line 1261), the prose reads *"arising from $m$"* immediately before displaying the formula for $\mathcal{N}^{\mathrm{max}}(n)$, and in Section 4, Corollary 3 (line 1332), the prose reads *"irrespective of the number of parts"* immediately before displaying $\tilde{\mathcal{N}}^{\boxtimes}(n) = \sum_{L=1}^{\Omega(n)} B_{L-1} \lvert c_L^{(-L)}(n) \rvert$ (matching *"irrespective of the order of parts"* in lines 1278, 1284, 1322, and 1327). Both displayed equations are unambiguous and hold as written (`card_maximalAllJOF` and `card_unlabeledSqfreeAllJOF`).

## Source & Attribution

- **Title**: *On c-polynomial factorisations*
- **Author(s)**: Harry Hylock, Matthew C. Lettington, Karl Michael Schmidt
- **Copyright**: Copyright © 2026 Harry Hylock, Matthew C. Lettington, Karl Michael Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38567 (`arXiv:2609.38567`, `arXiv:2609.38567v2`, `cPFJOF_arXiv.tex`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled statements in Sections 1–4 of `cPFJOF_arXiv.tex` — including cited algebraic and
combinatorial prerequisites such as Theorem 6.7 of Huxley–Lettington–Schmidt (2019), MacMahon's and
Lettington–Schmidt's divisor-function formulae, the Lettington–Schmidt path-profile formula, and the
negative-binomial Dirichlet series reconciliation — are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or
conditional hypotheses. One minor boundary refinement ($a \ge 1$ in Section 2, Lemma 2) is
recorded with a verified counterexample at $a = 0$ in `## Formalization Notes`.

## Module Structure

All paper declarations reside in `namespace Papers.arxiv_2609_38567` and are exported via
`Papers/arxiv_2609_38567.lean`:

- `Papers/arxiv_2609_38567/CPolynomial.lean`: Section 1 Definitions 1–2 ($c$-polynomials $C_A(x)$,
  consecutive $c$-polynomials $C_{\langle n \rangle}(x)$, $c$-factorisations, $c$-irreducibility),
  additive sum systems, pairwise factor distinctness, and the $m!$-to-$1$ ordered/unordered
  $c$-factorisation equivalence.
- `Papers/arxiv_2609_38567/CIrreducibility.lean`: Huxley–Lettington–Schmidt Euclidean single-step
  reduction, Section 2 Lemma 2 for $a \ge 1$ together with the $a = 0$ counterexample,
  Section 1 Remark 1 ($1 + x^2$ in $\mathbb{Z}[x]$ vs. $\mathbb{Z}_2[x]$), and Section 2 Remark 2
  (counterexamples at $n = 12$ and $n = 24$ to Carlitz–Moser Lemma 1).
- `Papers/arxiv_2609_38567/JointFactorization.lean`: Section 1 Definitions 3–4 (joint ordered
  factorisations of a tuple, $m$-part and total joint ordered factorisations arising from $n > 1$),
  length-stratified bijection with surjective path colorings and ordered factorisations, and
  part-unlabeled orbit quotients modulo `Equiv.Perm (Fin m)`.
- `Papers/arxiv_2609_38567/CarlitzMoser.lean`: Section 2 Lemma 1 and the
  sum-system bijection (Equation (1)), Theorem 1 (Carlitz–Moser structure
  theorem), JOF verification of Remark 2, Corollary 1, and Section 3 Theorem 3
  together with Remark 4(c) (Equation (8)).
- `Papers/arxiv_2609_38567/CFactorizationCount.lean`: Section 3 MacMahon formula, Definition 5 and
  Theorem 2 (precise chromatic polynomial of path graphs, Equation (2)), Remark 3,
  Remark 4(a) (Equation (6), reconciliation with $c_L^{(-L)}$), and
  Remark 4(b) (Equation (7), fixed-tuple joint ordered factorisation count).
- `Papers/arxiv_2609_38567/ConditionedFactorization.lean`: Section 4 Definition 6, Theorem 4, and
  Corollary 2 (maximal joint ordered factorisations); Definition 7, Theorem 5,
  and Corollary 3 (square-free joint ordered factorisations); and Theorem 6
  (fixed-tuple square-free joint ordered factorisation enumeration).

General reusable theory on path-graph chromatic/profile colorings and ordered factorisations /
associated Dirichlet divisor powers is formalized in `PaperLib/Combinatorics/SimpleGraph/`
(`PrecisePathColoring`, `PathProfileColoring`) and `PaperLib/NumberTheory/ArithmeticFunction/`
(`FixedLengthFactorization`, `NontrivialDivisor`, `AssociatedDivisorInversion`).

## Source Correspondence

| Source item (`cPFJOF_arXiv.tex`) | Lean declaration(s) (`Papers.arxiv_2609_38567`) |
|:--- |:--- |
| §1 Def. 1 ($C_A$, $c$-polynomial, $C_{\langle n \rangle}$) | `cPoly`, `IsCPoly`, `consecCPoly`, `X_sub_one_mul_consecCPoly`, `isRoot_consecCPoly_iff` |
| §1 Def. 2 ($c$-factorisation, $c$-irreducible) | `IsNontrivialCPoly`, `IsCFactorisation`, `IsIndexedCFactorisation`, `IsUnorderedCFactorisation`, `IsCIrreducible` |
| §1 Remark 1 ($1 + x^2$ in $\mathbb{Z}[x]$ vs. $\mathbb{Z}_2[x]$) | `isCIrreducible_one_add_X_sq_int`, `irreducible_one_add_X_sq_int`, `not_isCIrreducible_one_add_X_sq_zmod2`, `not_irreducible_one_add_X_sq_zmod2` |
| §1 Def. 3 (JOF of $(n_1, \dots, n_m)$) | `IsTupleJOF`, `IsIndexedTupleJOF`, `TupleJOF` |
| §1 Def. 4 ($m$-part and total JOF arising from $n$) | `IsMPartJOF`, `isMPartJOF_iff`, `MPartJOF`, `AllJOF`, `cardFactors_eq_sum_primeFactors` |
| §2 Thm. 1 | `carlitzMoserFactor`, `carlitzMoser_consecCPoly_eq_prod`, `isCIrreducible_carlitzMoserFactor`, `isCFactorisation_cIrreducible_consecCPoly_iff`, `isUnorderedCFactorisation_cIrreducible_consecCPoly_iff` |
| §2 Lem. 1 (Eq. (1)) | `jofFactor`, `jofSumSet`, `equivMPartJOFIndexedCFactorisation`, `equivTupleJOFSumSystem` |
| §2 Lem. 2 ($a \ge 1$) | `isCIrreducible_consecCPoly_iff`, `isCIrreducible_consecCPoly_comp_X_pow_iff_of_one_lt`, `isCIrreducible_consecCPoly_comp_X_pow_iff`, `lemma2_counterexample_at_zero` |
| §2 Remark 2 ($n = 12, 24$) | `carlitzMoser_lemma1_counterexample_twelve`, `carlitzMoser_counterexample_twentyFour`, `jofFactor_counterexample_twelve`, `jofFactor_counterexample_twentyFour` |
| §2 Cor. 1 | `equivPrimeOrderedFactorizationsUnorderedCIrreducible`, `card_unorderedCIrreducibleCFactorisation_consecCPoly` |
| §3 Def. 5, Thm. 2 (Eq. (2)), Remark 3 | `SimpleGraph.precisePathChromaticCount`, `precisePathChromaticCount_eq_factorial_mul_stirlingSecond`, `precisePathChromaticCount_eq_zero_of_lt`, `precisePathChromaticCount_one_left`, `card_unlabeledPreciseColoring_pathGraph` |
| §3 Thm. 3 (Eq. (5)) | `card_unorderedCFactorisation_eq_sum`, `card_unorderedCFactorisation_consecCPoly` |
| §3 Remark 4(a)–(c) (Eqs. (6)–(8)) | `card_mPartJOF`, `cast_card_mPartJOF_eq_sum_assocDivisorNeg`, `cast_card_tupleJOF_eq_tsum`, `sum_range_nontrivialDivisor_eq_card_two_unorderedCFactorisation_add_one`, `card_two_unorderedCFactorisation_six` |
| §4 Def. 6, Thm. 4, Cor. 2 (maximal JOFs) | `IsMaximalMPartJOF`, `MaximalMPartJOF`, `MaximalAllJOF`, `UnlabeledMaximalMPartJOF`, `UnlabeledMaximalAllJOF`, `card_maximalMPartJOF`, `card_maximalAllJOF`, `card_unlabeledMaximalMPartJOF`, `card_unlabeledMaximalAllJOF` |
| §4 Def. 7, Thm. 5, Cor. 3 | `IsSqfreeMPartJOF`, `SqfreeMPartJOF`, `SqfreeAllJOF`, `UnlabeledSqfreeMPartJOF`, `UnlabeledSqfreeAllJOF`, `card_sqfreeMPartJOF`, `card_sqfreeAllJOF`, `card_unlabeledSqfreeMPartJOF`, `card_unlabeledSqfreeAllJOF` |
| §4 Thm. 6 (fixed-tuple square-free JOF count) | `SqfreeTupleJOF`, `summable_sqfreeTupleJOF_term`, `cast_card_sqfreeTupleJOF_eq_tsum`, `cast_card_sqfreeTupleJOF_eq_sum_piFinset` |
