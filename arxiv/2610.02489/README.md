# Pattern Restricted Parking Functions with Limited Preferences (`arXiv:2610.02489`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kassie Archer and Robert P. Laudone, *Pattern restricted parking functions
with limited preferences* (`arXiv:2610.02489`).

## Formalization Notes

### Statement Notes (`arXiv:2610.02489`)

Formalization notes for Kassie Archer and Robert P. Laudone, *Pattern restricted parking functions
with limited preferences* (`arXiv:2610.02489`, source file
`Pattern-restricted-parking-functions.tex`).

### 1. Theorem 7.3 (`Pattern-restricted-parking-functions.tex:467-471`)

### Compiled statement

For $n \ge 1$ and $\ell \ge 1$, the paper states:

$$p_n(1^{\ell+1}, 221, 112) = n! + \sum_{j=2}^{\ell} \binom{n}{j}(n - j + 1)! = n!\left(1 + \sum_{j=2}^{\ell} \frac{n - j + 1}{j!}\right).$$

### Discrepancy when $\ell > n + 1$

- **First equality (unconditionally valid)**: The integer identity
  $$p_n(1^{\ell+1}, 221, 112) = n! + \sum_{j=2}^{\ell} \binom{n}{j}(n - j + 1)!$$
  holds for all $n \ge 1$ and $\ell \ge 1$, because $\binom{n}{j} = 0$ whenever $j > n$. This is
  proved unconditionally in Lean as `Papers.arxiv_2610_02489.avoidingCount_patOnes_221_112_eq`.
- **Second equality (fails for $\ell > n + 1$)**: Over $\mathbb{Q}$, the algebraic identity
  $\binom{n}{j}(n - j + 1)! = n! \cdot \frac{n - j + 1}{j!}$ holds for $0 \le j \le n + 1$
  (at $j = n + 1$, both sides equal $0$), but fails for every $j \ge n + 2$, where
  $\binom{n}{j}(n - j + 1)! = 0$ while $n! \cdot \frac{n - j + 1}{j!} < 0$. Consequently, the
  literal second equality fails whenever $\ell \ge n + 2$. For example, at $n = 1$ and $\ell = 3$,
  the left-hand side equals $p_1(1111, 221, 112) = 1$, whereas the right-hand side equals
  $1!\left(1 + \frac{1 - 2 + 1}{2!} + \frac{1 - 3 + 1}{3!}\right) = 1 - \frac{1}{6} = \frac{5}{6}$.

### Formalized disproof and adjusted formulations (`Papers/arxiv_2610_02489/AdditionalResults.lean`)

All results below are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Counterexample and formalization**: `Papers.arxiv_2610_02489.thm221_112_1k_second_equality_false` disproves the
  unguarded universal claim over `ℚ` for all $n \ge 1, \ell \ge 1$ using the counterexample
  $n = 1, \ell = 3$ ($1 \neq 5/6$).
- **Adjusted formulation (iff bound)**: `Papers.arxiv_2610_02489.avoidingCount_patOnes_221_112_eq_rat_of_le`
  proves the rational second equality for all $n \ge 1$ and $1 \le \ell \le n + 1$, and
  `Papers.arxiv_2610_02489.avoidingCount_patOnes_221_112_eq_rat_iff` proves that for $n \ge 1$
  and $\ell \ge 1$, the second equality holds if and only if $\ell \le n + 1$.
- **Truncated repair**: `Papers.arxiv_2610_02489.avoidingCount_patOnes_221_112_eq_rat_min` proves
  the corrected rational formula summed over $2 \le j \le \min(\ell, n + 1)$ for all $n \ge 1$ and
  $\ell \ge 1$.
- **Intended-domain non-vacuity and Corollary 7.4**: The amended condition
  $1 \le \ell \le n + 1$ holds throughout the paper's primary $\ell = 2$ setting ($2 \le n + 1$ for
  every $n \ge 1$), and Corollary 7.4 (`Pattern-restricted-parking-functions.tex:481-484`)
  is proved in `Papers.arxiv_2610_02489.avoidingCount_111_221_112_eq`,
  `Papers.arxiv_2610_02489.two_mul_avoidingCount_111_221_112`, and
  `Papers.arxiv_2610_02489.avoidingCount_111_221_112_eq_rat`.

## Source & Attribution

- **Title**: *Pattern restricted parking functions with limited preferences*
- **Author(s)**: Kassie Archer, Robert P. Laudone
- **Copyright**: Copyright © 2026 Kassie Archer, Robert P. Laudone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02489 (`arXiv:2610.02489v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, construction, proposition, theorem, corollary, and concrete example
  in `Pattern-restricted-parking-functions.tex` is formalized in
  `namespace Papers.arxiv_2610_02489`.
- **Statement Discrepancy (`## Formalization Notes`)**: Theorem 7.3 states an
  equality $p_n(1^{\ell+1}, 221, 112) = n! + \sum_{j=2}^\ell \binom{n}{j}(n-j+1)! =
  n!(1 + \sum_{j=2}^\ell \frac{n-j+1}{j!})$ for all $n \ge 1, \ell \ge 1$. While the first equality
  holds unconditionally (`avoidingCount_patOnes_221_112_eq`), the rational second equality fails
  when $\ell > n + 1$ (disproved at $n = 1, \ell = 3$, $1 \neq 5/6$, in
  `thm221_112_1k_second_equality_false`). The formalization provides exact repairs for
  $1 \le \ell \le n + 1$ (`avoidingCount_patOnes_221_112_eq_rat_of_le`,
  `avoidingCount_patOnes_221_112_eq_rat_iff`) and truncated upper limit $\min(\ell, n + 1)$
  (`avoidingCount_patOnes_221_112_eq_rat_min`), together with Corollary 7.4 ($\ell = 2$). See
  [Formalization Notes](#formalization-notes).

## Canonical Shared Carriers

The formalization states theorems directly on shared library types rather than local duplicates:

- Parking functions and occupation counts: `Combinatorics.IsParkingFunction`,
  `Combinatorics.parkingFunctions`, `Combinatorics.occupationCount`, `Combinatorics.IsParkingCount`,
  `Combinatorics.card_filter_occupationCount_eq`
- Classical pattern containment: `IsOrderIsomorphic`
- Trees, Dyck paths, Motzkin paths, ordered trees: `SimpleGraph.IsTree`,
  `SimpleGraph.IsTree.childrenFinset`, `DyckWord`, `Combinatorics.MotzkinPath`, `Nat.motzkin`,
  `PowerSeries.motzkinSeries`, `OrderedTree`
- Generating series & Lagrange inversion: `PowerSeries.egf`, `Combinatorics.ogf`,
  `PowerSeries.lagrangeSeries`, `PowerSeries.posSqrt`
- Matchings & Stirling numbers: `TauCeti.PerfectMatching`, `TauCeti.PlanarMatching`,
  `Equiv.Perm.IsNoncrossingMatching`, `TauCeti.PlanarMatching.card_planarMatching`, `catalan`,
  `Nat.stirlingFirst`

## Module & Theorem Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_02489.lean` | Umbrella | Exports all 14 modules below |
| `Defs.lean` | §2, §3 defs | `ContainsWord`, `AvoidsList`, `avoidingParkingFunctions`, `avoidingCount`, `HasLimitedPreferences`, `hasLimitedPreferences_iff_avoidsList_replicate`, `avoidingCount_reverse_set`, `maxEntry`, `mexPref`, `uRuns`, `dyckRunCount`, `dyckDoubleCount`, background witnesses (`34152`, `33122`, `454122862`, `UUUDUDDUUUDUUDDDDDUDUD`) |
| `TreeBijection.lean` | §3 Prop. 3.1 | `RootedLabeledTree`, `BoundedChildrenTree`, `parkingEquivRootedTree`, `limitedParkingEquivTree`, `card_limitedParking_eq_card_trees` |
| `DyckMotzkin.lean` | §3 Rem. 3.6 | `weaklyIncreasingParkingEquivDyckWord`, `limitedWeaklyIncreasingEquivDyckWord`, `avoidingCount_patOnes_eq_sum`, `motzkinEquivDyckWordNoTripleU`, `dyckDoubleCount_eq_choose_mul_catalan`, `orderedTreeEquivDyckWord`, `boundedOrderedTreeEquivDyckWord` |
| `LimitedGeneratingSeries.lean` | §3 Thms 3.2, 3.3, Cor. 3.5 | `dyckRunGF_eq`, `egf_avoidingCount_patOnes_eq_map_dyckRunGF`, `avoidingCount_patOnes_eq_lagrange_sum`, `two_mul_C_X_mul_X_sq_mul_dyckDoubleGF_eq`, `X_sq_mul_egf_avoidingCount_pat111_eq`, `egf_avoidingCount_pat111_laurent_eq`, `map_eval_one_dyckRunGF_eq_ogf_orderedTree` |
| `PatternInsertion.lean` | §4 helpers | `insertAt`, `twoInsert`, `skipTwo`, `card_bij_insertAt`, `card_bij_twoInsert`, `card_swapVal_up_eq` |
| `SinglePattern.lean` | §4 Thm 4.1 | `count212Max`, `count212Max_rec`, `count212Max_diag`, `avoidingCount_pat212_eq_pat122`, `avoidingCount_pat212_eq_pat221` |
| `SinglePatternMex.lean` | §4 Thm 4.2 | `count121Mex`, `count121Mex_one`, `count121Mex_rec_nat`, `count121Mex_rec_int`, `avoidingCount_pat121_eq_pat112`, `avoidingCount_pat121_eq_pat211` |
| `DoublePatternSimple.lean` | §5 Thms 5.1, 5.2, 5.4 | `pMex_rec`, `avoidingCount_112_211_eq_112_121`, `pMax_rec`, `avoidingCount_122_221_eq_212_221`, `two_mul_avoidingCount_211_122`, `avoidingCount_211_122_eq_rat` |
| `DoublePatternContiguous.lean` | §5 Thm 5.3 | `avoidingCount_121_212_eq_sum` |
| `DoublePatternAdmissible.lean` | §5 Thm 5.5 setup | `IsAdmissiblePos`, `admissiblePosCount`, `pAdm`, `card_singleMax_pAdm`, witnesses `witness_3311_admissible`, `witness_3123_avoids` |
| `DoublePatternAdmissibleRec.lean` | §5 Thm 5.5 | `card_doubleMax_pAdm`, `pAdm_rec`, `pAdm_diag`, `avoidingCount_112_122_eq_112_212`, `avoidingCount_112_212_eq_121_122`, `avoidingCount_112_122_eq_121_122` |
| `RepeatedPatterns.lean` | §6 Thm 6.1 | `twoRegularWords`, `avoidingTwoRegularWords`, `multiPermAvoidingCount`, `twoRegularMatching`, `twoRegularWordsEquivMatchingPerm`, `avoidingCount_111_repeated_eq_sum` |
| `RepeatedPatternCounts.lean` | §6 Table 1, Thms 6.2–6.4 | `multiPermAvoidingCount_1212_2121`, `avoidingCount_111_1212_2121`, `nonnestingMatchingEquivDyckWord`, `multiPermAvoidingCount_1221_2112`, `avoidingCount_111_1221_2112`, `avoidingCount_111_1122_2211`, `avoidingCount_111_all_crossing_nesting` |
| `AdditionalResults.lean` | §7 Thms 7.1, 7.3, Ex. 7.2, Cor. 7.4 | `avoidingCount_111_112_211_1221_eq_stirlingFirst`, `witness_125374891`, `avoidingCount_patOnes_221_112_eq`, `thm221_112_1k_second_equality_false`, `avoidingCount_patOnes_221_112_eq_rat_iff`, `avoidingCount_patOnes_221_112_eq_rat_min`, `two_mul_avoidingCount_111_221_112` |
