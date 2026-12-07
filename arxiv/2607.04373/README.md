# A Sharp Lower Bound for Some Reciprocal Rado Numbers (`arXiv:2607.04373v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the reciprocal Rado lower bounds and exact 2-color families from Collier
Gaiser and Mojtaba Ramezanpour, *"A sharp lower bound for some reciprocal Rado numbers"*
(`arXiv:2607.04373v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *A sharp lower bound for some reciprocal Rado numbers*
- **Author(s)**: Collier Gaiser, Mojtaba Ramezanpour
- **Copyright**: Copyright © 2026 Collier Gaiser, Mojtaba Ramezanpour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04373 (`arXiv:2607.04373v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal proofs in `Papers/arxiv_2607_04373/` and the supporting library modules in
`PaperLib/Combinatorics/Ramsey/` rely solely on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms, no megatheorems, and no conditional
hypotheses. Specifically:

- **Proved main results**:
  - Discrete spacing lemma (`Lemma:Elementary`), sharp pairwise minimum gap $1 / ((n - 1)n)$ in
    $U(n)$, and nonemptiness of the $k$-term positive gap set when $k < n$
    (`Problem:UnitFractionDistance`).
  - General $r$-color lower bounds `f_r(2) ≥ 4^r / 2` ($r \ge 1$) and `f_r(k) ≥ (2^r - 1) k^r`
    ($k \ge 3$, $r \ge 1$) (`Theorem:Main`).
  - Odd-prime-power 2-color lower bound `f_2(k) ≥ 3k^2 + 1` whenever $k = p^m$ for an odd prime
    $p$ and $m \ge 1$ (`Theorem:2-ColorPrimePowers`), together with the extended 2-coloring
    constructions certifying `f_2(3) ≥ 35` and `f_2(5) ≥ 77` and the 2-coloring counterexample on
    the divisors of $48$ for $k = 4$.
  - Exact evaluation `f_2(3 * 2^m) = 3 * (3 * 2^m)^2` for all $m \ge 1$—including a complete,
    analytic, unconditional proof of the base case `f_2(6) = 108` without external SAT
    certificates—and the combined 2-color dichotomy (`Theorem:2-ColoringsCombined`).
  - General-coefficient 2-color lower bounds `f(a_1, a_2) ≥ 2 min(a_1, a_2) (a_1 + a_2)^2` and
    `f(a_1, ..., a_k) ≥ (2 min_i a_i + 1) (∑_i a_i)^2` for $k \ge 3$ (`Theorem:General2-Coloring`).
- **Outside the proved scope** (unproved computational claims and open questions in the preprint):
  - Empirical SAT solver evaluations in Tables 1–3 ($f_2(k)$ for $k \le 25$ and $f_3(k)$ for
    $k \le 5$). Note that the base value $f_2(6) = 108$ used in the inductive proof of
    `Theorem:2-ColoringsCombined` is proved unconditionally in Lean rather than quoted from Table 1.
  - Open Conjecture 1.3 ($f_2(k) = 3k^2$ for all non-odd-prime-power $k \ge 4$) and open
    Problems 5.1–5.4 (beyond nonemptiness of `posUnitFractionGapSet` and the exact pairwise gap
    formula in `min_unitFractionSet_dist`).

## Module Map

### Supporting Library Modules (`PaperLib/Combinatorics/Ramsey/`)

- [`PaperLib/Combinatorics/Ramsey/LinearRado.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Ramsey/LinearRado.lean):
  canonical definitions of `Nat.HasMonoWeightedLinearSol`, `Nat.IsWeightedLinearRadoRamsey`,
  `Nat.weightedLinearRado₂`, `Nat.HasMonoLinearSol`, `Nat.IsLinearRadoRamsey`, and `Nat.linearRado`,
  unconditional finiteness of $R_r(k)$ (via Brauer's theorem) and $R(a_1, \dots, a_k)$ (via Bézout
  lattice descent), Znám's lower bound, Schur's bound, and $R_2(2) = 5$.
- [`PaperLib/Combinatorics/Ramsey/ReciprocalRado.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Ramsey/ReciprocalRado.lean):
  canonical definitions of `Nat.IsWeightedRecipSol`, `Nat.IsUnitFractionSol`,
  `Nat.HasMonoUnitFractionSol`, `Nat.IsRecipRadoRamsey`, `Nat.recipRado`,
  `Nat.HasMonoWeightedRecipSol`, `Nat.IsWeightedRecipRadoRamsey`, and `Nat.weightedRecipRado₂`,
  Brown–Rödl LCM duality, unconditional finiteness, and baseline bounds.

### Paper Modules (`Papers/arxiv_2607_04373/`)

- [`Papers/arxiv_2607_04373.lean`](Papers/arxiv_2607_04373/): public umbrella module re-exporting
  all five formalization leaves.
- [`Papers/arxiv_2607_04373/SpacingAndTwoTerm.lean`](Papers/arxiv_2607_04373/SpacingAndTwoTerm.lean): discrete spacing
  lemma (`sub_inv_le_inv_sub_inv`), `unitFractionSet`, `min_unitFractionSet_dist`,
  `posUnitFractionGapSet_nonempty`, and `four_pow_div_two_le_recipRado_two`.
- [`Papers/arxiv_2607_04373/GeneralLowerBound.lean`](Papers/arxiv_2607_04373/GeneralLowerBound.lean): nested interval
  coloring `recipRadoColoring`, `two_pow_sub_one_mul_pow_le_recipRado`, and combined theorem
  `recipRado_main_lower_bounds`.
- [`Papers/arxiv_2607_04373/TwoColorPrimePowers.lean`](Papers/arxiv_2607_04373/TwoColorPrimePowers.lean): `IsOddPrimePower`,
  `three_mul_sq_add_one_le_recipRado_two_of_isOddPrimePower`, extended witnesses `remark32ColoringK3`
  and `remark32ColoringK5`, and divisor-set counterexample `divisors48Coloring`.
- [`Papers/arxiv_2607_04373/TwoColorExactFamily.lean`](Papers/arxiv_2607_04373/TwoColorExactFamily.lean): unconditional
  proof of `recipRado_two_six` ($f_2(6) = 108$), four-case dyadic induction
  `recipRado_two_three_mul_two_pow`, and combined theorem `recipRado_two_combined`.
- [`Papers/arxiv_2607_04373/WeightedLowerBounds.lean`](Papers/arxiv_2607_04373/WeightedLowerBounds.lean): `minFin`,
  `weightedRecipRado₂_two_ge` ($k = 2$), `weightedRecipRado₂_ge` ($k \ge 3$), and combined theorem
  `weightedRecipRado₂_lower_bounds`.
- `## Formalization Notes`: formalization notes (`None.`).

## Verification Summary

All target Lean modules build cleanly with zero `sorry` under `lake build --no-ansi -q`, pass
`lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`
(confirming dependence solely on `propext`, `Classical.choice`, and `Quot.sound`), and pass static
and TeX hygiene verification.
