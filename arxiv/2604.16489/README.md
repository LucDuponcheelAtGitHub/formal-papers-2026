# Generalizing Unit Commitment Problem Solving via SAT-based Decoupling (`arXiv:2604.16489`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yuxin Zhao, Han Huang, Fangji Fu, and Zhifeng Hao,
*Generalizing Unit Commitment Problem Solving via SAT-based Decoupling* (`arXiv:2604.16489`),
exported under namespace `Papers.arxiv_2604_16489` across `Papers/arxiv_2604_16489/*.lean`.

## Source & Attribution

- **Title**: *Generalizing Unit Commitment Problem Solving via SAT-based Decoupling*
- **Author(s)**: Yuxin Zhao, Han Huang, Fangji Fu, Zhifeng Hao
- **Copyright**: Copyright © 2026 Yuxin Zhao, Han Huang, Fangji Fu, Zhifeng Hao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.16489 (`arXiv:2604.16489v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The paper proposes decoupling Unit Commitment Problem (UC) modeling from solving by reducing UC
formulations (and their extensions, such as ramping constraints) to Boolean CNF over fixed-point
binary variables, and solving the resulting CNF optimization problem with a variant-independent
linear-search SAT optimization algorithm (Algorithm 1) powered by an optimized binary-comparison
CNF designed to maximize unit propagation.

This formalization builds directly on `Mathlib` and `CslibFrontier` (`Cslib`):

- `Cslib.Logic.PL.Literal`, `Clause`, `CNF`, `CNF.eval`, `CNF.Satisfiable`, `CNF.relabel`
  (`CslibFrontier.Logics.Propositional.CNF`)
- `Cslib.Logic.PL.CNF.restrict`, `restrictList`, `unitPropagate`, `unitTrail`,
  `eval_unitPropagate_iff` (`CslibFrontier.Logics.Propositional.CNF.UnitPropagation`)
- `Cslib.Logic.PL.Proposition`, `Proposition.tseitinCNF`, `satisfiable_tseitinCNF_iff`
  (`CslibFrontier.Logics.Propositional.TseitinCNF`)
- `CookLevin.SAT_npComplete`, `CookLevin.SAT_npHard`
  (`CslibFrontier.Computability.Complexity.CookLevin.Completeness`)

## Module Structure

- `Papers/arxiv_2604_16489/UCModel.lean`: Classical UC (`eq:UC-1`–`eq:UC-7`), Ramping UC
  (`eq:UCR-1`–`eq:UCR-4`), exact capacity-constraint reformulation chain (`eq:UC-constraint-*`),
  ramping indicator uniqueness and operational bounds, startup-term analysis of `eq:UC-1`, and
  concrete non-vacuity and separation witnesses.
- `Papers/arxiv_2604_16489/FixedPoint.lean`: `(n, m)`-bit fixed-point binary representation
  (`eq:variable-encoding`), uniqueness, `bitsOfNat` round-trip, and equivalence with lexicographic
  comparison (`eq:compare-tseitin-1`).
- `Papers/arxiv_2604_16489/ComparisonCNF.lean`: Proposed binary-comparison CNF
  (`eq:compare-opt-1`–`eq:compare-opt-15`), exact clause count `8 * L - 1`, unit-propagation
  collapse and conflict theorems over `CNF.unitPropagate`, and Tseitin comparison analysis
  (`eq:compare-tseitin-*`) over `Proposition.tseitinCNF`.
- `Papers/arxiv_2604_16489/OptSearch.lean`: Algorithm 1 (`alg:sat-optimal-solution-search-algorithm`),
  constructive `exhaustiveSATSolver`, anytime and global optimality guarantees (`≤ 2 ^ (n + m) + 1`
  solver calls), and the general `SATOptReduction` / `variantExtensionReduction` decoupling
  interface.
- `Papers/arxiv_2604_16489/Reduction.lean`: Cook's theorem recall (`CookLevin.SAT_npComplete`),
  standalone capacity-constraint CNF (`eq:UC-constraint-final-rule-3`–`5`), exact ripple-carry
  adder/subtractor and Horner binary multiplier CNFs (`main.tex:452`), minimum up/down time CNFs
  (`eq:UC-4`–`5`), and ramping indicator CNF (`eq:UCR-1`–`2`).
- `Papers/arxiv_2604_16489/DecoupledUC.lean`: End-to-end fixed-point Classical UC CNF encoder
  (`classicalUCCNF`), exact soundness and completeness (`classicalUCReduction`), and global
  optimality via Algorithm 1 (`classicalUC_solved_by_algorithm1`).
- `Papers/arxiv_2604_16489/RampingExtension.lean`: Pure CNF ramping extension
  (`rampingExtensionCNF`), decoupled `rampingUCReduction` via `variantExtensionReduction`,
  end-to-end global optimality under the exact same Algorithm 1 (`rampingUC_solved_by_algorithm1`),
  and a non-degenerate 2-unit, 2-period fractional (`m = 1`) witness
  (`decoupled_uc_nonvacuous_witness`).

## Formalization Coverage

Every formalized theorem below is proved `sorry`-free under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

| Source Item (`main.tex`) | Content | Lean Declaration (`Papers.arxiv_2604_16489.*`) | Module | Status | Axioms | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| `eq:UC-1`–`eq:UC-7` (L197–225) | Classical UC model & startup cost | `UCInstance`, `UCSchedule`, `standardObjective`, `ClassicalUCFeasible` | `UCModel` | Verified | standard Lean axioms | Also analyzes literal `eq:UC-1`; see Formalization Notes |
| `eq:UC-1` (L198) | Literal `(1 - S_{i,t}) S_{i,t}` vanishes | `literalObjective_eq_fuelCost`, `literalObjective_counterexample_ignores_startup` | `UCModel` | Verified | standard Lean axioms | Proves literal startup term equals `0` |
| `eq:UCR-1`–`eq:UCR-4` (L227–241) | Ramping UC variant & indicator uniqueness | `RampingUCFeasible`, `ramping_indicators_unique_iff`, `exists_rampingUCFeasible_iff`, `ramping_strictly_stronger_than_classical` | `UCModel` | Verified | standard Lean axioms | Plus startup/shutdown/continuous bounds & joint witness |
| Cook's theorem (L407) | SAT is NP-complete | `sat_npComplete`, `sat_npHard` | `Reduction` | Verified | standard Lean axioms | 1:1 recall of `CookLevin.SAT_npComplete` |
| `eq:UC-constraint-*` (L413–441) | 4-stage capacity-constraint reformulation | `capacityConstraint_equiv_chain`, `capacityConstraintCNF`, `satisfiable_capacityConstraintCNF_iff` | `UCModel`, `Reduction` | Verified | standard Lean axioms | Exact equivalence chain + CNF encoding |
| `eq:variable-encoding` (L445–450) | `(n, m)`-bit fixed-point encoding | `fixedPointVal`, `bitsOfNat`, `fixedPointVal_injective`, `fixedPointNat_bitsOfNat`, `bitsOfNat_fixedPointNat` | `FixedPoint` | Verified | standard Lean axioms | Exact range, injectivity, and round-trip |
| Arithmetic gates (L452) | Adders, subtractors, multipliers in CNF | `addExactCNF`, `subExactCNF`, `multiplierCNF`, `satisfiable_multiplierCNF_iff` | `Reduction` | Verified | standard Lean axioms | Overflow-free bit-vector arithmetic |
| `eq:compare-tseitin-1`–`end` (L454–474) | Lexicographic & Tseitin comparison | `fixedPointVal_gt_iff_lexGt`, `satisfiable_tseitinCNF_lexGtProp_iff`, `satisfiable_tseitinCompare2CNF_iff` | `FixedPoint`, `ComparisonCNF` | Verified | standard Lean axioms | Literal 4-clause `∧`-rule refuted; see Formalization Notes |
| `eq:compare-opt-1`–`15` (L477–495) | Optimized binary-comparison CNF | `compareGtCNF`, `length_compareGtCNF`, `eval_compareGtCNF_iff`, `satisfiable_compareGtCNF_iff` | `ComparisonCNF` | Verified | standard Lean axioms | Exact clause count `8 * L - 1` (`L ≥ 1`) |
| Unit propagation (L471–476, 495) | Positive collapse & negative conflict | `compareGtCNF_unitPropagate_eq_nil_of_pos_prefix`, `compareGtCNF_nil_mem_unitPropagate_of_neg_prefix`, `tseitinCompare2CNF_unitPropagate_vs_compareGtCNF` | `ComparisonCNF` | Verified | standard Lean axioms | Proved over `Cslib.Logic.PL.CNF.unitPropagate` |
| `alg:sat-optimal-solution-search-algorithm` (L505–528) | Algorithm 1 & global optimality | `linearSearchLoop`, `linearSearchOpt`, `linearSearchLoop_anytime`, `linearSearchOpt_eq_none_iff`, `linearSearchOpt_optimal` | `OptSearch` | Verified | standard Lean axioms | Sound, anytime, globally optimal in `≤ 2^(n+m)+1` calls |
| Decoupled framework (Fig. 1, L176–185, 246–248, 363–395) | Variant-independent UC & ramping solving | `SATOptReduction`, `decoupled_solve_optimality`, `variantExtensionReduction`, `classicalUC_solved_by_algorithm1`, `rampingUC_solved_by_algorithm1`, `decoupled_uc_nonvacuous_witness` | `OptSearch`, `DecoupledUC`, `RampingExtension` | Verified | standard Lean axioms | Concrete Classical & Ramping UC CNFs + joint witness |

Section 2.2 (`main.tex:252-366`) and Sections 4.3–4.4 (`main.tex:530-538`) report empirical `AVG`
and `BEST` objective values and average ranks (under an 8-hour time limit per run) on 2–10 unit
benchmarks (`UNIT_N_T` and `UNIT_N_T_RAMP`), which are experimental measurements outside formal
proof scope; the theoretical properties cited there (anytime feasibility under time limits, global
optimality of Algorithm 1, and solver-unchanged variant extension) are proved formally in
`OptSearch`, `DecoupledUC`, and `RampingExtension`.

## Formalization Notes

The following discrepancies in `main.tex` (`arXiv:2604.16489`) were
observed during formalization and resolved with explicit proofs and witnesses:

1. **Startup-cost indicator in `eq:UC-1` (`main.tex:198`, `arXiv:2604.16489`)**:
   Formula `eq:UC-1` writes the startup-cost term as $C_{i,t}(1 - S_{i,t})S_{i,t}$. Because
   $S_{i,t} \in \{0, 1\}$, the factor $(1 - S_{i,t})S_{i,t}$ equals $0$ identically
   (`literalObjective_eq_fuelCost`), so the literal objective ignores startup costs entirely;
   `literalObjective_counterexample_ignores_startup` exhibits a concrete 2-unit, 3-period feasible
   schedule on which `literalObjective` omits a `400` cold-start charge. Following standard UC
   modeling (and matching the $t-1$ and $t = 2, \dots, T$ indexing used in `eq:UC-4`, `eq:UC-5`,
   `eq:UC-7`, and `eq:UCR-1`–`eq:UCR-4`), the end-to-end SAT reduction minimizes
   `standardObjective`, which applies the startup transition term $C_{i,t}(1 - S_{i,t-1})S_{i,t}$
   strictly over transitions $t = 2, \dots, T$ (`startupTerm`). In `FixedPointUCInstance`, power
   variables and quadratic fuel cost coefficients $c_i$ use $m$ fractional bits, $b_i$ uses $2m$
   fractional bits, and the objective vector $O$ (together with $a_i, C_i^{cold}, C_i^{hot}$) uses
   $3m$ fractional bits so that $c_i P_{i,t}^2$ is represented without rounding error.

2. **Four-clause conjunction equivalence rule in Tseitin comparison (`main.tex:469`, `arXiv:2604.16489`)**:
   In the prose describing the Tseitin transformation of $a \leftrightarrow (b \land c)$,
   `main.tex:469` lists the four clauses $(\neg a \lor b) \land (\neg a \lor c) \land (\neg b \lor a)
   \land (\neg c \lor a)$, which is equivalent to $a = b = c$ rather than $a \leftrightarrow (b \land c)$.
   Theorem `not_equiv_paperLiteralAndIffClauses` refutes this equivalence on the assignment
   `a = false, b = true, c = false`, and `not_satisfiable_paperLiteralTseitinCompare2CNF` proves
   that substituting this literal rule into the 2-bit Tseitin comparison (`eq:compare-tseitin-start`–
   `eq:compare-tseitin-end`) renders the resulting CNF unsatisfiable (whereas the intended relation
   $X > Y$ has six 2-bit solutions). Replacing the last two clauses with the standard ternary clause
   $(\neg b \lor \neg c \lor a)$ (`andIffClauses`) restores exact equisatisfiability
   (`satisfiable_tseitinCompare2CNF_iff`), while preserving the paper's intended comparison against
   `compareGtCNF`.

3. **Auxiliary-variable index swap in the unit-propagation example (`main.tex:472`, `arXiv:2604.16489`)**:
   At `main.tex:472`, when setting $x_1 = 1, y_1 = 0$ in `eq:compare-tseitin-start`–`eq:compare-tseitin-end`
   (where $u_4 \leftrightarrow (u_6 \lor u_7)$ and $u_5 \leftrightarrow (x_2 \land \neg y_2)$),
   the prose states that $u_5 = 0$ is propagated while $u_4 \leftrightarrow (x_2 \land \neg y_2)$
   remains active. Under the definitions immediately above (`main.tex:460-467`), the roles of $u_4$
   and $u_5$ are swapped: $u_4 = 0$ is propagated and the clauses defining
   $u_5 \leftrightarrow (x_2 \land \neg y_2)$ remain active under `CNF.unitPropagate`. The paper's
   substantive conclusion holds verbatim and is proved in
   `tseitinCompare2CNF_unitPropagate_vs_compareGtCNF`: `tseitinCompare2CNF` leaves the second-bit
   definition clauses active under unit propagation, whereas `compareGtCNF 2` reduces completely to
   the empty CNF `[]`.

4. **Minor prose index/inequality swaps (`main.tex:221-222, 454`, `arXiv:2604.16489`)**:
   - `main.tex:221-222` describes `eq:UC-2` as load balance and `eq:UC-3` as generation capacity,
     swapped relative to the displayed equations `eq:UC-2` (`main.tex:199`, capacity) and `eq:UC-3`
     (`main.tex:200`, load balance). Our definitions follow the displayed equations.
   - `main.tex:454` writes "$X < Y$" when referring to Formula `eq:compare-tseitin-1`, which encodes
     "$X > Y$" (consistent with the opening sentence of `main.tex:454` and the subsequent discussion
     at `main.tex:472-476`). Our formalization follows the displayed formula `X > Y` and invokes
     `compareGtCNFOn Ω O` to enforce strict improvement `O < Ω` in Algorithm 1 (`strictImproveCNF`).
