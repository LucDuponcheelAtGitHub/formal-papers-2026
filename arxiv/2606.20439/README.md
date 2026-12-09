# Four-Digit Kaprekar Dynamics in Odd Bases

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Evan Chen, Ken Ono, Richard E. Schwartz, and Dinesh S. Thakur, *Four-digit Kaprekar dynamics in odd bases* (`arXiv:2606.20439`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms. All Lean declarations live strictly inside `namespace Papers.arxiv_2606_20439`.

## Source & Attribution

- **Title**: *Four-digit Kaprekar dynamics in odd bases*
- **Author(s)**: Evan Chen, Ken Ono, Richard E. Schwartz, Dinesh S. Thakur
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.20439 (`arXiv:2606.20439v3`); arXiv math.NT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and worked example in `main.tex` is formalized faithfully in `Papers/arxiv_2606_20439/` under standard Lean axioms:

- Four-digit base-$B$ Kaprekar dynamics (`kaprekarDigitStep`), reduction to difference coordinates $X_B = \{(d_1, d_2) : 1 \le d_1 < B,\, 0 \le d_2 \le d_1\}$ (`DiffPair`, `kaprekarMap`), and cycle-preserving bijection on periodic points (`periodicPtsEquiv`).
- Three-step absorption into the forward-invariant stable odd region $\mathcal{T}_B$ (`StablePair`, `kaprekarMap_iterate_three_mem_stable`, `kaprekarMap_stable_invariant`).
- Bijection $\Phi \colon \mathcal{T}_B \xrightarrow{\sim} \binom{P_B}{2}$ (`phiEquiv`), conjugacy with projective doubling $\{[r], [s]\} \mapsto \{[2r], [2s]\}$ (`prop_conjugacy`), and main structural classification (`thm_structural`).
- Cycle-count combinatorics on $\binom{X}{2}$ (`permCycleCount_sym2Perm`), projective order $\lambda(n)$ (`projOrderTwo`), upper bounds (`lem_orderbound`, `lem_lambdabound`, `cor_primeonly`), divisor-stratum formula for $N_B(L)$ (`thm_explicit_cycle_counts`), multiplicity for odd $B > 17$ (`cor_gt_17_two_cycles`), classification of unique-cycle odd bases $B \in \{3, 5, 7\}$ (`cor_unique_cycle_iff`), extremal cycle-length criterion (`cor_length`), prime-base maximal-cycle count (`cor_primecriterion`), and all concrete base examples ($B = 3, 5, 7, 9, 11, 17$).

## Module Map

| File | Contents | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2606_20439.lean](Papers/arxiv_2606_20439/) | Umbrella module re-exporting all paper modules | — |
| [DifferenceCoords.lean](Papers/arxiv_2606_20439/DifferenceCoords.lean) | Four-digit strings, difference space $X_B$, subtraction lift, and periodic-point equivalence | `DigitString`, `DiffPair`, `diffCoords`, `kaprekarDigitStep`, `kaprekarMap`, `kaprekarMap_d2_zero`, `periodicPtsEquiv`, `minimalPeriod_diffCoords_eq` |
| [Transient.lean](Papers/arxiv_2606_20439/Transient.lean) | Stable odd region $\mathcal{T}_B$, Table 1 sorting regimes, forward invariance, and 3-step absorption | `IsStablePair`, `StablePair`, `stablePair_base_three_isEmpty`, `kaprekarMap_acde_row1`–`5`, `kaprekarMap_stable_invariant`, `kaprekarMap_iterate_three_mem_stable`, `ex_transient_base11_three_three`, `ex_transient_base11_six_zero` |
| [CycleCombinatorics.lean](Papers/arxiv_2606_20439/CycleCombinatorics.lean) | Quotient-based permutation cycles, terminal cycle invariants, and unordered-pair cycle-count formula | `periodicPerm`, `PermCycle`, `cycleLength`, `permCycleCount`, `terminalCycleCount`, `totalTerminalCycles`, `maxTerminalCycleLen`, `OffDiagPair`, `sym2Perm`, `permCycleCount_sym2Perm`, `permCycleCount_sym2Perm_of_singleCycle` |
| [ProjectiveModel.lean](Papers/arxiv_2606_20439/ProjectiveModel.lean) | Projective residue classes $P_B$, region $\mathcal{R}$, bijection $\Phi$, conjugacy with doubling, and structural theorem | `ProjRes`, `ProjPair`, `doublingProj`, `doublingPair`, `RSRegion`, `phiEquiv`, `prop_conjugacy`, `thm_structural`, `terminalCycleCount_kaprekarDigitStep_eq`, `ex_bijection_base11`, `ex_conjugacy_base11` |
| [CycleLengths.lean](Papers/arxiv_2606_20439/CycleLengths.lean) | Projective order $\lambda(n)$, bounds, divisor strata $\mu_B(a)$, explicit counts $N_B(L)$, and corollaries | `projOrderTwo`, `lem_orderbound`, `lem_lambdabound`, `cor_primeonly`, `mu`, `permCycleCount_doublingProj`, `thm_explicit_cycle_counts`, `cor_gt_17_two_cycles`, `cor_unique_cycle_iff`, `cor_length`, `cor_primecriterion`, `ex_counting_seven`, `ex_counting_eleven` |
| [Examples.lean](Papers/arxiv_2606_20439/Examples.lean) | Concrete digit/difference orbits ($B = 7, 9, 11, 17$) and joint non-vacuity checks | `ex_base7`, `ex_base11`, `ex_base11_projective`, `ex_base9`, `ex_orderbound_seventeen`, `ex_base17`, `nonvacuity_thm_structural_base7`, `nonvacuity_cor_length_base11`, `nonvacuity_cor_gt_17_base19`, `nonvacuity_cor_unique_cycle_iff` |

## Source Correspondence

- **Section 1.2 & Section 2 (`thm:structural` transient part, `lem:transient`, `tab:ACDE`, `ex:transient`)**: `DifferenceCoords.lean` and `Transient.lean` (`kaprekarDigitStep`, `DiffPair`, `kaprekarMap`, `kaprekarMap_acde_row1`–`5`, `kaprekarMap_stable_invariant`, `kaprekarMap_iterate_three_mem_stable`, `stablePair_base_three_isEmpty`).
- **Section 1.2 & Section 3 (`lem:bijection`, `prop:conjugacy`, `tab:doubling`, `thm:structural`, `ex:bijection`, `ex:conjugacy`)**: `ProjectiveModel.lean` (`ProjRes`, `ProjPair`, `phiEquiv`, `prop_conjugacy`, `thm_structural`, `ex_bijection_base11`, `ex_conjugacy_base11`).
- **Section 4 (`eq:lambda`, `lem:orderbound`, `lem:lambdabound`, `cor:primeonly`, `eq:mu`, Theorem `Explicit cycle counts`, Corollaries (i)–(ii), `ex:orderbound`)**: `CycleCombinatorics.lean` and `CycleLengths.lean` (`permCycleCount_sym2Perm`, `projOrderTwo`, `lem_orderbound`, `lem_lambdabound`, `cor_primeonly`, `mu`, `thm_explicit_cycle_counts`, `cor_gt_17_two_cycles`, `cor_unique_cycle_iff`, `ex_orderbound_nine`, `ex_orderbound_eleven`).
- **Section 1.3 & Section 5 (`cor:length`, `cor:primecriterion`, base-5 remark, `ex:counting`)**: `CycleLengths.lean` (`cor_length`, `cor_primecriterion`, `maxTerminalCycleLen_base_five`, `ex_counting_seven`, `ex_counting_eleven`).
- **Section 1.1 (`ex:main-examples` for $B = 7, 9, 11, 17$)**: `Examples.lean` (`ex_base7`, `ex_base11`, `ex_base9`, `ex_base17`).

## Related formalizations

- [https://github.com/AxiomMath/kaprekar4](https://github.com/AxiomMath/kaprekar4) — Independent Lean 4 formalization (Kaprekar4) of arXiv:2606.20439.
