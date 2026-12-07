# The Multiplicative Persistence Conjecture: Resolving the \(2\)-Adic Obstruction for Nonzero Even Targets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patrick Nyadjo Fonga's paper (`arXiv:2608.27802`), proving uniform and exact $p$-adic valuation bounds on prescribed-digit integer families $\mathcal{A}_b(\nu)$ for every base $b \ge 3$ and prime $p \mid b$, resolving Conjecture B of Brier, Clavier, Gutsche, and Naccache in base $10$, and establishing the finite Diophantine reduction for nonzero even terminal digits $\delta \in \{2, 4, 6, 8\}$.

## Source & Attribution

- **Title**: *The Multiplicative Persistence Conjecture: Resolving the \(2\)-Adic Obstruction for Nonzero Even Targets*
- **Author(s)**: Patrick Nyadjo Fonga
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.27802 (`arXiv:2608.27802v1`); arXiv math.NT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, corollary, worked example, exact-maxima table entry, and diagram-defined graph in the compiled paper `main.tex` is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.

- **Sloane's Multiplicative Persistence Conjecture (Conjecture A)** is formalized as the canonical open conjecture predicate `Nat.SloanePersistenceConjecture` in `PaperLib.NumberTheory.MultiplicativePersistence.Basic`, alongside the $11$-step record witness `277777788888899` (`Nat.multPersistence_record_witness`).
- **Conjecture B** (Brier, Clavier, Gutsche, and Naccache, `arXiv:2110.04263`, Conjecture 2) is unconditionally proved as `Papers.arxiv_2608_27802.brierConjectureB_holds` via Corollary `cor:brier-conjecture`.
- As noted at the end of Section 5 of the paper, executing the external high-performance modular-lifting search of Brier et al. across all $13{,}330$ base-$10$ equation families lies outside the paper's proved claims; the paper's theoretical reduction of backward closure (`eq:backward-closure`) to a finite collection of exponential Diophantine equations (`eq:general-even-equation`) with bounded $2$-adic exponent $0 \le t \le t_{\max}(\mathcal{D})$ is proved in full.

## Module Structure

| Module | Paper Section | Key Declarations (`Papers.arxiv_2608_27802.*`) |
|:--- |:--- |:--- |
| `PaperLib.NumberTheory.MultiplicativePersistence.Basic` | Section 1 & Section 2 (invariances) | `Nat.digitProduct`, `Nat.multPersistence`, `Nat.multTerminal`, `Nat.SloanePersistenceConjecture`, `Nat.multPersistence_record_witness` |
| `Papers/arxiv_2608_27802/Defs.lean` | Section 2 (`sec:digit-families`) | `FixedDigitFamily`, `exceptionalCount`, `exceptionalMultiset`, `repunit_correction`, `repunit_correction_mul`, `exists_ordered_exceptional_positions`, `exists_mem_fixedDigitFamily_of_positions`, `valuation_control_int`, `valuation_control_nat`, `valuation_control_step` |
| `Papers/arxiv_2608_27802/UniformBound.lean` | Section 3 (`thm:general-bound`, `cor:brier-conjecture`) | `coeffSumBound`, `growthFactor`, `initialValBound`, `recursiveValBound`, `padicValNat_eq_zero_of_no_dvd_exceptional`, `general_padicVal_bound_of_gt_one`, `general_padicVal_bound_of_eq_one`, `sup_padicValNat_lt_top`, `decimalInitialValBound`, `brier_conjecture_bound`, `brierConjectureB_holds` |
| `Papers/arxiv_2608_27802/ExactSearch.lean` | Section 4 (`sec:sharp`, `thm:exact-search`) | `initialPartialSum`, `exactValSearch`, `exactValSearch_zero`, `exactValSearch_ne_zero`, `exactMaxVal`, `padicValNat_le_exactMaxVal`, `exists_mem_fixedDigitFamily_padicValNat_eq_exactMaxVal`, `isGreatest_padicValNat_exactMaxVal`, `sSup_padicValNat_eq_exactMaxVal` |
| `Papers/arxiv_2608_27802/Examples.lean` | Section 4 (worked trace & 4-row table) | `worked_trace_447`, `exactMaxVal_mult447` (`7`), `witness_111744`, `exactMaxVal_mult278` (`9`), `witness_1178112`, `exactMaxVal_mult2247` (`15`), `witness_211111411712`, `exactMaxVal_mult22227` (`13`), `witness_172122112` |
| `Papers/arxiv_2608_27802/EvenTargets.lean` | Section 5 (`sec:even-program`, Figure 1) | `BackwardVertex`, `BackwardEdge`, `multPersistence_le_ncard_of_finite`, `IsBackwardClosed`, `backwardVertex_eq_of_isBackwardClosed`, `candidateU4`, `candidateF4`, `candidateU4_subset_backwardVertex`, `candidateF4_subset_backwardEdge`, `digitFactorizations_finite`, `multTerminal_eq_zero_or_five_of_five_dvd`, `IsEvenPredecessorSolution`, `even_predecessor_iff_solution`, `isBackwardClosed_iff_even_solutions`, `finite_even_equation_families` |
| `Papers/arxiv_2608_27802.lean` | Umbrella | Re-exports all paper modules above |

## Build

```bash
lake build
```
