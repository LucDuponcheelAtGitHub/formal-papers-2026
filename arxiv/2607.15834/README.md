# Two-Thread Coverage MCTS for SAT and XSAT (`arXiv:2607.15834`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithmic invariants, and worked constructions
in Marcel Crasmaru's preprint *Two-Thread Coverage MCTS for SAT and XSAT* (`arXiv:2607.15834`,
initial release `arXiv:2607.15834v2`, 2026-07-20).

## Source & Attribution

- **Title**: *Two-Thread Coverage MCTS for SAT and XSAT*
- **Author(s)**: Marcel Crasmaru
- **Copyright**: Copyright © 2026 Marcel Crasmaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15834 (`arXiv:2607.15834`, version `arXiv:2607.15834v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All mathematical definitions, propositions, theorems, corollaries, algorithmic specifications and
invariants, and worked examples in the paper are formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero
conditional open-conjecture hypotheses.

Section 5's empirical solver wall-clock timings and hardware benchmark execution traces
(`flat200-479`, `sw100`, `xor200`/`xor300` runtime distributions, the SAT Competition 2025 wall
time on `Break_triple_04_06.xml.cnf`, and the 7-hour 16-round DES runtime log) are experimental
measurements rather than formal mathematical statements; the mathematical constructions and bounds
introduced in Section 5 (planted $k$-XOR-SAT / 3-XOR-SAT satisfiability, uniform polarity
equidistance, zero-playout unit-clause preprocessing, and shared-denominator sensitivity
stabilization) are formalized.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2607_15834`) |
|:--- |:--- |:--- |
| §2.1 Formulas, OR/XOR clauses, Equations (1)–(4), Proposition 1 | `Papers/arxiv_2607_15834/ClausesAndFlips.lean` | `Clause`, `Clause.eval`, `Clause.IsNegative`, `Clause.falseLitCount`, `orClause_isNegative_iff`, `orClause_isNegative_iff_falseLitCount`, `xorClause_isNegative_iff_zmod_sum`, `xorClause_isNegative_iff_falseLitCount_mod_two`, `Formula`, `Formula.Satisfies`, `Formula.negCount`, `satisfies_iff_negCount_eq_zero` |
| §2.2 Variable flipping, parity-fold equivalence, hypercube walks, worked 3-SAT trajectory | `Papers/arxiv_2607_15834/ClausesAndFlips.lean` | `flipVar`, `applyFlips`, `parityFoldAssign`, `applyFlips_eq_parityFoldAssign`, `hammingDist_applyFlips_eq_card_odd`, `walkOfFlips`, `flipsOfWalk`, `workedExampleFormula`, `workedExampleFormula_satisfies_iff`, `workedExampleFlips` |
| §3 Two-thread coverage: Theorem 2, Corollary 3, radius sharpness, Hamming-ball volumes | `Papers/arxiv_2607_15834/Coverage.lean` | `allTrueAssign`, `allFalseAssign`, `complAssign`, `min_hammingDist_complAssign_le_half`, `coverage`, `coverage_allTrue_allFalse`, `exists_nodup_flips_le_half_satisfies`, `hammingBall_union_complAssign_eq_univ`, `two_thread_coverage_hammingBall`, `two_thread_coverage`, `exists_isSatisfiable_forall_satisfies_lt_hammingDist`, `hammingBall_union_complAssign_eq_univ_iff`, `card_hammingBall_half_odd`, `two_mul_card_hammingBall_half_even`, `two_pow_pred_le_card_hammingBall_half` |
| §4 Algorithm 1, Algorithm 2, preprocessing, tabu-guarded UP cascade, `Δneg` bounds, $D(F)$ & UCT | `Papers/arxiv_2607_15834/Algorithm.lean` | `preprocess`, `hammingDist_preprocess_add_length`, `exists_satisfies_min_hammingDist_preprocess_le_half`, `propagateCascade`, `length_propagateCascade_le`, `findForcedFlipVar?_propagateCascade_eq_none`, `deltaNeg`, `abs_deltaNeg_le_varDegree`, `clauseDeltaNeg_orClause_trichotomy`, `clauseDeltaNeg_xorClause_eq_ite`, `sharedDenom`, `rolloutValue`, `rolloutValue_mul_lt_iff`, `uctScore`, `runRollout`, `satisfies_of_runRollout_fst_eq_zero`, `combineTwoThreads`, `combineTwoThreads_sat_sound`, `combineTwoThreads_unknown_negCount`, `hybridExampleFormula_end_to_end` |
| §5.3–5.4 Planted XOR-SAT satisfiability, uniform polarity equidistance, shared-denominator sensitivity | `Papers/arxiv_2607_15834/Coverage.lean`, `Papers/arxiv_2607_15834/Algorithm.lean` | `mkPlantedXorClause`, `mkPlanted3XorClause`, `mkPlantedXorFormula`, `mkPlantedXorFormula_isSatisfiable`, `sum_hammingDist_allTrueAssign_eq_sum_allFalseAssign`, `one_div_sharedDenom_le_left`, `sat2025_sharedDenom_sensitivity_lt` |
