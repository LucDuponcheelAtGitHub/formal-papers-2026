# Making Every Number from 1 to $N$ Under a Fixed Cycle of $+$, $\times$, $-$, $\div$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sean Lesmana and Theodore Tjugiarto**, *"Making Every Number from 1 to $N$ Under a Fixed Cycle of $+$, $\times$, $-$, $\div$"* (`arXiv:2610.10095v2` / `arXiv:2610.10095`).

## Formalization Notes

Paper: Sean Lesmana and Theodore Tjugiarto, *"Making Every Number from 1 to $N$ Under a Fixed Cycle of $+$, $\times$, $-$, $\div$"*, `arXiv:2610.10095v2` (`arXiv:2610.10095`, `amsd_v2_revised.tex`).

None.

## Source & Attribution

- **Title**: *Making Every Number from 1 to N Under a Fixed Cycle of $+$, $\times$, $-$, $\div$*
- **Author(s)**: Sean Lesmana, Theodore Tjugiarto
- **Copyright**: Copyright © 2026 Sean Lesmana, Theodore Tjugiarto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.10095 (`arXiv:2610.10095v2`, `arXiv:2610.10095`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every definition, lemma, theorem, constructive algorithm, explicit table, example, and finite-search claim in `amsd_v2_revised.tex` (`arXiv:2610.10095v2`) is formalized inside `namespace Papers.arxiv_2610_10095` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional hypotheses. Non-theorem empirical timing benchmarks reported for the authors' Python scripts (Section 10.1 runtime measurements) are computational performance remarks outside theorem statements; the constructive generator `perfectSeq` and verified checker `isPerfectListBool` themselves are formalized and proved sound for all $N \ge 9$.

## Module Map

All declarations reside in `namespace Papers.arxiv_2610_10095` and are exported via `Papers/arxiv_2610_10095.lean`:

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_10095/Rules.lean` | Sections 2–3: AMSD game rules, 4-periodic schedules, `Finset ℤ` move transitions, perfect sequences, Lemma 1 lower bound, and tightness invariants | `Op`, `Op.amsd`, `Op.apply?`, `stepMove`, `runMoves`, `ReachesFrom`, `IsPerfect`, `lower_bound`, `lower_bound_amsd` |
| `Papers/arxiv_2610_10095/MoveBudgets.lean` | Sections 6.1, 9, 10, 12: non-division, division, and multiplication move counts, upper-block division ceiling bound, composite-multiplication bound, and verified sequence/DFS checkers | `nonDivCount_extPhase`, `divCount_extPhase`, `upper_block_card_le_nonDivCount`, `divCount_le_card_tight`, `mulCount_le_card_of_div_saturated`, `isPerfectCycle_of_isPerfectListBool`, `hasPerfectBool_iff` |
| `Papers/arxiv_2610_10095/FactorBound.lean` | Sections 4, 5, 6.1: failure of $n \to n+1$ induction at $P \equiv 0 \pmod 4$, timing condition for $P \equiv 2 \pmod 4$, expansion factor bound $k \ge 3$, and $k = 2$ shortfall | `div_closed_on_Icc`, `one_at_a_time_fails`, `timing_condition`, `factor_ge_three`, `doubling_shortfall`, `tripling_budget_exact` |
| `Papers/arxiv_2610_10095/Tripling.lean` | Sections 6.2–6.5 & Lemma 2: anchor ladder $C_j = 3(P - j)$, modulo-3 division numerators, round invariants, $P = 10$ example (Table 4), and $P \to 3P$ extension | `triplingAnchor`, `triplingRound`, `triplingMoves`, `table_p10_example`, `runMoves_triplingMoves`, `tripling_append`, `tripling` |
| `Papers/arxiv_2610_10095/SmallCases.lean` | Section 3 (Table 1), Section 9, Section 12, Appendices A & D: $N = 9$, base cases $P \in \{10, 14, 18, 22, 26\}$, small cases $9 \le N \le 33$, impossibility for $2 \le N \le 8$, DMAS starting numbers, and unique start $s = 2$ for $P = 10, 14$ | `isPerfect_nine`, `isPerfect_baseSeq`, `isPerfect_smallSeq`, `no_perfect_amsd_le_eight`, `dmas_valid_starts_le_eight`, `amsd_ten_unique_start`, `amsd_fourteen_unique_start` |
| `Papers/arxiv_2610_10095/PatchEngine.lean` | Appendix C: symbolic affine expressions $c_q q + c_0$ and soundness of `checkPatchSpec` for all $q \ge q_{\min}$ | `LinExpr`, `PatchStep`, `checkPatchSpec`, `triplingState_drop_props`, `runMoves_of_checkPatchSpec` |
| `Papers/arxiv_2610_10095/Patches.lean` | Section 7.2, Table 6, Appendices B & C (Lemma 4): eleven residue-offset patches, constructive and existential patch soundness, and $q = 2$ boundary behavior for $c = 1$ vs. $c = 15$ | `patchDeletedRounds`, `patchSpec`, `patchMoves`, `patch_append`, `patch_append_eq`, `patch_perfect`, `patch_one_q2_fails`, `patch_fifteen_q2_works` |
| `Papers/arxiv_2610_10095/PatchSearch.lean` | Section 10.2 & Table 8: `d`-round replacement patches, general impossibility for $c = 3$ ($d \in \{1, 2\}$) and $(d = 1, c = 15)$, prime-triple characterization for $(d = 1, c = 1)$, and exact counts over $2 \le q \le 40$ | `IsRoundPatch`, `hasRoundPatchBool_iff`, `not_exists_isRoundPatch_three`, `not_exists_isRoundPatch_one_fifteen`, `exists_isRoundPatch_one_one_iff`, `roundPatch_counts_summary` |
| `Papers/arxiv_2610_10095/Main.lean` | Sections 1, 7.1, 7.3 (Lemma 3), 8 (Tables 5 & 7, Theorem 2), 8.2, 9, 11: downward $q$-reduction, modulo-12 assembly for $N \ge 34$, the $N = 100000$ chain, constructive `perfectSeq`, Theorem 1, and sharp $N \ge 9$ characterizations | `every_mod_four_two`, `mod12_decomposition`, `large_perfect`, `chain_100000`, `perfectSeq`, `isPerfect_perfectSeq`, `main_theorem`, `exists_isPerfect_iff` |
