# Non-Definability of Reachability in Büchi Arithmetic for a Family of Generalized Collatz Maps

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2602.06066v2` by Madhav Dhiman and Rohan Pandey.

## Source & Attribution

- **Title**: *Non-Definability of Reachability in Büchi Arithmetic for a Family of Generalized Collatz Maps*
- **Author(s)**: Madhav Dhiman, Rohan Pandey
- **Copyright**: Copyright © 2026 Madhav Dhiman, Rohan Pandey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.06066 (`arXiv:2602.06066v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero dependence on the Collatz conjecture:

1. **Büchi Arithmetic, $b$-Recognizability, and Cobham's Theorem (Section 3)**:
   - Uses canonical PaperLib Büchi arithmetic (`FirstOrder.Language.buchi`, `FirstOrder.Buchi.buchiStructureNat`, `Nat.IsPRecognizable`) alongside the minimal signature `buchiBaseLanguage` ($\langle \mathbb{N}, +, V_q \rangle$, `buchiBaseStructureNat`) and its expansion `buchiBaseToBuchi`.
   - Connects `Nat.IsPRecognizable` to `TauCeti.IsAutomatic` (`isAutomatic_of_isPRecognizable`) and establishes Theorem 1 (Cobham's theorem: `cobham_isPRecognizable`, `cobham_buchiDefinable`, `cobham_buchiBaseDefinable`) from `TauCeti.IsAutomatic.exists_periodic_tail`.
   - Proves multiplicative independence of $2$ and odd $q \ge 3$ (`mulIndep_two_of_odd`), non-periodicity of powers (`not_isEventuallyPeriodicSet_powersOfTwo`), and Lemma 1 showing $P = \{2^k \mid k \in \mathbb{N}\}$ is not definable in $\mathrm{BA}_q$ (`not_definable_buchi_powersOfTwo`, `not_definable_buchiBase_powersOfTwo`).
2. **Generalized Collatz Dynamics and Trajectory Structure (Sections 4–5)**:
   - Formalizes the generalized Collatz map $T_{q,d}$ (`collatzGen`) and its unparameterized reachability relation $R \subseteq \mathbb{Z}_{>0}^2$ (`Reachable`, `reachabilitySet`, `reachabilityRel`), linking $T_{3,1}$ to `Nat.collatzStep` (`collatzGen_three_one`).
   - Proves Lemma 2 (Terminal cycle) on the terminal halving cycle $C = \{1, 2, 4, \dots, 2^{s-1}\}$ when $q + d = 2^s$ (`iterate_collatzGen_one_mem_terminalCycle`, `mem_terminalCycle_iff_reachable_from_one`, `eq_one_of_mem_terminalCycle_of_odd`).
   - Proves Lemma 3 (Single visit: `single_visit_transient`, `single_visit_unique`, `single_visit_existsUnique_of_reachable`), Lemma 4 (Powers of $2$: `reachable_one_of_mem_powersOfTwo`, `even_of_reachable_pow_two_ne_one`, `reachableFloor_one_of_mem_powersOfTwo`), Lemma 5 (Non-powers of $2$: `exists_odd_gt_one_reachableFloor_of_not_pow_two`), and the $(q, d) = (5, 1)$ obstruction counterexample (`extractionPred_five_one_three`).
3. **Logical Extraction, Main Non-Definability Theorem, and Remarks (Sections 6–8)**:
   - Proves Lemma 6 (Logical extraction) both syntactically (`realize_extractionFormula_iff`) and semantically via `Set.Definable` in both `FirstOrder.Language.buchi` and `buchiBaseLanguage` (`definable_extraction_of_definable`, `definable_buchiBase_extraction_of_definable`, `isPRecognizable_extractionSet_of_isPRecognizable`), plus the $T_{3,1}$ trace witnesses at $x = 8$ and $x = 6$.
   - Proves `extractionSet_eq_powersOfTwo` and Theorem 2 (Main theorem): for odd $q \ge 3$ and $d \ge 1$ with $q + d = 2^s$, $R$ is neither first-order definable in $\mathrm{BA}_q$ (`not_definable_buchi_reachabilitySet`, `not_definable_buchiBase_reachabilitySet`, `not_definable_buchiBase_reachabilityRel`) nor $q$-recognizable (`not_isPRecognizable_reachabilitySet`), extending to any base $b \ge 2$ multiplicatively independent of $2$, instantiating at `Nat.collatzStep` (`not_definable_buchiBase_collatzStep_reachability`), exhibiting the infinite family via $(2^s - 1, 1)$ (`exists_collatzFamily_pair_of_two_le`), and formalizing Remark 2's decidability placement (`decideReachableStep`, `decideReachableOfBound`, `decidableReachableOfIterate`).

## Section-to-Module Mapping

| Preprint Section (`arXiv:2602.06066v2`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 & Section 4: Generalized Collatz Map & Minimal Büchi Signature | `Papers/arxiv-2602.06066/Defs.lean` | `buchiBaseLanguage`, `buchiBaseStructureNat`, `collatzGen`, `Reachable`, `reachabilitySet`, `terminalCycle` |
| Section 3: Preliminaries (Theorem 1, Lemma 1) | `Papers/arxiv-2602.06066/BuchiCobham.lean` | `isAutomatic_of_isPRecognizable`, `cobham_isPRecognizable`, `cobham_buchiDefinable`, `mulIndep_two_of_odd`, `not_definable_buchi_powersOfTwo`, `not_definable_buchiBase_powersOfTwo` |
| Sections 4–5: Terminal Cycle & Trajectory Structure (Lemma 2, Definitions 1–2, Lemmas 3–5) | `Papers/arxiv-2602.06066/Defs.lean`, `Papers/arxiv-2602.06066/CollatzTrajectories.lean` | `collatzGen_three_one`, `iterate_collatzGen_one_mem_terminalCycle`, `single_visit_transient`, `single_visit_unique`, `even_of_reachable_pow_two_ne_one`, `exists_odd_gt_one_reachableFloor_of_not_pow_two`, `extractionPred_five_one_three` |
| Section 6 & Section 7: Logical Extraction (Lemma 6) & Decidability (Remark 2) | `Papers/arxiv-2602.06066/LogicalExtraction.lean` | `realize_extractionFormula_iff`, `definable_extraction_of_definable`, `definable_buchiBase_extraction_of_definable`, `isPRecognizable_extractionSet_of_isPRecognizable`, `extractionPred_three_one_eight`, `not_extractionPred_three_one_six`, `decideReachableOfBound_eq_true_iff_reachable` |
| Sections 7–8: Main Theorem (Theorem 2, Remark 1) & Discussion | `Papers/arxiv-2602.06066/MainTheorem.lean` | `extractionSet_eq_powersOfTwo`, `not_isPRecognizable_reachabilitySet`, `not_definable_buchi_reachabilitySet`, `not_definable_buchiBase_reachabilitySet`, `not_definable_buchi_reachabilitySet_of_mulIndep`, `not_definable_buchiBase_collatzStep_reachability`, `exists_collatzFamily_pair_of_two_le` |

## Formalization Notes

- **Lemma 3 (Single visit, Section 5, `v3main.tex:252-257`, `arXiv:2602.06066v2`)**: The source statement reads *"Every value not in $C$ occurs exactly once in the orbit."* Literally quantified over all $v \notin C$, values outside $C$ that never enter the forward orbit of $x$ occur zero times rather than once (verified by the counterexample `Papers.arxiv_2602_06066.not_singleVisit_literal_of_mem_compl` at $q = 3$, $d = 1$, $s = 2$, $x = 2$, $v = 7 \notin C = \{1, 2\}$). Matching the proof (`v3main.tex:261-265`) and its application in Lemma 5 (`v3main.tex:296`), the formalization proves the sharp intended statement (`Papers.arxiv_2602_06066.single_visit_unique` and `Papers.arxiv_2602_06066.single_visit_existsUnique_of_reachable`: every value occurring in the forward orbit of $x$ outside $C$ occurs at a unique iterate index) alongside the transient/periodicity decomposition `Papers.arxiv_2602_06066.single_visit_transient`, and proves all downstream theorems from this sharp version.
