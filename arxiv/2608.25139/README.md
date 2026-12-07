# Path Abstraction for Markov Reward Models (`arXiv:2608.25139`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arnd Hartmanns and Robert Modderman, *"Path Abstraction for Markov Reward Models"* (`arXiv:2608.25139`), formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2608_25139`.

## Source & Attribution

- **Title**: *Path Abstraction for Markov Reward Models*
- **Author(s)**: Arnd Hartmanns, Robert Modderman
- **Copyright**: Copyright © 2026 Arnd Hartmanns, Robert Modderman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.25139 (`arXiv:2608.25139v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Structure

All definitions, lemmas, theorems, remarks, and concrete examples in `main.tex` are formalized and proved unconditionally under standard Lean axioms, building on Mathlib's `Language`, `InformationTheory.IsPrefixFree`, `Matrix.rowStochastic`, nonsingular matrix inversion, and infinite-sum libraries. In Lean 4, the free monoid `S⁺` is represented via `List S` with empty-list totalization `prob [] = 0` and `reward [] = 0` (matching the standard convention with no effect on `S⁺`), and all infinite series in Theorems 3–5 and Lemmas 3–4 are proved unconditionally absolutely summable (including for arbitrary real-valued rewards `R : S⁺ → ℝ`) via an elementary uniform geometric row-sum contraction of the substochastic submatrix `T` on reaching states `U` (`Submatrix.lean`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_25139.lean` | Root umbrella exporting all modules of the formalization. |
| `Papers/arxiv_2608_25139/Languages.lean` | Section 2.1: free monoid languages, path concatenation, prefix-minimal parts, prefix codes, factor occurrences, reduction operator `red`, and Theorems 1–2. |
| `Papers/arxiv_2608_25139/MarkovRewardModel.lean` | Sections 2.2–2.3: classical and free-monoid DTMCs, Markov chains, and MRMs; canonical bijections (`equivClassical`); probability mass of languages; reachability probability and expected reward queries. |
| `Papers/arxiv_2608_25139/Submatrix.lean` | Boundary sets (`inputStates`, `outputStates`, `reachingStates`, `oneStepReachingStates`, `keptStates`), restricted matrix `T`, geometric row-sum contraction, invertibility and Neumann series for `Q = (1 - T)⁻¹`, and unconditional absolute summability of reward series. |
| `Papers/arxiv_2608_25139/PathAbstraction.lean` | Sections 3–4: Markov chain and MRM path abstraction, well-definedness (Theorem 3), Lemma 1, monotonic absorption for Markov chains and MRMs (Theorem 4), and isolated-state invariance. |
| `Papers/arxiv_2608_25139/ExpectedVisits.lean` | Section 5 & Appendix A: PMC bridge, 2-state reward formula (Lemma 2), single-entry transition matrices `T_{ij}`, walk-language matrix identities for `T^a T_{ij} T^b` and `Q`, and the linear-algebra probability formula. |
| `Papers/arxiv_2608_25139/NumericalRecipe.lean` | Section 5: expected visiting times `evt_{ij}` and `evt_{ij}^{(l)}`, expected-reward decomposition (Lemma 3), probability-mass characterization of EVTs (Lemma 4), and the main numerical recipe (Theorem 5). |
| `Papers/arxiv_2608_25139/Examples.lean` | Section 2.1 word examples, the Figure 1 8-state MRM `ℳ` and sequential abstractions `ℳ₁`, `ℳ₁₂`, `ℳ₁₂₃`, counterexample refinement (`s₁ s₂ s₃ s₇`), and joint non-vacuity witnesses. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_25139`) |
| :--- | :--- |
| Def. 1 (`def:free-monoid-languages`, L222) | `Language α`, `letterLang`, `allLetters` |
| Def. 2 (`def:path-concatenation`, L236) | `tailLang`, `pathConcat` |
| Def. 3 (prefix / strict prefix, L243) | `List.IsPrefix`, `IsStrictPrefix` |
| Def. 4 (language powers, Kleene star/plus, L249) | `Language.kstar`, `kplus` |
| Def. 5 (`def:prefix-minimal-part`, L255) | `prefixMin`, `IsPrefixCode`, `isPrefixCode_iff_isPrefixFree` |
| Def. 6 (factor, L261) | `List.IsInfix` |
| Def. 7 (`def:factor-occurrences`, L265) | `factorOcc`, `factorOcc_pos_iff_isInfix`, `sum_factorOcc_singleton` |
| Ex. 1 (factor occurrences, L273) | `example_factorOcc_aabab`, `example_factorOcc_aaabaababb`, `factorOcc_nil_right`, `factorOcc_pos_of_isPrefix`, `factorOcc_replicate` |
| Def. 8 (reduction operator `red`, L279) | `red`, `redPreimage` |
| Ex. 2 (`red` examples, L295) | `example_red_aPlus_bc`, `example_red_mapping`, `red_empty` |
| Ex. 3 (`ex:red-2state-char`, L302) | `redPreimage_pair`, `prefixMin_redPreimage_pair` |
| **Theorem 1** (`thm:inverse-images-red-perp-star`, L309) | `pathConcat_prefixMin_redPreimage`, `prefixMin_redPreimage_le_right`, `prefixMin_redPreimage_le_left` |
| **Theorem 2** (`thm:inverse-images-red-union`, L326) | `prefixMin_redPreimage_eq_biSup`, `pairwiseDisjoint_prefixMin_redPreimage`, `redUnionEquiv` |
| Def. 9 (`def:DTMC`, L339) | `DTMC`, `DTMC.trans_mem_rowStochastic` |
| Def. 10 (`def:Markov-chain`, L346) | `ClassicalMarkovChain`, `ClassicalMarkovChain.IsTransition`, `ClassicalMarkovChain.IsPath`, `ClassicalMarkovChain.pathProb` |
| Def. 11 (`def:Markov-chain-free-monoid`, L361) | `MarkovChain`, `MarkovChain.probMass` (`eq:prob-mass`) |
| Def. 12 (`def:MRM`, L371) | `MRM`, `ClassicalMRM` |
| Rem. 1 (`rem:correspondence-free-monoid-classical`, L380) | `MarkovChain.equivClassical`, `MRM.equivClassical` |
| Sec. 2.3 PMC queries (`sec:PMC`, L387) | `MarkovChain.absorbingStates`, `MarkovChain.reachProb`, `MRM.expectedReward` |
| Def. 13 (`def:Markov-chain-path-abstr`, L411) | `MarkovChain.inputStates`, `MarkovChain.keptStates`, `abstrProb`, `MarkovChain.pathAbstr` |
| Def. 14 (`def:MRM-path-abstr`, L429) | `abstrReward`, `MRM.pathAbstr` |
| Fig. 1 & Ex. 4–5 (L444–659) | `figOneMRM`, `figOneM1`, `figOneM12`, `figOneM123`, `figOne_reachProb_s7`, `figOne_expectedReward_total`, `figOneM12_counterexample` |
| **Theorem 3** (`thm:well-defined`, L673) | `pathAbstr_well_defined`, `abstrProb_isMarkovChain` |
| **Lemma 1** (`lem:spades`, L711) | `probMass_redPreimage_eq_zero_of_not_kept` |
| **Theorem 4** (`thm:MRM-monab`, L722) | `MRM.pathAbstr_monab`, `MarkovChain.pathAbstr_monab` |
| Rem. 2 (isolated states, L768) | `MarkovChain.IsIsolated`, `MRM.pathAbstr_insert_isolated`, `figOneM123_eq_fullAbstr` |
| **Lemma 2** (`lem:R'-2state`, L800) | `MRM.pathAbstr_reward_pair`, `MRM.pathAbstr_reward_pair_of_not_mem`, `MRM.pathAbstr_reward_pair_of_input_output` |
| Submatrix `T`, `T_{ij}`, `Q = (1 - T)⁻¹` (L816–820) | `MarkovChain.subTransMatrix`, `MarkovChain.singleTransMatrix`, `MarkovChain.isUnit_one_sub_subTransMatrix`, `MarkovChain.fundamentalMatrix`, `MarkovChain.hasSum_pow_fundamentalMatrix` |
| **Theorem 5** (`thm:main-num-result`, L823) | `MRM.prob_mul_reward_pathAbstr_eq_matrix_formula`, `MRM.prob_mul_reward_pathAbstr_eq_matrix_formula_filtered` |
| **Lemma 3** (`lem:rew-ito-evt`, L844) | `MarkovChain.evt`, `MRM.prob_mul_reward_pathAbstr_eq_sum_evt` |
| **Lemma 4** (`lem:evts-ito-prob-masses`, L864) | `MarkovChain.evtLen`, `MarkovChain.evt_eq_tsum_evtLen`, `MarkovChain.evtLen_eq_sum_probMass`, `MarkovChain.evt_eq_cases` |
