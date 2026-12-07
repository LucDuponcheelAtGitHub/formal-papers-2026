# Faux Determinism (`lipics-ccc-2026-39`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2026.39`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Faux Determinism* by Shalev Ben-David and M. H. Ebtehaj.

## Source & Attribution

- **Title**: *Faux Determinism*
- **Author(s)**: Shalev Ben-David, M. H. Ebtehaj
- **Copyright**: Copyright © Shalev Ben-David, M. H. Ebtehaj (retained under CC BY 4.0).
- **Source**: `lipics-ccc-2026-39`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.39; LIPIcs CCC 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 26 definitions, constructions, lemmas, propositions, claims, theorems, and corollaries of `main.tex` are formalized and proved on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in Lean 4 under `namespace Papers.lipics_ccc_2026_39` across `Papers/lipics_ccc_2026_39/*.lean`.

**Numbering convention**: In `main.tex`, each statement carries the published paper's sequential display number (Items 1–26, e.g., Theorem 5, Lemma 6, Lemma 7, Theorem 15, Proposition 21) in its optional bracketed title, while LaTeX assigns separate per-environment compiled counters (e.g., Theorem 1, Lemma 5, Lemma 6, Theorem 2, Proposition 2). Lean declaration names follow the published paper's sequential display numbering; both the paper display number and the compiled `main.tex` counter are listed in the Item-by-Item Mapping below to avoid ambiguity (in particular, paper Theorem 5 vs. compiled Theorem 5 / paper Theorem 26, and paper Lemma 7 vs. compiled Lemma 7 / paper Lemma 13).

## Modules

- `Papers/lipics_ccc_2026_39/Defs.lean`: Search relations, classical and quantum faux-determinism (`IsFauxDet`, `IsQuantumFauxDet`), complexity classes (`InFNP`, `InFBPP`, `InPseudoP`, `InFauxP`, `InQFauxP`), `FIND1_n` (`findOneRel`), and partial block sensitivity (`partialBlockSensitivityAt`).
- `Papers/lipics_ccc_2026_39/PseudoDetAmplification.lean`: Majority-vote amplification of constant-error pseudodeterministic decision trees (`majorityRandDTree`, `isPseudoDetSolver_majority`).
- `Papers/lipics_ccc_2026_39/BasicObservations.lean`: Lemmas 1–4 (`FauxP ⊆ FBPP`, separation via `FIND1`, non-verifiable `¬ InFNP` parity separation, `PseudoP ⊆ FauxP`) and non-vacuity witnesses (`exists_nontrivial_isFauxDet`, `exists_nontrivial_isQuantumFauxDet`, `exists_nontrivial_hasVerifierDepth_and_randSolver`, `exists_nontrivial_inFauxP_and_inQFauxP`).
- `Papers/lipics_ccc_2026_39/TreeLabels.lean`: Complete binary tree labels `{0,1}^r *^{d-r}`, lexicographic in-order rank, and Proposition 12(i) (compiled Proposition 1(i)).
- `Papers/lipics_ccc_2026_39/TreeOfORs.lean`: Tree of ORs (Definition 11 / compiled Definition 4), Proposition 12(ii)–(iii) (compiled Proposition 1(ii)–(iii)), 1-prefixes (Claim 14 / compiled Claim 1), and the Hybrid Lemma (Lemma 13 / compiled Lemma 7).
- `Papers/lipics_ccc_2026_39/ClassicalSecurity.lean`: Classical security of the Tree of ORs (Theorem 15 / compiled Theorem 2 counterexample and sharp `(2^d - 1, d * 2^(d - w))` bound) and Corollary 16 (compiled Corollary 1, `FIND1` in `FauxP`).
- `Papers/lipics_ccc_2026_39/PartialConverse.lean`: Partial converse (Proposition 21 / compiled Proposition 2 counterexample, output-querying `2^(t + 1)` bound, and unconditional `2^(t + 2)` repair) and Lemma 7 (compiled Lemma 6).
- `Papers/lipics_ccc_2026_39/QuantumSecurity.lean`: Algorithm 1 (`simTreeEval`), hybrid state distance bounds (Claim 18 / compiled Claim 2, Claim 19 / compiled Claim 3), Theorem 17 (compiled Theorem 3), and Corollary 20 (compiled Corollary 2).
- `Papers/lipics_ccc_2026_39/VerifiableAmplification.lean`: Amplification by sampling `O(n)` trees (Lemma 23 / compiled Lemma 8) and classical/quantum composition reductions (Theorem 22 / compiled Theorem 4 building blocks).
- `Papers/lipics_ccc_2026_39/VerifiableSearch.lean`: Theorem 22 (compiled Theorem 4), Corollary 24 (compiled Corollary 3, `FNP ∩ FBPP ⊆ FauxP ∩ QFauxP`), Theorem 5 (compiled Theorem 1), and unconditional non-total multi-output promise witnesses (`findOneOptRel_inFNP_and_inFBPP`, `findOneOptRel_hasVerifierDepth_and_randSolver`).
- `Papers/lipics_ccc_2026_39/Sensitivity.lean`: `findBS^s` (Definition 25 / compiled Definition 5), direct block-sensitivity lower bound for `FIND1`, Theorem 26 (compiled Theorem 5), and Lemma 6 (compiled Lemma 5).

## Formalization Notes

1. **Theorem 15 (compiled as Theorem 2 in `main.tex:233`) query threshold**: The literal statement asserts `(2^d, d * 2^(d - w))`-faux-determinism for the Tree of ORs, whereas under Definition 8 (compiled as Definition 1, `< q` queries) the proof analyzes adversaries making `q ≤ 2^d - 1` queries (requiring `< 2^d - 1` queries for `q` to index the `2^d - 1` internal blocks). At `n = 10`, `w = 3`, `d = 1`, `theorem_15_counterexample` exhibits a 1-query deterministic adversary (`< 2^1 = 2`) refuting `treeOfORsDist 10 3 1` with probability `1/3 > 1/4 = 1 * 2^(1 - 3)`. `theorem_15_sharp` and `theorem_15` establish the sharp repaired `(2^d - 1, d * 2^(d - w))` bound matching Theorem 17 (compiled as Theorem 3), preserving Corollary 16 (compiled as Corollary 1) and all downstream results.
2. **Proposition 21 (compiled as Proposition 2 in `main.tex:312`) output-querying condition and exponent**:
   - Without assuming that every tree `T` in the support of `𝒯_n` queries its output coordinate `T[0^n]` on `0^n`, `prop_21_counterexample` constructs a uniform distribution over depth-1 trees at `n = 4, t = 1, k = 1` with error at most `1/6 < 1 - e^{-1/4}`, refuting the `2^(t + 1)` exponent for arbitrary depth-`t` trees.
   - `prop_21_of_queries_output` proves the exact `2^(t + 1)` bound under the output-querying condition (for even `n ≥ 4 t^2`), and `prop_21_exists_adversary` / `prop_21` prove the unconditional sharp bound with exponent `2^(t + 2)` for all `n ≥ 4 (t + 1)^2` (since inserting `T[0^n]` increases the fixed zero-set size from `t` to at most `t + 1`).
3. **Lemma 7 (compiled as Lemma 6 in `main.tex:100`) explicit sub-quadratic depth hypothesis**: While the informal introduction statement omits an explicit upper bound on `t` relative to `n` (at `t = n`, a deterministic algorithm solves `FIND1_n` with zero error), `lemma_7` supplies the explicit sub-quadratic depth hypothesis `8 * (t + 1)^2 ≤ n`, matching the `t = O(√n)` regime of Proposition 21 (compiled as Proposition 2 in `main.tex:312`), and constructs a deterministic adversary making fewer than `2^(t + 1)` queries with success probability at least `1/2`.
4. **Algorithm 1 partial simulation (`main.tex:278`)**: For the quantum hybrid states `|ψ_q^k⟩`, defining the partially simulated tree `T^k` via traversal to the first `k` internal blocks (`simTreeEval`) ensures `simTreeEval_eq_evalTreeOfORs` (`T^k[x] = T[x]` whenever the reached leaf satisfies `ℓ_T(x) ≤ ⟨k⟩`), making `claim_18_i`, `claim_18_ii` (Claim 18 / compiled Claim 2), `claim_19` (Claim 19 / compiled Claim 3), and `theorem_17` (Theorem 17 / compiled Theorem 3) hold verbatim.

## Item-by-Item Mapping

| Paper Display Item | Compiled TeX Item | Location | Lean 4 Declaration(s) |
| :--- | :--- | :--- | :--- |
| Lemma 1 | Lemma 1 | `main.tex:17` | `isRandSolver_of_isFauxDet`, `inFBPP_of_inFauxP` (`BasicObservations.lean`) |
| Lemma 2 | Lemma 2 | `main.tex:30` | `lemma_2_rand_not_fauxDet` (`BasicObservations.lean`) |
| Lemma 3 | Lemma 3 | `main.tex:46` | `lemma_3_zero_query_rand`, `lemma_3_one_query_refutation`, `lemma_3_asymptotic` (`BasicObservations.lean`) |
| Lemma 4 | Lemma 4 | `main.tex:65` | `isFauxDet_of_isPseudoDetSolver`, `inFauxP_of_negl_pseudoDet`, `inFauxP_of_inPseudoP` (`BasicObservations.lean`); `isPseudoDetSolver_majority` (`PseudoDetAmplification.lean`) |
| Theorem 5 | Theorem 1 | `main.tex:82` | `theorem_5`, `theorem_5_quantitative` (`VerifiableSearch.lean`) |
| Lemma 6 | Lemma 5 | `main.tex:92` | `lemma_6`, `exists_omegaPolyLog_littleOSqrt` (`Sensitivity.lean`) |
| Lemma 7 | Lemma 6 | `main.tex:100` | `lemma_7` (`PartialConverse.lean`) |
| Definition 8 | Definition 1 | `main.tex:113` | `IsFauxDet`, `InFauxP` (`Defs.lean`) |
| Definition 9 | Definition 2 | `main.tex:126` | `XorReg`, `QuantumAdversary`, `IsQuantumFauxDet`, `InQFauxP` (`Defs.lean`) |
| Definition 10 | Definition 3 | `main.tex:146` | `findOneRel` (`Defs.lean`) |
| Definition 11 | Definition 4 | `main.tex:160` | `TreeLabel`, `TreeOfORsConfig`, `evalTreeOfORs`, `toDTree`, `treeOfORsDist` (`TreeOfORs.lean`) |
| Proposition 12 | Proposition 1 | `main.tex:173` | `prop_12_between_leaves`, `prop_12_internal_between`, `prop_12_block_eq`, `prop_12_opt_isNone_iff`, `prop_12_output_mem_and_true`, `prop_12_lastOneNode_iff` (`TreeOfORs.lean`) |
| Lemma 13 | Lemma 7 | `main.tex:198` | `lemma_13`, `lemma_13_zpow` (`TreeOfORs.lean`) |
| Claim 14 | Claim 1 | `main.tex:209` | `IsOnePrefix`, `claim_14`, `claim_14_idx` (`TreeOfORs.lean`) |
| Theorem 15 | Theorem 2 | `main.tex:233` | `theorem_15_counterexample`, `theorem_15_sharp`, `theorem_15` (`ClassicalSecurity.lean`) |
| Corollary 16 | Corollary 1 | `main.tex:252` | `cor_16`, `cor_16_polylog`, `cor_16_inFauxP`, `findOneOptRel_inFauxP` (`ClassicalSecurity.lean`) |
| Theorem 17 | Theorem 3 | `main.tex:268` | `theorem_17` (`QuantumSecurity.lean`) |
| Claim 18 | Claim 2 | `main.tex:276` | `claim_18_i`, `claim_18_ii` (`QuantumSecurity.lean`) |
| Claim 19 | Claim 3 | `main.tex:285` | `claim_19` (`QuantumSecurity.lean`) |
| Corollary 20 | Corollary 2 | `main.tex:296` | `cor_20`, `cor_20_polylog` (`QuantumSecurity.lean`) |
| Proposition 21 | Proposition 2 | `main.tex:312` | `prop_21_counterexample`, `prop_21_of_queries_output`, `prop_21_exists_adversary`, `prop_21` (`PartialConverse.lean`) |
| Theorem 22 | Theorem 4 | `main.tex:333` | `theorem_22_classical`, `theorem_22_quantum` (`VerifiableAmplification.lean`), `theorem_22` (`VerifiableSearch.lean`) |
| Lemma 23 | Lemma 8 | `main.tex:346` | `lemma_23_exists_tuple`, `lemma_23` (`VerifiableAmplification.lean`) |
| Corollary 24 | Corollary 3 | `main.tex:370` | `cor_24_quasipoly`, `cor_24` (`VerifiableSearch.lean`) |
| Definition 25 | Definition 5 | `main.tex:380` | `findBSRel`, `findBSSuccessProb`, `SolvesFindBS` (`Sensitivity.lean`) |
| Theorem 26 | Theorem 5 | `main.tex:388` | `solvesFindOne_partialBlockSensitivity_cube_ge`, `theorem_26`, `theorem_26_not_solvesFindBS`, `theorem_26_superpoly` (`Sensitivity.lean`) |
