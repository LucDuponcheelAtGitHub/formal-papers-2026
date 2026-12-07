# Symmetry all the way down (`arXiv:2607.04887`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Symmetry all the way down*
- **Author(s)**: Ignacio Amores-Sesar, Christian Cachin, Simon Holmgaard Kamp, Juan Villacis
- **Copyright**: Copyright © 2026 Ignacio Amores-Sesar, Christian Cachin, Simon Holmgaard Kamp, Juan Villacis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04887 (`arXiv:2607.04887v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, examples, algorithms, lemmas, and corollaries of *Symmetry all the way down* (`arXiv:2607.04887`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing the upstream `Cslib.Distributed.ByzantineQuorum` (`QuorumSystem`, `QuorumSystem.IsAvailableFor`, `thresholdQuorums`) and `Cslib.Distributed.AsyncByzantine` (`Protocol`, `State`, `Action`, `AdmissibleRun`, `Reachable`) abstractions.

Every declaration lives inside `namespace Papers.arxiv_2607_04887` and is re-exported by [Papers/arxiv_2607_04887.lean](Papers/arxiv_2607_04887/).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [SymmetricQuorum.lean](Papers/arxiv_2607_04887/SymmetricQuorum.lean) | Section 2: downward closure $\mathcal{A}^*$, bijective complement $\overline{\mathcal{S}}$, canonical quorum/fail-prone duality, minimization, Definition 2.1, Definition 2.2 ($Q^3$), Lemma 2.1 (`lem:canon`), and bridge to `IsThresholdDisseminationQuorumSystem`. |
| [AsymmetricTrust.lean](Papers/arxiv_2607_04887/AsymmetricTrust.lean) | Section 3: asymmetric fail-prone and quorum systems, Definition 3.1 (`def:abqs`), kernels $\mathcal{K}_i$, Definition 3.2 (`def:b3`), ABQS existence iff $B^3(\mathbb{F})$, foreseeing faults, Definition 3.3 (`def:depth`), maximal depth `maxDepth`, and the symmetric depth $0 / \infty$ dichotomy. |
| [Compiler.lean](Papers/arxiv_2607_04887/Compiler.lean) | Section 4 & Section 5.1: $\mathcal{F}[d]$ (Definition 4.1), compilers $\mathcal{C}[d]$ (Definition 4.2), Algorithm 1 (`expandList`) and $\mathcal{DC}$ (Definition 4.3), Lemma 4.3 (`lem:q-always-k`), Corollary 4.1 (`lem:d1-intersect`), Lemma 4.1 (`lem:asym-collapse-d2`), Lemma 4.2 (`lem:d2-compiler-valid`), Lemma 4.4 (`lem:d1-compiler-impossible`) for all $\lvert P \rvert \ge 3$ with sharp converse for $\lvert P \rvert \le 2$, and the Section 5.1 on-the-fly $2n$-query inclusion check. |
| [Examples.lean](Papers/arxiv_2607_04887/Examples.lean) | Example 4.1 (`ex:1`): full 5-process verification ($B^3$, $\mathcal{F}[1]$ failing $Q^3$, exact depths at $\{p_3, p_4, p_5\}$, $\{p_4\}$, $\{p_5\}$, exact equality $\mathcal{F}[2] = \{\emptyset, \{p_4\}, \{p_5\}\}$, comparison with 4-out-of-5 `thresholdQuorums (Fin 5) 4`) and joint non-vacuity witnesses. |
| [Protocols.lean](Papers/arxiv_2607_04887/Protocols.lean) | Sections 3.1, 3.2, and 5: known- and unknown-quorums settings (Definitions 3.4–3.5), depth-characterized asymmetric consistent broadcast $\mathrm{CB}[d]$ (Definition 3.6), an authenticated-echo unknown-quorums realization of $\mathrm{CB}[1]$ (using Corollary 4.1), and known-quorums compilation of symmetric protocols at depth 2 (using Lemma 4.2). |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2607_04887` |
| :--- | :--- |
| Downward closure $\mathcal{A}^*$ (`main.tex:301`) | `downwardClosure`, `mem_downwardClosure_iff` |
| Definition 2.1 (`def:quorum`, `main.tex:349-365`) | `IsConsistentFor`, `IsSymmetricBQS`, `IsMinimalSymmetricBQS` |
| Definition 2.2 ($Q^3$, `main.tex:369-375`) | `SatisfiesQ3` |
| Bijective complement & canonical quorum (`main.tex:378`) | `bijectiveComplement`, `canonicalQuorum`, `canonicalFailProne` |
| Lemma 2.1 (`lem:canon`, `main.tex:380-385`) | `exists_isSymmetricBQS_iff_satisfiesQ3`, `exists_isMinimalSymmetricBQS_iff_satisfiesQ3`, `isSymmetricBQS_canonicalQuorum_of_satisfiesQ3`, `isMinimalSymmetricBQS_canonicalQuorum_of_satisfiesQ3` |
| Definition 3.1 (`def:abqs`, `main.tex:395-410`) | `AsymmetricFailProne`, `AsymmetricQuorum`, `IsAsymmetricBQS`, `IsMinimalAsymmetricBQS` |
| Kernels $\mathcal{K}_i$ (`main.tex:412`) | `IsKernel`, `kernels`, `mem_kernels_iff` |
| Definition 3.2 (`def:b3`, `main.tex:415-425`) & existence (`main.tex:414, 427`) | `SatisfiesB3`, `SatisfiesB3Quorum`, `exists_isAsymmetricBQS_iff_satisfiesB3`, `exists_isMinimalAsymmetricBQS_iff_satisfiesB3` |
| Definition 3.3 (`def:depth`, `main.tex:432-447`) | `HasDepth`, `hasDepth_succ_iff_exists_ge`, `HasInfiniteDepth`, `maxDepth`, `symmetric_hasDepth_dichotomy` |
| Definitions 3.4–3.5 (`def:known-quorums`, `def:unknown-quorums`, `main.tex:455-465`) | `KnownQuorumsProtocol`, `UnknownQuorumsProtocol`, `IsLocalQuorumProtocol`, `UnknownQuorumsProtocol.toKnownQuorumsProtocol_isLocal` |
| Definition 3.6 (`def:consistent-broadcast`, `main.tex:474-481`) | `SolvesAsymmetricCB`, `echoCBUnknownProtocol`, `solvesAsymmetricCB_echo_one` |
| Example 4.1 (`ex:1`, `main.tex:519-535`) | `example41Quorum`, `satisfiesB3Quorum_example41`, `example41_depthFailures_one_members`, `not_satisfiesQ3_example41_depthFailures_one`, `example41_depths_at_345`, `example41_maxDepth_at_p5`, `example41_infiniteDepth_at_p4`, `example41_depthFailures_two_eq`, `threshold4of5_tolerates_example41_depthFailures_two` |
| Definition 4.1 (`def:di-failures`, `main.tex:552-555`) | `depthFailures`, `mem_depthFailures_iff`, `depthFailures_anti` |
| Definition 4.2 ($\mathcal{C}[d]$, `main.tex:561-568`) | `QuorumCompiler`, `ImplementsCompiler`, `ImplementsMinimalCompiler`, `ImplementsUniversalCompiler` |
| Algorithm 1 & Definition 4.3 (`alg:compiler`, `def:s`, `main.tex:575-612`) | `expandList`, `expandQuorum`, `expandList_eq_expandQuorum`, `compilerDC`, `mem_compilerDC_iff` |
| Lemma 4.1 (`lem:asym-collapse-d2`, `main.tex:619-625`) | `satisfiesQ3_canonicalFailProne_compilerDC`, `satisfiesQ3_canonicalFailProne_compilerDC_of_satisfiesB3` |
| Lemma 4.2 (`lem:d2-compiler-valid`, `main.tex:627-634`) | `isSymmetricBQS_compilerDC_depthFailures_two`, `compilerDC_implements_C2`, `compilerDC_implements_universal_C2`, `minimizeQuorums_compilerDC_implements_minimal_C2` |
| Lemma 4.3 (`lem:q-always-k`, `main.tex:637-643`) | `sdiff_mem_kernels_of_hasDepth_one`, `exists_kernel_subset_sdiff_of_hasDepth_one` |
| Corollary 4.1 (`lem:d1-intersect`, `main.tex:646-649`) | `not_inter_subset_of_hasDepth_one` |
| Lemma 4.4 (`lem:d1-compiler-impossible`, `main.tex:663-669`) | `threeProcCounterexample`, `not_exists_compiler_C1_fin3`, `not_exists_compiler_C1_of_three_le_card`, `not_exists_universal_compiler_C1`, `exists_compiler_C1_of_card_le_two` |
| Section 5 known-quorums compilation (`main.tex:678`) | `SolvesSymmetricCB`, `compileSymmetricProtocol`, `compileSymmetricProtocol_solves_all_correct_depth_two`, `compileSymmetricProtocol_solvesAsymmetricCB_two` |
| Section 5.1 on-the-fly inclusion check (`main.tex:689-696`) | `filterParties`, `onTheFlyHasCompiledQuorum`, `onTheFlyHasCompiledQuorum_iff`, `onTheFlyEval`, `onTheFlyEval_spec` |

## Formalization Notes

During formalization of `arXiv:2607.04887`, three minor statement details were made explicit and verified with compiling witnesses under standard Lean axioms:

1. **Antichain minimality vs. canonical systems, Example 4.1, and $\mathcal{DC}$ (`main.tex:351, 384, 524, 580-612`).**
   Definition 2.1 (`main.tex:351`) requires that no quorum is contained in another, whereas Definition 4.2 (`main.tex:561-568`) and the proofs of Lemmas 4.1–4.4 use only Consistency and Availability. Under a literal antichain requirement:
   - The canonical quorum system $\overline{\mathcal{F}}$ (`main.tex:384`) is an antichain precisely when $\mathcal{F}$ itself is an antichain (`isAntichain_bijectiveComplement_iff`, `isMinimalSymmetricBQS_canonicalQuorum_of_satisfiesQ3`); for a non-antichain $\mathcal{F}$ satisfying $Q^3$, $\overline{\mathcal{F}}$ fails the antichain clause (`canonicalQuorum_not_isAntichain_of_non_antichain`), though minimizing $\overline{\mathcal{F}}$ always recovers a full antichain Byzantine quorum system (`exists_isMinimalSymmetricBQS_iff_satisfiesQ3`).
   - In Example 4.1 (`main.tex:524`), $\mathcal{Q}_1 = \{\{p_1, p_2\}, \{p_1, p_2, p_3, p_5\}\}$ contains $\{p_1, p_2\} \subsetneq \{p_1, p_2, p_3, p_5\}$ (`example41_q1_not_antichain`).
   - Algorithm 1 / $\mathcal{DC}$ (`main.tex:580-612`) can emit non-minimal supersets even when every local quorum system $\mathcal{Q}_i$ is a canonical antichain, as witnessed on the 3-of-4 threshold system over 4 processes (`compilerDC_not_antichain_fin4`). Passing the output through `minimizeQuorums` restores the antichain property while preserving Consistency, Availability (`minimizeQuorums_compilerDC_implements_minimal_C2`), and $Q^3(\mathcal{N})$ (`satisfiesQ3_canonicalFailProne_minimizeQuorums_compilerDC`).

2. **Standing canonical quorum assumption (`main.tex:427`).**
   Section 3 (`main.tex:427`) states as a standing assumption that all quorum systems are canonical ($\mathbb{Q} = \overline{\mathbb{F}}$) and defines $B^3$ for a quorum system via its associated canonical fail-prone system $\overline{\mathbb{Q}}$, while remarking that the results extend to non-canonical systems. As witnessed by `not_satisfiesQ3_compilerDC_of_noncanonical`, if $\mathbb{Q}$ is merely an arbitrary (non-canonical) asymmetric Byzantine quorum system for a $B^3$-satisfying $\mathbb{F}$, Lemma 4.1 ($Q^3(\overline{\mathcal{DC}(\mathbb{Q})})$) can fail; under the paper's standing canonical convention (`SatisfiesB3Quorum ℚ`), Lemmas 4.1–4.3 and Corollary 4.1 all hold unconditionally.

3. **Filtered party set in Section 5.1 (`main.tex:691`).**
   Step 1 of the on-the-fly quorum inclusion check (`main.tex:691`) inspects every party $p \in \mathcal{P}$ for a local quorum contained in $M$, then writes "Let $M' \subseteq M$ denote the parties that pass this check." A party $p \notin M$ can still possess a local quorum contained in $M$ (including in Example 4.1 itself for $p_4$ and $M = \{p_1, p_2, p_3, p_5\}$), and intersecting $M'$ with $M$ causes Step 2 to miss valid compiled quorums even on a canonical $B^3$-satisfying 4-process system (`restrictedFilterParties_incomplete`). Keeping $M' = \{p \in \mathcal{P} \mid \exists Q \in \mathcal{Q}_p,\, Q \subseteq M\}$ (`filterParties ℚ M`) yields an exact equivalence with $\exists S \in \mathcal{DC}(\mathbb{Q}),\, S \subseteq M$ (`onTheFlyHasCompiledQuorum_iff`) using $2n$ single-party quorum-inclusion queries (`onTheFlyEval_spec`).
