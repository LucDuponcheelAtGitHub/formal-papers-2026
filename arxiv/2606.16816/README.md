# Verification of Stochastic Dominance Envy-Freeness in Time Proportional to Input Size (`arXiv:2606.16816`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kui-Wang Choi, *Verification of Stochastic Dominance Envy-Freeness in Time Proportional to Input Size* (`arXiv:2606.16816`).

## Source & Attribution

- **Title**: *Verification of Stochastic Dominance Envy-Freeness in Time Proportional to Input Size*
- **Author(s)**: Kui-Wang Choi
- **Copyright**: Copyright © 2026 Kui-Wang Choi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16816 (`arXiv:2606.16816v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies the verification problem for Stochastic Dominance Envy-Freeness (SD-EF) and Stochastic Dominance Envy-Freeness up to one good (SD-EF1) for indivisible goods under weak total-ordering preferences (total preorders permitting indifferences). It gives an $\mathcal{O}(nm)$-time verification algorithm (linear in the size of the $n \times m$ preference matrix) using a precomputed item-ownership array `gets`, lazy per-agent timestamping (`dirty`/`count`), and a running maximum counter `ptr`.

This formalization verifies all definitions, lemmas, observations, examples, the loop invariant, functional correctness of Algorithm 1, and a complete 24-register, multiplication-free Word RAM implementation proving Theorem 1 in both `Basis.standard` and `Basis.additive` under `CslibFrontier.Computability.WordRAM`.

## Upstream Library Reuse

- `CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`: reuses `BundleAllocation`, `BundleAllocation.IsComplete`, `BundleAllocation.ofAssignment`, and `AdditiveValuation`.
- `CslibFrontier.GameTheory.RandomAssignment.Basic`: bridges `SDDominates` under strict rankings directly to `Cslib.GameTheory.RandomAssignment.SDDominates` (`sdDominates_ofPerm_iff_randomAssignment`).
- `CslibFrontier.Computability.WordRAM.{Defs,Time,Allocation,Notation,MapOp,CountingLoop,Structured,SymbolicExec}`: implements Algorithm 1 as a formal Word RAM program and proves `UniformLinearTime` and `DecidesInTime` over both `Basis.standard` and `Basis.additive`.

## Modules

| Module | Summary |
| --- | --- |
| `Papers.arxiv_2606_16816` | Package entrypoint exporting all submodules. |
| `Papers.arxiv_2606_16816.Defs` | Weak total-ordering preferences (`WeakPreference`), ordered preference rows (`OrderedWeakPreference`), stochastic dominance (`SDDominates`, Definition 1, Abel-summation characterization over nonnegative additive valuations), SD-EF (`IsSDEF`, Definition 2), SD-EF1 (`IsSDEF1`, Definition 3, plus unguarded `IsSDEF1Literal`), and complete instances (`VerificationInstance`, `NonemptyInstance`). |
| `Papers.arxiv_2606_16816.Lemmas` | Lemma 1 (counterexample to the arbitrary-good wording and sharp earliest-violation repair), Lemma 2 (counterexample to the typographical double negation and sharp most-preferred-removal characterization), Observation 1, and Examples 1–3. |
| `Papers.arxiv_2606_16816.Algorithm` | Functional model of Algorithm 1 (`initAgentState`, `innerStep`, `runInner`, `finalizeAgent`, `runAgent`, `runOuter`, `verifyAllocation`), Invariant 1 (`InnerLoopInvariant`, `invariant1_holds`), exact SD-EF / SD-EF1 correctness (`verifyAllocation_sdef_iff`, `verifyAllocation_sdef1_iff`), and signed-vs-unsigned `ptr` equivalence (`ptr_nat_eq_int_check`). |
| `Papers.arxiv_2606_16816.Encoding` | Flat word encoding `encodeInstance` of length `2 + n + m + 2nm`, exact random-access lookup lemmas, and logarithmic word-width fit bounds (`fits_maxWorkWord_of_logWidth4`, `fits_maxWorkWord_of_nonempty`). |
| `Papers.arxiv_2606_16816.WordRAM` | 24-register multiplication-free structured Word RAM program (`verifyCode`, `verifyCodeAdditive`), `verifyCodeAdditive_mapOp`, and symbolic execution proof (`verifyCode_answers`, at most `31nm + 42n + 12m + 36` instructions). |
| `Papers.arxiv_2606_16816.Theorem1` | Theorem 1 in `UniformLinearTime` for input size `nm + n + m` (`theorem1_sdef_uniformLinearTime`, `theorem1_sdef1_uniformLinearTime`) and literal $\mathcal{O}(nm)$ time on nonempty instances (`theorem1_sdef_time_nm`, `theorem1_sdef1_time_nm`, `theorem1_sdef_time_nm_additive`, `theorem1_sdef1_time_nm_additive`), plus non-degenerate Word RAM witnesses (`nonvacuity_example2_wordRAM`, `nonvacuity_example3_wordRAM`, `nonvacuity_weak_sdef_wordRAM`). |

## Coverage of Paper Results

All declarations live in `namespace Papers.arxiv_2606_16816`.

| Paper Item | Source Location (`arXiv:2606.16816`) | Lean Declaration(s) |
| --- | --- | --- |
| Definition 1 (Stochastic Dominance) | `main.tex:168-175` | `SDDominates`, `sdDominates_ofPerm_iff_randomAssignment`, `sdDominates_iff_forall_nonneg_additive` |
| Definition 2 (SD-EF) | `main.tex:177-179` | `IsSDEF`, `VerificationInstance.IsSDEF` |
| Definition 3 (SD-EF1) | `main.tex:183-185` | `IsSDEF1`, `IsSDEF1Literal`, `isSDEF1_iff_sdDominates_or_exists`, `isSDEF1_iff_isSDEF1Literal`, `isSDEF1_literal_empty_bundle_counterexample` |
| Example 1 (SD-EF counterexample) | `main.tex:196-210` | `example1Alloc`, `example1_agent0_dominates`, `example1_not_sdef` |
| Lemma 1 (Earliest violation ownership) | `main.tex:217-241` | `lemma1_literal_counterexample`, `lemma1_first_violation`, `lemma1_exists_mem_other` |
| Lemma 2 (Most-preferred good removal) | `main.tex:248-257` | `lemma2_literal_counterexample`, `sdDominates_sdiff_of_most_preferred`, `lemma2_most_preferred_removal`, `sdDominates_erase_most_preferred_iff` |
| Observation 1 (Maximum counter equivalence) | `main.tex:274-278` | `observation1_max_counter`, `observation1_prefix_violation_iff_max` |
| Theorem 1 ($\mathcal{O}(nm)$ verification) | `main.tex:288-327` | `verifyCode_answers`, `theorem1_sdef_uniformLinearTime`, `theorem1_sdef1_uniformLinearTime`, `theorem1_sdef_time_nm`, `theorem1_sdef1_time_nm`, `theorem1_sdef_time_nm_additive`, `theorem1_sdef1_time_nm_additive` |
| Invariant 1 (Inner-loop counter invariant) | `main.tex:295-316` | `InnerLoopInvariant`, `runInner_invariant`, `invariant1_holds` |
| Algorithm 1 (`SDEF1Verification`) | `main.tex:362-412` | `verifyAllocation`, `verifyAllocation_sdef_iff`, `verifyAllocation_sdef1_iff`, `verifyCode`, `verifyCodeAdditive` |
| Example 2 (SD-EF1 positive trace) | `main.tex:416-468` | `example2Alloc`, `example2Alloc_isComplete`, `example2_is_sdef1`, `nonvacuity_example2_wordRAM` |
| Example 3 (SD-EF1 negative trace) | `main.tex:470-486` | `example3Alloc`, `example3Alloc_isComplete`, `example3_not_sdef1`, `nonvacuity_example3_wordRAM` |

## Formalization Notes

Three minor wording issues in the source preprint (`arXiv:2606.16816`) were clarified and repaired while preserving all downstream proofs and the full statement of Theorem 1:

1. **Lemma 1 (`lem:1`, `main.tex:217-225`, `arXiv:2606.16816`)**: The stated wording asserts that for *any* good $g \in M$ violating $|\{g' \succeq_i g\} \cap A_i| < |\{g' \succeq_i g\} \cap A_j|$, one necessarily has $g \in A_j$ (and $g \notin A_i$). This does not hold for arbitrary violating goods: with $n = 2$, $m = 3$, strict preference $g_0 \succ g_1 \succ g_2$, and complete nonempty bundles $A_0 = \{g_2\}$, $A_1 = \{g_0, g_1\}$, the violation occurs at $g = g_2 \in A_0$ (`Papers.arxiv_2606_16816.lemma1_literal_counterexample`). The proof in `main.tex:231-232` actually argues for a *most preferred* (earliest) violating good $g$, where the conclusion holds verbatim (for weak total orders, some $g' \sim_i g$ lies in $A_j$ and no $g'' \succ_i g$ violates the prefix inequality). Both the sharp earliest-violation statement (`Papers.arxiv_2606_16816.lemma1_first_violation`) and the existential consequence (`Papers.arxiv_2606_16816.lemma1_exists_mem_other`) are formalized and suffice for all downstream arguments.
2. **Lemma 2 (`lem:2`, `main.tex:248-254`, `arXiv:2606.16816`)**: Line 251 contains a typographical double negation, stating that if $A_i \nsucceq_i^{\mathrm{SD}} A_j \setminus \{g\}$ for a most preferred good $g \in A_j$, then $\nexists g' \in A_j$ with $A_i \nsucceq_i^{\mathrm{SD}} A_j \setminus \{g'\}$ (which is immediately refuted by taking $g' = g$, formalized in `Papers.arxiv_2606_16816.lemma2_literal_counterexample`). The intended conclusion $\nexists g' \in A_j$ with $A_i \succeq_i^{\mathrm{SD}} A_j \setminus \{g'\}$—equivalently, SD-EF1 for pair $(i, j)$ holds if and only if removing a most preferred good of $A_j$ achieves stochastic dominance—holds for all weak total orders and is formalized in `Papers.arxiv_2606_16816.lemma2_most_preferred_removal` and `Papers.arxiv_2606_16816.sdDominates_erase_most_preferred_iff`.
3. **Definition 3 (`main.tex:183-185`, `arXiv:2606.16816`)**: The literal wording writes "$\forall i, j \in N,\; \exists g \in A_j$ such that $A_i \succeq_i^{\mathrm{SD}} A_j \setminus \{g\}$" without explicitly guarding the case $A_j = \emptyset$ (or $A_i \succeq_i^{\mathrm{SD}} A_j$). Without that guard, any allocation containing an empty bundle—including the paper's own motivating two-agent, one-good allocation in `main.tex:135`—is vacuously rejected (`Papers.arxiv_2606_16816.isSDEF1_literal_empty_bundle_counterexample`), whereas Algorithm 1 accepts it. The formalization adopts the standard SD-EF1 definition `Papers.arxiv_2606_16816.IsSDEF1` (requiring either $A_j = \emptyset$ or $\exists g \in A_j,\; A_i \succeq_i^{\mathrm{SD}} A_j \setminus \{g\}$, matching Algorithm 1 for every complete allocation) and proves that it coincides with the unguarded literal wording `Papers.arxiv_2606_16816.IsSDEF1Literal` whenever every agent receives a nonempty bundle (`Papers.arxiv_2606_16816.isSDEF1_iff_isSDEF1Literal`).
