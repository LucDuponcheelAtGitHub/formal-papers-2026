# The Greedy 3-Sumfree Sequence $S_{1,g,g+1}$ (`arXiv:2606.17447`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Orion Shtrezi, *"The greedy 3-sumfree sequence $S_{1,g,g+1}$"* (`arXiv:2606.17447`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axioms or unproven hypotheses.

## Formalization Notes

- **Paper**: Orion Shtrezi, *The greedy 3-sumfree sequence $S_{1,g,g+1}$*, `arXiv:2606.17447` (`greedy_3_sumfrree_conj16.tex`).

### 1. Nonnegativity condition $z \ge 0$ in Theorem 1 (Eq. (1)) and Section 2

- **Source location**: `greedy_3_sumfrree_conj16.tex`, Theorem 1 (Eq. (1), lines 37–46) and Section 2 (lines 89–92), in `arXiv:2606.17447`.
- **Note**: Eq. (1) originates from Conjecture 16 of Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp (2025), formulated in the automatic theorem prover Walnut over $\mathbb{N}$ where $z \ge 0$ is built into the domain. In `greedy_3_sumfrree_conj16.tex`, however, intervals and sumsets are defined as subsets of $\mathbb{Z}$ (`[u, v] = \{n \in \mathbb{Z} : u \le n \le v\}`, lines 31–35 and 54–64), Theorem 1 displays Eq. (1) with an unconstrained variable $z$, and Section 2 (lines 89–92) identifies the right-hand side of Eq. (1) with the set
  $$A_g = \{1, 2g + 1, 6g + 1\} \cup \bigcup_{k \ge 0} (I_k \cup J_k) \subseteq \mathbb{Z}_{> 0}.$$
  Over all $z \in \mathbb{Z}$ under the standard least nonnegative residue $z \bmod (10g + 3) \in [0, 10g + 2]$, the unrestricted right-hand side of Eq. (1) equals $\{1, 2g + 1, 6g + 1\} \cup \bigcup_{k \in \mathbb{Z}} (I_k \cup J_k)$ rather than $A_g$: for every integer $g \ge 2$, negative integers of the form $z = k(10g + 3) + r$ with $k < 0$ and $r \in [g, 2g] \cup [6g + 2, 7g + 1]$ — for instance $z = -(8g + 3) = (-1)(10g + 3) + 2g$ (so $z = -19$ when $g = 2$, with $(-19) \bmod 23 = 4 \in [2, 4]$) — satisfy $z \bmod (10g + 3) \in [g, 2g]$ while $z < 0$, so $z \notin A_g$ and $z \notin S_{1,g,g+1}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2606_17447.neg_counterexample_eq_main` (`Papers/arxiv_2606_17447/MainTheorem.lean`): proves for every integer $g \ge 2$ that `(-(8 * g + 3)) % (10 * g + 3) ∈ Set.Icc g (2 * g) ∪ Set.Icc (6 * g + 2) (7 * g + 1)` while `-(8 * g + 3) ∉ admittedSet g` and `-(8 * g + 3) ∉ Set.range (greedyThreeSumfreeSeq 1 g (g + 1))`.
  - `Papers.arxiv_2606_17447.neg_nineteen_counterexample_two` (`Papers/arxiv_2606_17447/MainTheorem.lean`): concrete specialization at $g = 2$, $z = -19$.
- **Sharp amended statements**:
  - `Papers.arxiv_2606_17447.range_greedyThreeSumfreeSeq_eq_admittedSet`: proves `Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) = admittedSet g` unconditionally on `Set ℤ` for all $g \ge 2$.
  - `Papers.arxiv_2606_17447.mem_range_greedyThreeSumfreeSeq_iff`: proves over all $z \in \mathbb{Z}$ for $g \ge 2$ that `z ∈ Set.range (greedyThreeSumfreeSeq 1 g (g + 1))` holds if and only if `z ∈ {1, 2 * g + 1, 6 * g + 1}` or `0 ≤ z ∧ z % (10 * g + 3) ∈ Set.Icc g (2 * g) ∪ Set.Icc (6 * g + 2) (7 * g + 1)`.
  - `Papers.arxiv_2606_17447.mem_range_greedyThreeSumfreeSeq_iff_of_nonneg` and `Papers.arxiv_2606_17447.natCast_mem_range_greedyThreeSumfreeSeq_iff`: recover the literal right-hand side of Eq. (1) for all nonnegative integers `0 ≤ z` and all natural numbers `n : ℕ`.

## Source & Attribution

- **Title**: *The greedy 3-sumfree sequence $S_{1,g,g+1}$*
- **Author(s)**: Orion Shtrezi
- **Copyright**: Copyright © 2026 Orion Shtrezi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.17447 (`arXiv:2606.17447v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For positive integers $x < y < z$, the greedy 3-sumfree sequence $S_{x,y,z}$ begins with $x, y, z$ and continues by taking each subsequent term to be the least positive integer exceeding the preceding term that cannot be written as a sum of three pairwise distinct earlier terms. Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp (*J. Integer Seq.* **28** (2025), Article 25.3.8, Conjecture 16) conjectured a uniform modular description of $S_{1,g,g+1}$ for every integer $g \ge 2$.

Every definition, identity, lemma, proposition, and theorem in `arXiv:2606.17447` is formalized under standard Lean axioms inside `namespace Papers.arxiv_2606_17447`:

- **Greedy 3-sumfree sequences and restricted interval sumsets**: construction of `greedyThreeSumfreeSeq` ($S_{x,y,z}$) for integers $x, y, z$, strict monotonicity and positivity for $0 < x < y < z$, the inductive range criterion `mem_range_greedyThreeSumfreeSeq_iff_of_gt`, restricted sumsets `twoSumSet` ($\widehat{2}X$) and `threeSumSet` ($\widehat{3}X$) on `Set ℤ`, and the closed-interval identities $\widehat{2}[u, v] = [2u + 1, 2v - 1]$ (`twoSumSet_Icc`) and $\widehat{3}[u, v] = [3u + 3, 3v - 3]$ (`threeSumSet_Icc`).
- **Omitted-integer covering (Proposition 2)**: explicit interval-sumset coverings showing that for $g \ge 2$, every integer $n > g + 1$ outside $A_g$ (`admittedSet g`) belongs to $\widehat{3}A_g$ (`isForced_of_gt_of_notMem_admittedSet`).
- **Admitted-integer exclusion (Lemma 4 and Proposition 3)**: definition of the periodic complement-pattern set $C$ (`complementPatternSet g`), proof that $A_g \cap C = \{1, 2g + 1, 6g + 1\}$ (`admittedSet_inter_complementPatternSet`) and $\widehat{3}A_g \subseteq C$ (`threeSumSet_admittedSet_subset_complementPatternSet`), and elimination of $1$, $2g + 1$, and $6g + 1$ via sharp extremal 3-sum bounds (`not_isForced_of_mem_admittedSet`, `disjoint_admittedSet_threeSumSet`).
- **Main characterization, eventual periodicity, and OEIS benchmarks (Theorem 1)**:
  - Exact set equality `Set.range (greedyThreeSumfreeSeq 1 g (g + 1)) = admittedSet g` (`range_greedyThreeSumfreeSeq_eq_admittedSet`) and congruence characterizations modulo $10g + 3$ (`mem_range_greedyThreeSumfreeSeq_iff`, `mem_range_greedyThreeSumfreeSeq_iff_of_nonneg`, `natCast_mem_range_greedyThreeSumfreeSeq_iff`).
  - Closed-form 0-based indexing `greedyThreeSumfreeClosedForm` (`greedyThreeSumfreeSeq_eq_closedForm`), explicit preperiod $1, g, g + 1, \dots, 2g, 2g + 1, 6g + 1$ of length $g + 4$, quasi-periodicity `s(n + (2g + 1)) = s(n) + (10g + 3)` for $n \ge g + 4$ (`greedyThreeSumfreeSeq_add_period`), eventual periodicity modulo $10g + 3$ (`periodic_greedyThreeSumfreeSeq_mod`) with minimal period $2g + 1$ (`not_periodic_greedyThreeSumfreeSeq_mod_of_lt`) and sharp preperiod length $g + 4$ (`greedyThreeSumfreeSeq_preperiod_sharp`), and the explicit repeating residue block $6g + 2, \dots, 7g + 1, g, \dots, 2g$ (`greedyThreeSumfreeSeq_repeatingBlock_mod_first`, `greedyThreeSumfreeSeq_repeatingBlock_mod_second`).
  - Concrete prefix verifications for $S_{1,2,3}$ (OEIS A026471, `greedyThreeSumfreeSeq_one_two_three_prefix`) and $S_{1,3,4}$ (OEIS A026475, `greedyThreeSumfreeSeq_one_three_four_prefix`).

As documented in `## Formalization Notes`, when ambient sets live in $\mathbb{Z}$, the congruence branch of Eq. (1) requires `0 ≤ z` (verified sharp by `neg_counterexample_eq_main` and `neg_nineteen_counterexample_two`), whereas `range_greedyThreeSumfreeSeq_eq_admittedSet` holds unconditionally on `Set ℤ` and Eq. (1) holds verbatim for all `0 ≤ z` and all `n : ℕ`.

## Section-to-Module Mapping

| Paper section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1: definition of $S_{x,y,z}$, intervals $[u, v]$ | `Papers/arxiv_2606_17447/Preliminaries.lean` | `IsGreedyThreeSumfreeCand`, `greedyThreeSumfreeNext`, `greedyThreeSumfreeSeq`, `strictMono_greedyThreeSumfreeSeq`, `greedyThreeSumfreeSeq_pos`, `mem_range_greedyThreeSumfreeSeq_iff_of_gt` |
| Section 2 (Eq. (2)): $\widehat{2}X$, $\widehat{3}X$, $I_k$, $J_k$, $A_g$, partition, forced integers | `Papers/arxiv_2606_17447/Preliminaries.lean` | `twoSumSet`, `threeSumSet`, `twoSumSet_Icc`, `threeSumSet_Icc`, `blockI`, `blockJ`, `admittedSet`, `mem_admittedSet_iff_mod`, `IsForced`, `isForced_iff_mem_threeSumSet_Iio` |
| Section 3 (Proposition 2): representing omitted integers | `Papers/arxiv_2606_17447/Omitted.lean` | `blockB`, `blockD`, `Icc_two_mul_add_two_six_mul_subset_threeSumSet`, `Icc_seven_mul_add_two_period_subset_threeSumSet`, `period_add_Icc_first_gap_subset_threeSumSet`, `period_add_Icc_mid_gap_subset_threeSumSet`, `period_add_Icc_last_gap_subset_threeSumSet`, `isForced_of_gt_of_notMem_admittedSet` |
| Section 4 (Eq. (3), Lemma 4, Proposition 3): excluding admitted integers | `Papers/arxiv_2606_17447/Included.lean` | `complementPatternSet`, `admittedSet_inter_complementPatternSet`, `threeSumSet_admittedSet_subset_complementPatternSet`, `not_isForced_of_mem_admittedSet`, `disjoint_admittedSet_threeSumSet` |
| Section 1 & Section 4 (Theorem 1, Eq. (1), eventual periodicity, OEIS A026471 / A026475) | `Papers/arxiv_2606_17447/MainTheorem.lean` | `range_greedyThreeSumfreeSeq_eq_admittedSet`, `mem_range_greedyThreeSumfreeSeq_iff`, `mem_range_greedyThreeSumfreeSeq_iff_of_nonneg`, `natCast_mem_range_greedyThreeSumfreeSeq_iff`, `greedyThreeSumfreeClosedForm`, `greedyThreeSumfreeSeq_eq_closedForm`, `greedyThreeSumfreeSeq_add_period`, `periodic_greedyThreeSumfreeSeq_mod`, `not_periodic_greedyThreeSumfreeSeq_mod_of_lt`, `greedyThreeSumfreeSeq_preperiod_sharp`, `greedyThreeSumfreeSeq_repeatingBlock_mod_first`, `greedyThreeSumfreeSeq_repeatingBlock_mod_second`, `greedyThreeSumfreeSeq_one_two_three_prefix`, `greedyThreeSumfreeSeq_one_three_four_prefix` |
| Paper umbrella | `Papers/arxiv_2606_17447.lean` | Re-exports all four modules above |
