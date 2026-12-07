# Formalization of arXiv:2609.07361v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a problem of Nathanson related to minimal asymptotic bases and maximal asymptotic nonbases*
- **Author**: Shi-Qiang Chen
- **Source**: https://arxiv.org/abs/2609.07361 (`arXiv:2609.07361v1`, submitted 2026-09-07; `Chen20260907.tex`)
- **Copyright**: Copyright © 2026 Shi-Qiang Chen.
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this formalization are provided without warranties (see Section 5 of CC BY 4.0).
- **Modifications & Non-Endorsement**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint. No endorsement by the original author is implied.

## Scope

This formalization covers all definitions, lemmas (Lemmas 2.1–2.5, equations `(2.1)`–`(2.9)`), and the main theorem (Theorem 1.1) in the compiled source `Chen20260907.tex`. Every result—including the `h = 2` Erdős–Nathanson (1976) partition theorem invoked by Theorem 1.1—is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external pillar axioms.

## Mathematical Summary

For an integer $h \ge 2$ and a subset $A \subseteq \mathbb{N}_0$, write $hA$ for the $h$-fold pointwise sumset of $A$. An asymptotic basis $A$ of order $h$ (containing all sufficiently large integers in $hA$) is *minimal* if $A \setminus \{a\}$ fails to be an asymptotic basis of order $h$ for every $a \in A$, and an asymptotic nonbasis $B$ of order $h$ is *maximal* if $B \cup \{b\}$ is an asymptotic basis of order $h$ for every $b \in \mathbb{N}_0 \setminus B$.

Theorem 1.1 (`Papers.arxiv_2609_07361.exists_partition_isMinAsymptoticBasisOfOrder`) resolves Nathanson's 1974 problem: for every integer $h \ge 2$, $\mathbb{N}_0$ can be partitioned as $\mathbb{N}_0 = A \sqcup B$ such that $A$ is a minimal asymptotic basis of order $h$ and $B$ is a maximal asymptotic nonbasis of order $h$.

## Structure & Source Correspondence

| Source Reference | Lean Module | Main Declaration(s) |
|:--- |:--- |:--- |
| Section 1 (definitions) | `PaperLib.Combinatorics.Additive.AsymptoticBasis.Basic` | `Set.IsAsymptoticBasisOfOrder`, `Set.IsAsymptoticNonbasisOfOrder`, `Set.IsMinAsymptoticBasisOfOrder`, `Set.IsMaxAsymptoticNonbasisOfOrder` |
| Lemma 2.1 | `PaperLib.Combinatorics.Additive.AsymptoticBasis.Basic` | `Set.Icc_add_mul_subset_nsmul`, `Set.Icc_subset_nsmul_of_zero_mem` |
| Erdős–Nathanson (1976), $h = 2$ | `PaperLib.Combinatorics.Additive.AsymptoticBasis.OrderTwo` | `Set.exists_partition_isMinAsymptoticBasisOfOrder_two` |
| Lemma 2.2 (equations `(2.1)`–`(2.4)`) | `Papers.arxiv_2609_07361.StageOne` | `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepTwoE`, `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepTwoF`, `Papers.arxiv_2609_07361.stepQ_notMem_nsmul_stepTwoF`, `Papers.arxiv_2609_07361.stepQ_mem_nsmul_insert_stepTwoF` |
| Lemma 2.4 (equation `(2.7)`) | `Papers.arxiv_2609_07361.StageOne` | `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepFourX_inter_stepFourY` |
| Lemma 2.3 (equations `(2.5)`–`(2.6)`) | `Papers.arxiv_2609_07361.StageTwo` | `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepThreeE_inter_stepThreeF`, `Papers.arxiv_2609_07361.stepQ_notMem_nsmul_stepThreeE_sdiff` |
| Lemma 2.5 (equations `(2.8)`–`(2.9)`) | `Papers.arxiv_2609_07361.StageTwo` | `Papers.arxiv_2609_07361.Icc_subset_nsmul_stepFiveX_inter_stepFiveY`, `Papers.arxiv_2609_07361.Icc_add_two_subset_nsmul_stepFiveX` |
| Section 3 & Theorem 1.1 | `Papers.arxiv_2609_07361.MainTheorem` | `Papers.arxiv_2609_07361.exists_partition_isMinAsymptoticBasisOfOrder` |
| Umbrella export | `Papers.arxiv_2609_07361` | Re-exports all modules above |
