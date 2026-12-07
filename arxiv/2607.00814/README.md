# Wythoff–Fibonacci Sequences and a Perturbed Greedy Almost-Involution

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luis Martínez and Iker Malaina, *"Wythoff-Fibonacci Sequences and a Perturbed Greedy Almost-involution"* (`arXiv:2607.00814v1`).

## Source & Attribution

- **Title**: *Wythoff-Fibonacci Sequences and a Perturbed Greedy Almost-involution*
- **Author(s)**: Luis Martínez, Iker Malaina (University of the Basque Country (EHU), Department of Mathematics)
- **Copyright**: Copyright © 2026 Luis Martínez, Iker Malaina (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2607.00814> (`arXiv:2607.00814v1`, 2026-07-01, `arXiv math.CO (2026)`; compiled source `paper.tex`)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original source work and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules, `Papers/arxiv_2607_00814.lean`, and `README.md` constitute an AI-generated Lean 4 mathematical formalization adapted from the source preprint, translating and proving its mathematical definitions and theorems in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, algorithm, lemma, theorem, corollary, numbered equation, and listed initial-value example in Sections 1–3 of `arXiv:2607.00814v1` is proved in `namespace Papers.arxiv_2607_00814` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero unproven conjecture hypotheses. (Section 4 discusses open directions for future research and contains no formal definitions or theorems.)

Note on figures: `paper.tex` includes Figure 1 (`plot_sequence.pdf`, omitted from the staged source directory), an illustrative scatter plot of the first 100 values $q^\star_0, \dots, q^\star_{99}$ along the asymptotic slopes $\varphi$ and $\varphi - 1$; the five-branch floor formula and all 100 values $q^\star_0, \dots, q^\star_{99}$ listed verbatim in Section 3 are proved directly.

## Section-to-Module Mapping

| Manuscript Location | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Classical background (Section 1–3 citations) | Classical Wythoff sequences $a(n) = \lfloor n \varphi \rfloor_+$, $b(n) = \lfloor n \varphi^2 \rfloor_+$, Silber/Kimberling composition and first-difference identities, and Wythoff swap involution (OEIS A002251) | `PaperLib.NumberTheory.Beatty.Wythoff` | `Beatty.holderConjugate_goldenRatio`, `Beatty.natSeq_goldenRatio_sq`, `Beatty.natSeq_goldenRatio_comp_self`, `Beatty.natSeq_goldenRatio_comp_sq`, `Beatty.natSeq_goldenRatio_diff_mem`, `Beatty.wythoffSwap`, `Beatty.wythoffSwap_involutive`, `Beatty.wythoffSwap_sub_self_bijective` |
| Section 1, Algorithm 1, Eq. (1) | Infinite greedy array $q_{i,j}$, finite $(m+1) \times n$ matrix truncations $Q^{[m,n]}$, rows 0–2, Wythoff swap formula, involution, signed displacement bijection, and values $j \le 9$ | `Papers.arxiv_2607_00814.GreedyArray` | `greedyArrayEntry`, `greedyArrayEntry_eq_sInf`, `greedyArrayMatrix`, `greedyArrayMatrix_mono`, `greedyArrayMatrix_spec`, `greedyArrayEntry_two_eq_wythoffSwap`, `greedyArrayEntry_two_formula`, `greedyArrayEntry_two_involutive` |
| Section 2, definitions & Lemma 2.2 | Tail Fibonacci sets $\mathfrak{F}_m$, index uniqueness, Fibonacci correction $\epsilon(j)$, sequences $\mathrm{LWF}$ and $\mathrm{UWF}$, ranges $A^\star, B^\star$, and Binet parity shift identities | `Papers.arxiv_2607_00814.WythoffFibDefs` | `fibSet`, `existsUnique_fib_of_two_le`, `wythoffFibEps`, `lowerWythoffFib`, `upperWythoffFib`, `lowerWythoffFibSet`, `upperWythoffFibSet`, `goldenRatio_mul_fib_eq`, `wythoff_fib_shift_lower`, `wythoff_fib_shift_upper` |
| Section 2, Theorem 2.1 | Closed-form evaluations on/off $\mathfrak{F}$, $S_1 \dots S_4$ decomposition, complementary partition $\mathbb{N}_{\ge 1} = A^\star \sqcup B^\star$, Fibonacci parity membership, strict monotonicity | `Papers.arxiv_2607_00814.WythoffFibPartition` | `lowerWythoffFib_image_ge_three_eq`, `upperWythoffFib_image_ge_three_eq`, `lowerWythoffFibSet_disjoint_upperWythoffFibSet`, `lowerWythoffFibSet_union_upperWythoffFibSet`, `strictMonoOn_lowerWythoffFib`, `existsUnique_wythoffFib` |
| Section 3, definitions & initial values ($0 \le j \le 5$) | Perturbed greedy sequence $q^\star_j$ ($q^\star_0 = 0$, $q^\star_1 = 3$), sets $U^\star_j, W^\star_j, S^\star_j$, bounds $M^\star, m^\star, n^\star$, initial values $L(j)$, sequences $f^\star, g^\star, h^\star$, and sets $T^\star_1, T^\star_2, T^\star_3$ | `Papers.arxiv_2607_00814.PerturbedDefs` | `perturbedGreedySeq`, `perturbedGreedySeq_eq_sInf`, `perturbedGreedyPrefixSet`, `perturbedGreedyShiftSet`, `perturbedGreedyExcludedSet`, `perturbedGreedyUpperBound`, `perturbedGreedyLowerBound`, `perturbedGreedyPrefixLimit`, `isGreatest_perturbedGreedyPrefixLimit`, `perturbedGreedySeq_le_five` |
| Section 3, Lemma 3.2, Lemma 3.3 | First differences of $M^\star$ and $m^\star$ ($j \ge 5$), compositions $\mathrm{LWF}(\mathrm{LWF}(n)) = g^\star(n)$ and $\mathrm{LWF}(\mathrm{UWF}(n)) = h^\star(n)$, and partition $\mathbb{N}_{\ge 1} = T^\star_1 \sqcup T^\star_2 \sqcup T^\star_3$ | `Papers.arxiv_2607_00814.DifferencePartition` | `perturbedGreedyUpperBound_sub_pred`, `perturbedGreedyLowerBound_sub_pred`, `lowerWythoffFib_comp_lowerWythoffFib`, `lowerWythoffFib_comp_upperWythoffFib`, `partitionSets_disjoint`, `partitionSets_union` |
| Section 3, Theorem 3.1 | Inductive proof for $W^\star_j$, $n^\star(j)$, $S^\star_j \cap \mathbb{Z}_{\ge 0}$, and $q^\star_j$ ($j \ge 6$) | `Papers.arxiv_2607_00814.StructureTheorem` | `perturbedGreedyShiftSet_eq_Icc`, `perturbedGreedyPrefixLimit_eq`, `perturbedGreedyExcludedSet_inter_nonneg`, `perturbedGreedyExcludedSet_inter_Ici_zero`, `perturbedGreedySeq_ge_six`, `perturbedGreedySeq_eq_formula` |
| Section 3, Cor. 3.4, Thm. 3.5, Cor. 3.6, Thm. 3.7, Cor. 3.8 | Five-branch floor formula, Fibonacci-predecessor floors, almost-involution $q^\star_{q^\star_j} = j$ ($j \ge 5$), order-4 permutation `Equiv.Perm ℕ`, and signed difference bijection $j \mapsto q^\star_j - j$ | `Papers.arxiv_2607_00814.AlmostInvolution` | `perturbedGreedySeq_floor_formula`, `eq_A1_floor_odd`, `eq_A2_floor_odd`, `perturbedGreedySeq_involutive_of_five_le`, `perturbedGreedySeq_involutive_iff`, `perturbedGreedyPerm`, `orderOf_perturbedGreedyPerm`, `perturbedGreedySeq_sub_self_bijective` |
| Section 3, Thm. 3.9, initial 100 terms | Prefix sum formula, congruence characterization, integer arithmetic-mean greedy theorem ($j \ge 3$), sharpness at $j = 1, 2$, and exact values $q^\star_0, \dots, q^\star_{99}$ | `Papers.arxiv_2607_00814.MeanGreedy` | `sum_range_perturbedGreedySeq`, `dvd_sum_add_iff`, `perturbedGreedySeq_eq_mean_greedy`, `isLeast_perturbedGreedySeq_rat_mean`, `perturbedGreedySeq_mean_sharpness`, `perturbedGreedySeq_first_hundred` |
| Top-level umbrella | Re-exports all Section 1–3 modules | `Papers.arxiv_2607_00814` | All public declarations in `namespace Papers.arxiv_2607_00814` |

## Build Verification

```bash
lake build --no-ansi -q PaperLib.NumberTheory.Beatty.Wythoff 'Papers.arxiv_2607_00814'
lake exe runLinter --no-build PaperLib.NumberTheory.Beatty.Wythoff 'Papers.arxiv_2607_00814'
lake exe module-system PaperLib.NumberTheory.Beatty.Wythoff 'Papers.arxiv_2607_00814'
```
