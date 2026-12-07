# $Q_p$-Weighted Zero-Sum Constants (`arXiv:2601.14122`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krishnendu Paul and Shameek Paul, *"$Q_p$-weighted zero-sum constants"* (`arXiv:2601.14122`, `Q_p_weighted.tex`). All paper-specific definitions, lemmas, theorems, and examples live inside `namespace Papers.arxiv_2601_14122`.

## Formalization Notes

All theorem, lemma, corollary, and observation statements in Krishnendu Paul and Shameek Paul, *"$Q_p$-weighted zero-sum constants"* (`arXiv:2601.14122`, `Q_p_weighted.tex`) hold as stated under the paper's standing conventions (odd prime $p$ and nonempty weight sets $A, B \subseteq \mathbb{Z}_n \setminus \{0\}$) and are proved under standard Lean axioms. Two intermediate deductions in the proofs require small refinements at $p = 3$ and $p = 5$, each witnessed in Lean inside [`Errata.lean`](Papers/arxiv_2601_14122/Errata.lean).

### 1. Chevalley–Warning support-cardinality step at $p = 3$ (Section 2, Theorem )

- **Source location**: `Q_p_weighted.tex` (`arXiv:2601.14122`), Section 2, proof of Theorem , lines 115–120.
- **Note**: For $m = p + 4$ and a sequence $S = (a_1, \dots, a_m)$ in $\mathbb{Z}_p$, the proof applies Chevalley–Warning to the three equations
  $$\sum_{i=1}^m a_i X_i^2 = 0, \qquad \sum_{i=1}^m X_i^2 = 0, \qquad \sum_{i=1}^m X_i^{p-1} = 0$$
  to obtain a nontrivial solution $(b_1, \dots, b_m) \in \mathbb{Z}_p^m$ with nonempty support $J = \{i \in [1, m] : b_i \neq 0\}$, and deduces on line 119 that $|J| = p$. Because the third equation gives $p \mid |J|$ and $1 \le |J| \le p + 4$, this implication holds for all $p \ge 5$ (where $p + 4 < 2p$), whereas at the odd prime $p = 3$ we have $m = 7 \ge 6 = 2 \cdot 3$, so $|J| = 6$ is also permitted.
- **Counterexample witness**: `chevalleyWarning_three_eq_support_card_six_counterexample` in [`Errata.lean`](Papers/arxiv_2601_14122/Errata.lean) exhibits $S = (1, 1, 1, 1, 1, 1, 1)$ of length $3 + 4 = 7$ in $\mathbb{Z}_3$ and $b = (1, 1, 1, 1, 1, 1, 0) \neq 0$, which satisfies all three polynomial equations with $|J| = 6 \neq 3$.
- **Valid statement and proof**: The theorem conclusion $E_{Q_p, \mathbf{1}} \in [p + 2, p + 4]$ remains valid at $p = 3$ since $Q_3 = \{1\}$ and $E_{Q_3, \mathbf{1}} = E_{\mathbf{1}, \mathbf{1}}(3) = 5 \in [5, 7]$ (`constE_quadResidues_oneSet_three_mem_Icc` in `Errata.lean`). In `ConstantE.lean`, `hasDoublyWeightedSubseqLen_quadResidues_oneSet_of_add_four_ge_five` proves the Chevalley–Warning upper bound for $p \ge 5$, and `constE_quadResidues_oneSet_mem_Icc` handles $p = 3$ separately using $E_{\mathbf{1}, \mathbf{1}}(3) = 5$.

### 2. Omitted zero-placement patterns in Case 1 of $C_{Q_5, \mathbf{1}} = 6$ (Section 3)

- **Source location**: `Q_p_weighted.tex` (`arXiv:2601.14122`), Section 3, proof of unlabelled theorem $C_{Q_5, \mathbf{1}} = 6$, Case 1, lines 363–367.
- **Note**: For a sequence $S$ of length $6$ in $\mathbb{Z}_5$ in which $0$ occurs maximally (at least twice), no two consecutive terms are equal, and at most three terms are nonzero, line 365 asserts that either $S = (x_1, 0, x_2, 0, x_3, 0)$ or $S = (0, x_1, 0, x_2, 0, x_3)$ with $x_1, x_2, x_3 \neq 0$. Two additional zero-placement patterns also satisfy every stated hypothesis of Case 1: $(0, x_1, 0, x_2, x_3, 0)$ and $(0, x_1, x_2, 0, x_3, 0)$.
- **Counterexample witness**: `zmod5_alternating_pattern_omission_counterexample` in [`Errata.lean`](Papers/arxiv_2601_14122/Errata.lean) verifies that $S = (0, 1, 2, 0, 3, 0)$ in $\mathbb{Z}_5$ satisfies all assumptions of Case 1 while matching neither $(x_1, 0, x_2, 0, x_3, 0)$ nor $(0, x_1, 0, x_2, 0, x_3)$, and directly satisfies `IsDoublyWeightedZeroSumSeq (quadResidues 5) (oneSet 5) S` (with weights $(1, 1, 1, -1, -1, -1)$).
- **Valid statement and proof**: The theorem conclusion $C_{Q_5, \mathbf{1}} = 6$ holds unchanged, because the same reduction to $(x_1, x_2, x_3)$ via $C_{Q_5} = 3$ applies to all four patterns (`constC_quadResidues_oneSet_five` in `ConstantC.lean`).

## Source & Attribution

- **Title**: *$Q_p$-weighted zero-sum constants*
- **Author(s)**: Krishnendu Paul, Shameek Paul
- **Copyright**: Copyright © 2026 Krishnendu Paul, Shameek Paul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.14122 (`arXiv:2601.14122v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered material**: Every definition, observation, remark, lemma, corollary, and theorem in Sections 1–6 of `Q_p_weighted.tex` (`arXiv:2601.14122`), including the determination of $E_{Q_p, \mathbf{1}}$, $C_{Q_p, \mathbf{1}}$, $D_{Q_p, \mathbf{1}}$, and the extensions to $(Q_p, B)$-weighted constants ($E_{Q_p, B}$, $E_{Q_5, Q_5}$, $C_{Q_p, B}$, $D_{Q_p, B}$).
- **Cited prerequisites formalized**: Rather than taking cited results as axioms or hypotheses, the formalization proves the needed foundational results under standard Lean axioms, including $E_{\mathbf{1},\mathbf{1}}(n) = 2n - 1$, $C_{\mathbf{1},\mathbf{1}}(3) = 9$, $D_{Q_p} = 3$, $C_{Q_p} = 3$, $E_{Q_p} = p + 2$, Chintamani–Moriya's three-term coverage $x_1 Q_p + x_2 Q_p + x_3 Q_p = \mathbb{Z}_p$ ($p \ge 7$), and the Alon–Nathanson–Ruzsa / Dias da Silva–Hamidoune Erdős–Heilbronn theorem in `PaperLib.Combinatorics.Additive.ErdosHeilbronn`.
- **Conditional Section 6 remark**: Section 6 leaves open the conjecture $D_{Q_p, \mathbf{1}} = 4$ when $p \equiv 1 \pmod 4$ and observes its implication for $D_{Q_p, B}$; this implication is formalized faithfully as the conditional theorem `constD_quadResidues_eq_four_of_oneSet_eq_four`.
- **Proof-step notes**: Two minor intermediate proof-step discrepancies in the preprint (one at $p = 3$ in , and one omitted zero-placement pattern at $p = 5$ in Case 1 of $C_{Q_5, \mathbf{1}} = 6$) are recorded in `## Formalization Notes` and witnessed in [`Errata.lean`](Papers/arxiv_2601_14122/Errata.lean). All stated theorem conclusions hold unconditionally under standard Lean axioms.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2601_14122.lean`](Papers/arxiv_2601_14122/) | Public umbrella re-exporting all paper modules |
| [`Defs.lean`](Papers/arxiv_2601_14122/Defs.lean) | Weight sets (`zeroSet`, `oneSet`, `quadResidues`, `quadNonResidues`), coset helpers, weighted zero-sum sequences, translation invariance, constants (`constC`, `constD`, `constE`, `singleC`, `singleD`, `singleE`), general bounds, and cited prime zero-sum constants |
| [`ConstantE.lean`](Papers/arxiv_2601_14122/ConstantE.lean) | Section 2: Chevalley–Warning interval bound, $p = 5$ case ($E_{Q_5,\mathbf{1}} = 9$), sumset/coset lemmas, and exact evaluation $E_{Q_p,\mathbf{1}} = p + 2$ ($p \ne 5$) |
| [`ConstantC.lean`](Papers/arxiv_2601_14122/ConstantC.lean) | Section 3: two-zero/three-nonzero completion, lower bounds $6$ and $9$, and exact evaluations $C_{Q_p,\mathbf{1}} = 6$ ($p \equiv 1 \pmod 4$) and $9$ ($p \equiv 3 \pmod 4$) |
| [`ConstantDSubsetB.lean`](Papers/arxiv_2601_14122/ConstantDSubsetB.lean) | Sections 4–6: $D_{Q_p,\mathbf{1}} \in \{4, 5\}$ ($p \equiv 1 \pmod 4$) and $5$ ($p \equiv 3 \pmod 4$), $(Q_p, B)$-weighted constants ($E_{Q_p, B}$, $E_{Q_5, Q_5} = 7$, $C_{Q_p, B}$, $D_{Q_p, B}$), Section 6 conditional theorem, and non-vacuity checks |
| [`Errata.lean`](Papers/arxiv_2601_14122/Errata.lean) | Compiling counterexamples in $\mathbb{Z}_3$ and $\mathbb{Z}_5$ for the two proof-step discrepancies documented in `## Formalization Notes` |
| [`ErdosHeilbronn.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/ErdosHeilbronn.lean) | Reusable formalization of restricted sumsets (`Set.restrictedAdd`, `Finset.restrictedAdd`), Alon–Nathanson–Ruzsa two-set theorem, and Dias da Silva–Hamidoune theorem over $\mathbb{Z}_p$ |

## Source-to-Lean Correspondence

| Source Location (`Q_p_weighted.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Sec. 1, lines 52–57 (weights, sequences, translation) | `zeroSet`, `oneSet`, `quadResidues`, `quadNonResidues`, `SameQuadCoset`, `IsWeightedZeroSumSeq`, `IsDoublyWeightedZeroSumSeq`, `translateSeq` |
| Sec. 1,  (Observation 1.1) | `IsDoublyWeightedZeroSumSeq.translateSeq`, `isDoublyWeightedZeroSumSeq_translateSeq_iff` |
| Sec. 1,  (Remark 1.2) | `exists_translateSeq_zero_mode`, `hasDoublyWeightedConsecSubseq_translateSeq_iff`, `hasDoublyWeightedSubseq_translateSeq_iff`, `hasDoublyWeightedSubseqLen_translateSeq_iff` |
| Sec. 1, Definition 1.3 (lines 70–85) | `constC`, `constD`, `constE`, `singleC`, `singleD`, `singleE` |
| Sec. 1, `\eqref{ubzn}` & lines 79–85 | `constD_le_constC`, `constD_le_constE`, `constC_le_sq`, `constE_le_two_mul_sub_one` |
| Sec. 1, cited `\cite{AMP}`, `\cite{AR}`, `\cite{SKS1}`, `\cite{KS}` | `constE_oneSet_oneSet`, `constC_three_oneSet_oneSet`, `singleD_quadResidues`, `singleC_quadResidues`, `singleE_quadResidues` |
| Sec. 2,  (Remark 2.1) | `constE_quadResidues_oneSet` |
| Sec. 2,  (Theorem 2.2) | `hasDoublyWeightedSubseqLen_quadResidues_oneSet_of_add_four_ge_five`, `constE_quadResidues_oneSet_mem_Icc` |
| Sec. 2,  (Lemma 2.3) &  (Corollary 2.4) | `isDoublyWeightedZeroSumSeq_quadResidues_oneSet_five_iff`, `constE_quadResidues_oneSet_five` |
| Sec. 2,  (Lemma 2.5) &  (Corollary 2.6) | `mul_quadResidues_three_add_eq_univ`, `isWeightedZeroSumSeq_quadResidues_of_three_nonzero` |
| Sec. 2,  (Lemma 2.7) &  (Lemma 2.8) | `isDoublyWeightedZeroSumSeq_append_two_zeros`, `isDoublyWeightedZeroSumSeq_append_three_zeros` |
| Sec. 2,  (Theorem 2.9, Erdős–Heilbronn) | `ZMod.erdos_heilbronn`, `ZMod.restrictedAdd_self_set_eq_univ_or_ncard_ge` |
| Sec. 2, , , ,  | `exists_quadResidues_mul_add_eq_ne_of_mem_restrictedAdd`, `exists_quadResidues_mul_add_eq_ne_of_sameQuadCoset`, `exists_quadResidues_sum_add_ne_zero`, `exists_quadResidues_seven_sum_add_ne_zero` |
| Sec. 2,  (Theorem 2.14) | `constE_quadResidues_oneSet_of_ne_five` |
| Sec. 3,  (Lemma 3.1) & Remark 3.2 | `isDoublyWeightedZeroSumSeq_quadResidues_oneSet_of_two_zeros_three_nonzero`, `not_isWeightedZeroSumSeq_quadResidues_five_counterexample` |
| Sec. 3,  (Corollary 3.3) | `exists_quadResidues_triple_sum_ne_zero` |
| Sec. 3,  (Remark 3.4) | `constC_quadResidues_oneSet` |
| Sec. 3,  (Observation 3.5) | `two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet`, `three_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_oneSet` |
| Sec. 3,  (Theorem 3.6) | `six_le_constC_quadResidues_oneSet`, `nine_le_constC_quadResidues_oneSet` |
| Sec. 3,  (Lemma 3.7) | `zero_mem_add_mul_quadResidues_of_sameQuadCoset` |
| Sec. 3, , $C_{Q_5,\mathbf{1}}=6$, , $C_{Q_7,\mathbf{1}}=9$ | `constC_quadResidues_oneSet_mod_four_eq_one_ne_five`, `constC_quadResidues_oneSet_five`, `constC_quadResidues_oneSet_mod_four_eq_three_ne_seven`, `constC_quadResidues_oneSet_seven` |
| Sec. 4, , ,  | `constD_quadResidues_oneSet_le_five`, `four_le_constD_quadResidues_oneSet`, `constD_quadResidues_oneSet_mem_pair`, `constD_quadResidues_oneSet_mod_four_eq_three`, `constD_quadResidues_oneSet_cases` |
| Sec. 5,  &  | `constE_quadResidues_of_ne_five`, `constE_quadResidues_five_self` |
| Sec. 5,  (Observation 5.3) | `two_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_zero_notMem`, `three_le_length_of_isDoublyWeightedZeroSumSeq_quadResidues_of_subset` |
| Sec. 5, unlabelled Theorems (lines 487–514) | `constC_quadResidues_mod_four_eq_one_of_zero_notMem`, `constC_quadResidues_mod_four_eq_three_of_subset`, `constC_quadResidues_of_subset_quadResidues`, `constD_quadResidues_mod_four_eq_one_of_zero_notMem`, `constD_quadResidues_mod_four_eq_three_of_subset`, `constD_quadResidues_of_subset_quadResidues` |
| Sec. 6, line 523 (conditional remark) | `constD_quadResidues_eq_four_of_oneSet_eq_four` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2601_14122'
lake exe axioms --module 'Papers.arxiv_2601_14122'
```
