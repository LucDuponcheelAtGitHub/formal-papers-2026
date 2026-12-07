# Formalization of *The second-order term for the largest $r$-fork-free families* (`arXiv:2609.30336v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2609.30336v1`).

### 1. Section 2, Proof of Lemma 2.1 (`main.tex` line 272): Sub-block missing count in Case 1

- **Location**: `main.tex`, Section 2 (Construction), proof of Lemma 2.1, line 272.
- **Paper statement**: In Case 1 ($A \in \mathcal{A}$ with $A \cap X \notin \mathcal{V}$), the proof selects the smallest index $i \in \{1, \ldots, \ell\}$ such that $\delta_i(A \cap X) \le r - 1$ (so $\delta_j(A \cap X) \ge r$ for all $j < i$ and $\delta_i(A \cap X) = r - 1$), takes an element $x \in X_j \setminus A$ with $j < i$, observes $\delta_j((A \cup \{x\}) \cap X) \ge r - 1$, and then writes:
  > "Since $j<i$, by the choice of $i$, we have $\delta_j((A \cup \{x\}) \cap X) \ge r$."
- **Note**: Because $\delta_j(A \cap X) \ge r$ permits the boundary value $\delta_j(A \cap X) = r$, inserting $x \in X_j \setminus A$ decreases $\delta_j$ by $1$ to $\delta_j((A \cup \{x\}) \cap X) = r - 1 < r$.
  - Concrete counterexample (`Papers.arxiv_2609_30336.exists_case_one_subblock_missing_lt` in `Papers/arxiv_2609_30336/Construction.lean`): under all standing assumptions of Section 2 with $r = 2$, $n = 6 \ge \max\{2, d, r - 1\} = 4$, $\ell = 2$, $\boldsymbol{m} = (2, 2)$ ($m_k = 2 \ge r$), pairwise disjoint canonical blocks $X_0 = \{0, 1\}$, $X_1 = \{2, 3\}$, and $A = \{2, 4, 5\} \in \mathcal{A}$ ($|A| = h - 1 = 3$, $A \cap X = \{2\} \notin \mathcal{U} \cup \mathcal{V}$), the smallest index with $\delta_i(A \cap X) \le 1$ is $i = 1$ ($\delta_0(A \cap X) = 2 \ge 2$ and $\delta_1(A \cap X) = 1$). Taking $j = 0 < 1$ and $x = 0 \in X_0 \setminus A$ yields $\delta_0((A \cup \{0\}) \cap X) = 1 < 2$.
- **Resolution in formalization**: Both the surrounding step $(A \cup \{x\}) \cap X \notin \mathcal{U} \cup \mathcal{V}$ and the statement of Lemma 2.1 (`card_filter_ssubset_forkFamily_lt`, `isForkFree_forkFamily`) hold without any modification of hypotheses: for every $k < i$, $\delta_k((A \cup \{x\}) \cap X) \ge r - 1 > r - 2$ excludes $(A \cup \{x\}) \cap X$ from $\mathcal{U}_k$, while at index $i$ we still have $\delta_i((A \cup \{x\}) \cap X) = \delta_i(A \cap X) = r - 1$, which excludes $(A \cup \{x\}) \cap X$ from $\mathcal{U}_k$ for all $k \ge i$ as well as from $\mathcal{V}$.

## Source & Attribution

- **Title**: *The second-order term for the largest $r$-fork-free families*
- **Author(s)**: Yiyan Zhan, Mei Lu, and Xiamiao Zhao
- **Copyright**: Copyright © 2026 Yiyan Zhan, Mei Lu, and Xiamiao Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30336 (`arXiv:2609.30336v1`; compiled source `main.tex`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is and provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For an integer $r \ge 2$, a set family $\mathcal{F} \subseteq 2^{[n]}$ is *$r$-fork-free* (`Set.IsForkFree r`) if it contains no $r + 1$ distinct members $F, F_1, \ldots, F_r \in \mathcal{F}$ with $F \subseteq F_i$ for all $1 \le i \le r$. Writing $M_n = \binom{n}{\lfloor n / 2 \rfloor}$ and $\mathrm{La}(n, V_r)$ (`Finset.forkFreeEx n r`) for the maximum size of an $r$-fork-free family in $2^{\mathrm{Fin}\,n}$, this formalization proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

$$
\mathrm{La}(n, V_r) = M_n\left(1 + \frac{2(r - 1)}{n} + o(n^{-1})\right) \qquad (n \to \infty)
$$

for every fixed integer $r \ge 2$.

## Module Structure & Source Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2609_30336` and are stated on canonical upstream carriers from `Mathlib` and `PaperLib.Combinatorics.SetFamily.ForkFree` (`Order.RFork`, `Set.IsForkFree`, `Finset.forkFreeEx`):

| Module | Paper Section / Results | Key Declarations |
|---|---|---|
| `PaperLib/Combinatorics/SetFamily/ForkFree.lean` | Section 1 background (Theorems 1.1, 1.2, and 1.3) | `Order.RFork`, `Set.IsForkFree`, `Finset.forkFreeEx`, `Finset.forkFreeEx_one_right`, `Finset.katonaTarjan_lower_le_forkFreeEx_two`, `Finset.forkFreeEx_two_le`, `Finset.thanh_lower_le_forkFreeEx`, `Finset.forkFreeEx_le_deBonisKatona` |
| `Papers/arxiv_2609_30336/Blocks.lean` | Section 2 (`main.tex` lines 177–188) | `middleHeight`, `parityTau`, `blockUnion`, `canonicalBlocks`, `exists_disjoint_blocks` |
| `Papers/arxiv_2609_30336/BlockSums.lean` | Section 3 (Equation (13), lines 443–560) | `forkD`, `forkH`, `forkG`, `forkE`, `forkD_pos`, `forkD_lt_two_pow`, `forkD_le_mul_pow`, `forkG_le_mul_forkD` |
| `Papers/arxiv_2609_30336/Traces.lean` | Sections 2–3 (Equation (1), lines 189–209, 399–403, 478–496) | `blockMissing`, `traceUi`, `traceU`, `traceV`, `pairwise_disjoint_traceUi`, `disjoint_traceU_traceV`, `mem_traceV_snoc_union`, `mem_traceU_snoc_union`, `sum_traceU_congr`, `sum_traceV_congr` |
| `Papers/arxiv_2609_30336/Construction.lean` | Section 2 (Equations (2)–(3), Lemma 2.1) | `sigmaMap`, `forkPartA`, `forkPartB`, `forkPartC`, `forkFamily`, `card_filter_ssubset_forkFamily_lt`, `isForkFree_forkFamily`, `card_forkFamily_le_forkFreeEx`, `exists_case_one_subblock_missing_lt` |
| `Papers/arxiv_2609_30336/Recurrence.lean` | Sections 3–4 (Equation (9), Proposition 3.5, Equation (16)) | `forkTupleStep`, `forkTupleParams`, `forkTupleCoeff`, `forkRho`, `forkH_div_forkD_sub_isBigO`, `tendsto_two_inv_pow_mul_forkD`, `forkTupleBeta_drift_bounds`, `forkTupleCoeff_append_replicate_sub_ge` |
| `Papers/arxiv_2609_30336/TraceParameters.lean` | Section 3 (Equations (6) and (8), Lemma 3.4) | `traceParamU`, `traceParamV`, `traceParamAlpha`, `traceParamBeta`, `traceParamCoeff`, `traceParamBeta_snoc_drift_bounds`, `traceParamCoeff_snoc`, `traceParamCoeff_eq_forkTupleCoeff` |
| `Papers/arxiv_2609_30336/TraceEstimates.lean` | Section 3 (Lemma 3.2, Equation (5)) | `traceLowerCount`, `traceUpperCount`, `card_filter_powersetCard_inter_eq_traceLowerCount`, `card_filter_powersetCard_inter_eq_traceUpperCount`, `uniform_trace_estimates` |
| `Papers/arxiv_2609_30336/Averaging.lean` | Section 3 (Lemma 3.1, Proposition 3.3) | `card_forkPartA_eq`, `card_forkPartB_eq`, `sum_card_forkPartC_eq`, `exists_card_forkFamily_ge_average`, `exists_card_forkFamily_ge_traceParamCoeff`, `exists_card_forkFamily_ge_coeff` |
| `Papers/arxiv_2609_30336/Growth.lean` | Section 4 (Lemma 4.1, Equations (17)–(18)) | `exists_append_replicate_step`, `exists_tuple_growth_steps`, `exists_tuple_forkTupleCoeff_gt`, `forkTupleCoeff_two_four_gt_one` |
| `Papers/arxiv_2609_30336/Main.lean` | Sections 1 & 4 (Theorems 1.1, 1.2, 1.3, and 1.4) | `sperner_antichain`, `sperner_middle_layer_attains`, `katonaTarjan_two_fork_bounds`, `thanh_deBonisKatona_bounds`, `thanh_deBonisKatona_liminf_limsup`, `tendsto_mul_div_choose_sub_one_forkFreeEx`, `forkFreeEx_asymptotic_second_order`, `forkFreeEx_sub_main_isLittleO`, `exists_forkFamily_beats_sperner_eight` |
