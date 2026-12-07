# Selecting the 7th Smallest of 16 Elements Takes Exactly 28 Comparisons

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jonathan Cremer, *Selecting the 7th Smallest of 16 Elements Takes Exactly 28 Comparisons* (`arXiv:2610.18740v1`).

## Source & Attribution

- **Title**: *Selecting the 7th Smallest of 16 Elements Takes Exactly 28 Comparisons*
- **Author(s)**: Jonathan Cremer
- **Copyright**: Copyright © 2026 Jonathan Cremer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.18740 (`arXiv:2610.18740v1`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers Sections 1–5 and Figure 1 of `arXiv:2610.18740v1` on the canonical selection-complexity carriers `Order.ComparisonTree`, `Order.posetSelectionComplexity`, and `Order.selectionComplexity` from `PaperLib.Order.Extension.SelectionComplexity`:

- **Verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - **Certificates & Upper Bounds (Section 3, Remark on leaf counting)**: All seven new DAG selection certificates and unfolded comparison trees ($V_7(16) \le 28$, $V_8(16) \le 29$, $V_5(17) \le 27$, $V_6(17) \le 29$, $V_7(17) \le 30$, $V_8(17) \le 31$, $V_9(17) \le 31$, together with order-dual ranks $V_{10}(16)$, $V_9(16)$, $V_{13}(17)$–$V_{10}(17)$), checked inside the Lean kernel (`rfl`, without `native_decide`), plus the explicit depth-29 tree for $(16, 8)$ with `245563392 < 2^28` leaves (`rem_leafcount_exists_tree`, `rem_leafcount_clog_le_28`).
  - **Poset Preliminaries & Transfer Lemma (Section 2)**: Pairwise incomparability, transitive-closure extension $P + ab$, solved-state characterization, Bellman optimality recurrence, deletion of too-large and too-small elements, and both transfer inequalities $V_i(n + 1) \ge V_i(n) + 1$ and $V_{i + 1}(n + 1) \ge V_i(n) + 1$.
  - **Runner-Up Opening & Suboptimality (Section 4 & Figure 1)**: The posets $T_4, R_8, R_{16}$, correctness of the 15-comparison runner-up opening (`selectionComplexity_16_le_opening`), the 16th/17th-comparison element-deletion reductions in Figure 1(c), and the proof that $R_{16}$ is suboptimal for ranks $1, 2, 3$ via `combinedLB`.
  - **Lower-Bound Theory (Section 5)**: Compatible solutions $C(P)$, down-set extremal counts $a(A), b(L)$, Fussenegger–Gabow weights $\mathrm{FG}, \mathrm{FG}^\delta$, combined weight $\Phi^*$, single-comparison evolution (Lemma 4), $\lceil \log_2 \Phi^*(P) \rceil \le V_i(P)$ (Theorem 5), crucial-comparison pathwise bound $\mathrm{KEY}(P) \le V_i(P)$ (Theorem 6), combined bound $\mathrm{LB}(P)$ (Corollary 7), and extremality of $\Phi^*$ within the additive family $\Psi_{F,G}$ (Proposition 8).
  - **Main Theorems & Table Ranges (Section 1)**: Theorems 1–3 (`thm_main7`, `thm_main8`, `thm_main17`, `thm_main17_duals`) and Tables 1–2 (`table_row16_bounds`, `table_row17_bounds`) combine the unconditional upper bounds, Hadian–Sobel bounds, `fgWeight` lower bounds, and transfer lemmas with the three published Dörrer et al. (SEA 2025, LIPIcs vol. 338, pp. 16:1–16:15, DOI `10.4230/LIPIcs.SEA.2025.16`, Table 3) lower bounds ($28 \le V_7(16)$, $27 \le V_8(15)$, and $26 \le V_5(16)$) taken as explicit hypotheses. Under these three hypotheses, `table_row16_bounds` establishes $V_1(16) = 15$, $V_2(16) = 18$, $V_3(16) \le 21$, $V_4(16) \le 24$, $26 \le V_5(16) \le 27$, $V_7(16) = V_{10}(16) = 28$, and $28 \le V_8(16) = V_9(16) \le 29$; and `table_row17_bounds` establishes $V_1(17) = 16$, $V_2(17) = 20$, $V_3(17) = 22$, $V_4(17) \le 25$, $V_5(17) = 27$, $27 \le V_6(17) \le 29$, $29 \le V_7(17) \le 30$, $29 \le V_8(17) \le 31$, and $29 \le V_9(17) \le 31$ (the paper's exact Table 1/2 entries $V_5(16) = 26$, $V_6(16) = 27$, $V_3(16) = 21$, $V_4(16) = 24$, $V_4(17) = 25$, and $28 \le V_6(17)$ additionally rely on further published entries from Dörrer et al.).
- **Explicitly Outside Formal Scope**:
  - Empirical corpus benchmarks and exhaustive small-poset evaluation checks in Section 5 (*Evaluation*), fixed-budget / df-pn search heuristics and timings in Section 6 (*How the algorithms were found*), and search-level refutations under fixed $R_{16}$ noted as search runs in Section 4.

## Formalization Notes

- **Explicit hypotheses for externally published lower bounds (`MainResults.lean`)**: As stated in Section 1 of `arXiv:2610.18740v1`, the paper's contribution to Theorems 1–3 consists of the new upper bounds, while the companion lower bounds rely without rederivation on three published computer-search values from Dörrer et al. (SEA 2025, Table 3): $28 \le V_7(16)$, $27 \le V_8(15)$, and $26 \le V_5(16)$. To keep every theorem in this formalization strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom or external axioms, `thm_main7`, `thm_main8`, `thm_main17`, `thm_main17_duals`, `table_row16_bounds`, and `table_row17_bounds` accept the relevant published lower bounds as explicit hypotheses, while all new upper bounds in `CertificateBridge.lean` are proved unconditionally.

## Section-to-Module Map

| Paper Section | Lean Module(s) | Main Declarations |
|:--- |:--- |:--- |
| Section 1 (Theorems 1–3, Tables 1–2) | `MainResults` | `thm_main7`, `thm_main8`, `thm_main17`, `thm_main17_duals`, `table_row16_bounds`, `table_row17_bounds` |
| Section 2 (Preliminaries, Transfer Lemma) | `Preliminaries` | `Incomparable`, `addComparison`, `IsSolvedPoset`, `posetSelectionComplexity_eq_one_add_sInf`, `subposetNe`, `posetSelectionComplexity_subposet_of_too_large`, `posetSelectionComplexity_subposet_of_too_small`, `transfer_lemma_left`, `transfer_lemma_right` |
| Section 3 & Remark 9 (Certificates & Leaf-Count Barrier) | `CertificateProgram`, `CertificateChecker`, `Cert16`, `Cert17Small`, `Cert17Rank7`, `Cert17Rank8`, `Cert17Rank9A`–`C`, `CertificateBridge` | `CertFn`, `SelectsWithin`, `checkCertTrie`, `selectsWithin_of_checkCertTrie`, `selectionComplexity_le_of_selectsWithin`, `selectionComplexity_16_7_le_28`, `selectionComplexity_16_8_le_29`, `selectionComplexity_17_5_le_27`–`17_9_le_31`, `rem_leafcount_exists_tree`, `rem_leafcount_clog_le_28` |
| Section 4 & Figure 1 (Runner-Up Opening & Endgame) | `RunnerUpOpening` | `posetT4`, `posetR8`, `posetR16`, `openingSteps`, `runnerUpOpeningTree`, `runnerUpOpening_preserves_R16`, `selectionComplexity_16_le_opening`, `branch16Lt_too_small`, `branch17LL_too_large`, `branch17RL_too_large`, `opening_suboptimal_ranks_1_to_3` |
| Section 5 (Weights, Lemma 4, Theorems 5–6, Corollary 7, Proposition 8) | `CompatibleSolutions`, `WeightBounds` | `IsCompatibleSolution`, `compatCount`, `fgWeight`, `fgDualWeight`, `phiStar`, `lem_world_lower`, `lem_world_initial`, `thm_phi`, `keyBound`, `thm_key`, `combinedLB`, `cor_combined`, `psiFamily`, `prop_phiopt`, `discrete_four_min_benchmark` |
| Umbrella Export | `Papers.arxiv_2610_18740` | Re-exports all 15 paper modules above |
