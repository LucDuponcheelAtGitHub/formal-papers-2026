# Formalization of *On the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel* (`arXiv:2601.07547v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Wentu Song, Kui Cai, and Tony Q. S. Quek,
*On the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel*
(`arXiv:2601.07547v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Scope & Summary of Results

All definitions, observations, remarks, examples, tables, intermediate lemmas, auxiliary claims
(Claims 1–10 and primed counterparts), Lemma 5, and the main upper bound of Theorem 1
$$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| \le (q^2 - 1)n^2 - (3q^2 + 5q - 5)n + O_q(1)$$
for every alphabet size $q \ge 2$ and every pair $\bm x, \bm x' \in \Sigma_q^n$ with
$d_{\mathrm{H}}(\bm x, \bm x') \ge 2$ are formalized and proved in `namespace Papers.arxiv_2601_07547`
(`main_thm_upper`, together with the read-coverage and reconstruction-code corollaries
`readCoverage_delSubBall_le` and `isReconstructionCode_delSubBall_of_minDist`).

During formalization, four linked discrepancies were identified in `arXiv:2601.07547v2` (fully
documented with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes)):

1. **Claim 8 Part 2.2) & Claim 8' Part 2.2)** (`lines 2508–2510, 2740–2746, 2777–2779`): when
   $\sigma_1 = 0$ and $\bar{x}_{\tau-1} = b$, $|E^{j_{\tau-2}}_{j_{\tau-2}} \cap
   (E^{i_1} \cup E^{i_2})| = (q - 1)n + q$ rather than $O_q(1)$ (and symmetrically in Claim 8').
   Formalized via exact repaired formulas (`claim_eight_two_two_exact`,
   `claim_eight'_two_two_exact`) and counterexamples (`counterexample_claim_eight_two_two`,
   `counterexample_claim_eight'_two_two`).
2. **Claim 9 Part 2.1), Claim 9' Part 2.1), & Footnote (`line 2965`)**: Claim 9 omits
   $\ell = \tau - 1$ when $\sigma_1 = 0$ and evaluates the Hamming distance as $3$ instead of $2$
   when $\bar{x}_{\tau-1} = b$ (`counterexample_claim_nine_footnote`). Because
   $E^{j_{\tau-1}}_{j_{\tau-1}} \subseteq E^{i_1} \cup E^{i_2}$, removing $E^{i_1} \cup E^{i_2}$
   (`claim_nine_leftDiag_sdiff_inter_cross`, `claim_nine'_rightDiag_sdiff_inter_cross`) preserves
   Claim 5 verbatim.
3. **Claim 4 (`lines 1244–1256`)**: the exact linear terms decrease by $\delta_1(q - 1)n$ on the
   left and $\delta_2(q - 1)n$ on the right (`counterexample_claim_four`; sharp repairs
   `claim_four_one_exact`, `claim_four_two_exact`). The upper-bound inequalities hold verbatim
   (`claim_four_one_le`, `claim_four_two_le`), preserving Lemma 5 (`lem_both_i1_i2`) and the
   Theorem 1 upper bound (`main_thm_upper`) for all $q \ge 2$.
4. **Alternating sequence example (`lines 1391–1401`) and Theorem 1 tightness at $q = 2$
   (`lines 278–282`)**:
   * The paper's alternating example $\bm x = 101010A_{n-6}(10)$,
     $\bm x' = 100110A_{n-6}(10)$ satisfies $\delta_1 = \delta_2 = 1$ and achieves
     $(q^2 - 1)n^2 - (3q^2 + 7q - 7)n + O_q(1)$ (`altSeq_delSubBallInter_bounds`,
     `not_altSeq_claim`).
   * For all $q \ge 3$, the Theorem 1 bound $(q^2 - 1)n^2 - (3q^2 + 5q - 5)n + O_q(1)$ is tight
     via the periodic ternary sequence $x_k = k \bmod 3$ swapped at positions $(3, 4)$
     (`main_thm_tight_of_three_le`).
   * For $q = 2$, every pair with $d_{\mathrm{H}}(\bm x, \bm x') \ge 2$ satisfies the strictly
     sharper upper bound $|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| \le 3n^2 - 18n + O(1)$
     (`main_thm_upper_binary`), refuting attainability of $3n^2 - 17n + O(1)$ at $q = 2$
     (`not_main_thm_tight_binary`, `not_main_thm_tight_binary_eventually`); this sharper bound is
     attained by $0101\cdots$ swapped at positions $(0, 1)$ (`main_thm_tight_binary`).

## Module Map

| Module | Source correspondence | Key declarations |
|---|---|---|
| `Papers/arxiv_2601_07547.lean` | Umbrella export | Exports all 15 modules below |
| `Defs.lean` | Section II, Eqs. (1)–(3) | `diffSupp`, `subBallFinset`, `delSubBallFinset`, `delSubBallInter`, `readCoverage`, `IsReconstructionCode`, `xi0`, `eta`, `xiTwo`, `xi` |
| `SubstitutionVolume.lean` | Section II.A, Lemma 1, Eqs. (4)–(5) | `lem_sub_int_size`, `xi_one_two_int`, `xi_two_two_int`, `xi_three_two`, `xi_four_two` |
| `SubstitutionInter.lean` | Section II.A, Lemma 2 | `lem_Cap_SE_one`, `lem_Cap_SE_two` |
| `RunDefs.lean` | Section II.B, Observations 1–2, Remark 1 | `runEndpoints`, `IsRunEndpoints`, `numRuns`, `runIndex`, `delSubBallInter_one_eq_biUnion_ePairS`, `delSubBallInter_one_eq_biUnion_of_const_cover`, `hammingDist_deleteAt_of_le`, `hammingDist_deleteAt_of_gt`, `hammingDist_deleteAt_self_eq_natAbs`, `hammingDist_deleteAt_self_of_mem_run` |
| `WordReversal.lean` | Section III.A Remark 3, Claim 1 | `revWord`, `IsAdjacentSwap`, `rem_both_i1_i2`, `claim_one_card` |
| `DeletionRuns.lean` | Section II.B Lemma 3, Section III Lemma 4, Remark 2 | `lem_dtn_jpj_run_*`, `lem_d2_smpl_one_*`, `lem_d2_smpl_two_*`, `rem_d2_smpl_*` |
| `AdjacentSwap.lean` | Section III.A Remark 4, Eqs. (18)–(21), Example 1, Remark 5, Table 1 | `IsAdjacentSwapRuns`, `eq_seqx_form`, `eq_seqxp_form`, `form_x_xp_1`, `exm_xxp_form`, `rem_dst_subseq_*` |
| `OneSidedSwap.lean` | Section III.B, Eq. (25) | `one_sided_form`, `one_sided_card_le_xi`, `eq1_pf_main_thm` |
| `NonSwapBounds.lean` | Sections III.C & IV, Tables 2–5, Eqs. (26)–(29) | `table2_bounds`–`table5_bounds`, `eq2_pf_main_thm`–`eq5_pf_main_thm`, `non_swap_delSubBallInter_le` |
| `SwapStructure.lean` | Section III.A, Appendices A.2–A.3 | `leftDiagUnion`, `rightDiagUnion`, `claim_six_*`, `claim_six'_*`, `claim_two`, `claim_three` |
| `SwapDiagonals.lean` | Appendix A.4 (Claims 7 & 7') | `claim_seven_*`, `claim_seven'_*`, `card_leftDiagUnion`, `card_rightDiagUnion` |
| `SwapClaimEight.lean` | Appendix A.4 (Claims 8 & 8', Claim 4 bounds) | `claim_eight_*`, `claim_eight'_*`, `card_leftDiagUnion_sdiff_eSingle`, `card_rightDiagUnion_sdiff_eSingle` |
| `SwapIntersections.lean` | Section III.A, Appendix A.5 (Claims 9, 9', 10, 5) | `omegaSet`, `claim_nine_*`, `claim_nine'_*`, `claim_ten_*`, `claim_five_*`, `card_omega_union_cross_le` |
| `MainTheorem.lean` | Section II Theorem 1, Section III.A Claim 4, Eq. (22), Lemma 5 | `claim_four_*`, `eq_Sum_L_EE`, `lem_both_i1_i2`, `main_thm_upper`, `main_thm_upper_binary`, `not_main_thm_tight_binary`, `readCoverage_delSubBall_le`, `isReconstructionCode_delSubBall_of_minDist`, `main_thm_nonvacuous` |
| `TightnessAndErrata.lean` | Section II Theorem 1 tightness, Section III.A alternating example, errata witnesses | `main_thm_tight_of_three_le`, `main_thm_tight_binary`, `altSeq_delSubBallInter_bounds`, `not_altSeq_claim`, `counterexample_claim_eight_two_two`, `counterexample_claim_eight'_two_two`, `counterexample_claim_nine_footnote`, `counterexample_claim_four` |

## Source & Attribution

- **Title**: *On the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel*
- **Author(s)**: Wentu Song, Kui Cai, Tony Q. S. Quek
- **Copyright**: Copyright © 2026 Wentu Song, Kui Cai, Tony Q. S. Quek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.07547 (`arXiv:2601.07547v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records mathematical discrepancies found in the compiled TeX source
(`Reconstruction_Codes_for_Single-deletion_two-substitution_channel_-_arXiv.tex`,
`arXiv:2601.07547v2`) of Wentu Song, Kui Cai, and Tony Q. S. Quek, *On the Sequence Reconstruction
Problem for the Single-Deletion Two-Substitution Channel*, together with formal counterexamples and
sharp repairs proved in `Papers.arxiv_2601_07547` under standard Lean axioms.

All upper bounds of the paper — including Lemma 5 (`lem_both_i1_i2`), the Section III.B–C and
Section IV bounds, and the main upper bound $|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| \le
(q^2 - 1)n^2 - (3q^2 + 5q - 5)n + O_q(1)$ of Theorem 1 (`main_thm_upper`) — hold verbatim for
every alphabet size $q \ge 2$. The tightness part of Theorem 1 holds for all $q \ge 3$ (with a
repaired witness construction) and strengthens at $q = 2$ to the sharp bound $3n^2 - 18n + O(1)$.

---

### 1. Claim 8 Part 2.2) and Claim 8' Part 2.2) — linear overlap when $\sigma_1 = 0$ (or $\sigma_2 = 0$)

* **Location**: `Reconstruction_Codes_for_Single-deletion_two-substitution_channel_-_arXiv.tex:2508-2510`,
  `2740-2746` (Claim 8 Part 2.2); `2777-2779` (Claim 8' Part 2.2).
* **Compiled statement**: When $\sigma_1 = 0$, Claim 8 Part 2.2 asserts that for
  $\ell \in \{\tau - 2, \tau - 3, \tau - 4\}$ (1-based),
  $|E^{j_\ell}_{j_\ell} \cap (E^{i_1} \cup E^{i_2})| = O_q(1)$. Symmetrically, when $\sigma_2 = 0$,
  Claim 8' Part 2.2 asserts the same $O_q(1)$ bound for $\ell \in \{\tau + 3, \tau + 4, \tau + 5\}$.
* **Discrepancy**: In the proof of Claim 8 Part 2.2 for $\ell = \tau - 2$ (lines 2740–2746),
  subcase c) considers words $\bm v \in E^{j_{\tau-2}}_{j_{\tau-2}}$ satisfying (ii) with
  $vv' = bb$. When $\bar{x}_{\tau-1} = b$ (which is automatic for $q = 2$ since
  $\bar{x}_{\tau-1} \ne a$), the substituted position is not forced to coincide with the boundary
  between runs $\tau - 2$ and $\tau - 1$: any single substitution outside the two distinguished
  positions stays within Hamming distance $2$ of $x_{[n]\setminus\{i_1\}}$, yielding
  $(q - 1)(n - 3)$ additional words rather than $q - 1$. The exact cardinality is
  $$|E^{j_{\tau-2}}_{j_{\tau-2}} \cap (E^{i_1} \cup E^{i_2})| = \begin{cases} (q - 1)n + q & \text{if } \bar{x}_{\tau-1} = b, \\ 5q - 4 & \text{if } \bar{x}_{\tau-1} \ne b. \end{cases}$$
  Symmetrically, in Claim 8' Part 2.2 for $\sigma_2 = 0$ and $\ell = \tau + 3$, the exact
  cardinality is $(q - 1)n + q$ when $\bar{x}_{\tau+2} = a$ and $5q - 4$ otherwise.
* **Formal disproofs**:
  * `Papers.arxiv_2601_07547.counterexample_claim_eight_two_two` and
    `Papers.arxiv_2601_07547.not_claim_eight_two_two_const` (on the alternating family
    `altWord` / `altSwapWord` for every $q \ge 2$ and $n \ge 6$).
  * `Papers.arxiv_2601_07547.counterexample_claim_eight'_two_two` and
    `Papers.arxiv_2601_07547.not_claim_eight'_two_two_const`.
* **Sharp repair**:
  * `Papers.arxiv_2601_07547.claim_eight_two_two_exact` and
    `Papers.arxiv_2601_07547.claim_eight'_two_two_exact` (with the tail indices remaining
    $O_q(1)$ in `claim_eight_two_two_tail` and `claim_eight'_two_two_tail`).

---

### 2. Claim 9 Part 2.1), Claim 9' Part 2.1), and Footnote on Line 2965

* **Location**: `Reconstruction_Codes_for_Single-deletion_two-substitution_channel_-_arXiv.tex:2883-2885`,
  `2960-2974` (Claim 9 Part 2.1 and footnote); `3033-3035` (Claim 9' Part 2.1); `3148-3151`
  (Claim 5 proof).
* **Compiled statement**: When $\sigma_1 = 0$, Claim 9 Part 2.1 states $O_q(1)$ bounds only for
  $\ell \in \{\tau - 2, \tau - 3\}$ (omitting $\ell = \tau - 1$), while Claim 5 (line 3148)
  invokes Claim 9 for the full union $\bigcup_{\ell=1}^{\tau-1} E^{j_\ell}_{j_\ell}$. In the
  proof, the footnote on lines 2964–2969 states that when $\sigma_1 = 0$ and $\bar{x}_{\tau-1} = b$,
  $d_{\mathrm{H}}(x'_{[n]\setminus\{j_{\tau-1}\}}, x'_{[n]\setminus\{j'_{\tau'+2}\}}) = 3$.
* **Discrepancy**: When $\sigma_1 = 0$ and $\bar{x}_{\tau-1} = b$, runs $\tau - 1$ and $\tau$ of
  $\bm x'$ merge into a single run of symbol $b$, so $j_{\tau-1}$ lies in run $\tau'$ of $\bm x'$
  and
  $$d_{\mathrm{H}}\big(x'_{[n]\setminus\{j_{\tau-1}\}}, x'_{[n]\setminus\{j'_{\tau'+2}\}}\big) = 2 \ne 3.$$
  Consequently $|E^{j_{\tau-1}}_{j_{\tau-1}} \cap E^{j_{\tau-1}}_{j'_{\tau'+2}}| \ge (n - 4)(q - 1)$,
  which is not $O_q(1)$. Symmetrically in Claim 9' Part 2.1 when $\sigma_2 = 0$ and
  $\bar{x}_{\tau+2} = a$, $\ell = \tau + 2$ is omitted and has linear overlap with
  $E^{j_{\tau+2}}_{j'_{\tau'-1}}$.
* **Formal disproof**:
  * `Papers.arxiv_2601_07547.counterexample_claim_nine_footnote` (proves both
    $d_{\mathrm{H}}(x'_{[n]\setminus\{j_{\tau-1}\}}, x'_{[n]\setminus\{j'_{\tau'+2}\}}) = 2$ and
    $(n - 4)(q - 1) \le |E^{j_{\tau-1}}_{j_{\tau-1}} \cap E^{j_{\tau-1}}_{j'_{\tau'+2}}|$ for
    every $q \ge 2$ and $n \ge 6$).
* **Sharp repair**: Because Claim 8 Part 2.1 gives $E^{j_{\tau-1}}_{j_{\tau-1}} \subseteq
  E^{i_1} \cup E^{i_2}$ when $\sigma_1 = 0$, the extra overlap is already contained in
  $E^{i_1} \cup E^{i_2}$ and therefore does not affect the union with $\Omega$. Removing
  $E^{i_1} \cup E^{i_2}$ yields
  `Papers.arxiv_2601_07547.claim_nine_leftDiag_sdiff_inter_cross` and
  `Papers.arxiv_2601_07547.claim_nine'_rightDiag_sdiff_inter_cross`, which preserve Claim 5
  (`claim_five_left`, `claim_five_right`, `claim_five_both`) verbatim.

---

### 3. Claim 4 — Exact Linear Coefficient Correction

* **Location**: `Reconstruction_Codes_for_Single-deletion_two-substitution_channel_-_arXiv.tex:1244-1256`,
  `2820-2863` (Claim 4 and its proof).
* **Compiled statement**: Claim 4 states exact equalities (up to $O_q(1)$):
  * Part 1 ($\tau > 1$, 1-based):
    $\big|\big(\bigcup_{\ell=1}^{\tau-1} E^{j_\ell}_{j_\ell}\big) \setminus (E^{i_1} \cup E^{i_2})\big|
    = (q - 1)(2\tau - 4)n + (q^2 - 8q + 4)\tau + 1_{\sigma_1 > 0}(q - 1)n + O_q(1)$.
  * Part 2 ($\tau < m - 1$, 1-based):
    $\big|\big(\bigcup_{\ell=\tau+2}^{m} E^{j_\ell}_{j_\ell}\big) \setminus (E^{i_1} \cup E^{i_2})\big|
    = (q - 1)(2m - 2\tau - 4)n + (q^2 - 8q + 4)(m - \tau) + 1_{\sigma_2 > 0}(q - 1)n + O_q(1)$.
* **Discrepancy**: Propagating the extra $(q - 1)n + q$ overlap from Erratum 1 decreases the exact
  linear term by $\delta_1 (q - 1)n$ in Part 1 (where $\delta_1 = 1$ iff $\sigma_1 = 0$,
  $\tau \ge 3$ 1-based [$\tau \ge 2$ 0-based], and $\bar{x}_{\tau-1} = b$) and by
  $\delta_2 (q - 1)n$ in Part 2 (where $\delta_2 = 1$ iff $\sigma_2 = 0$,
  $\tau \le m - 3$ 1-based [$\tau + 3 < m$ 0-based], and $\bar{x}_{\tau+2} = a$).
* **Formal disproof**:
  * `Papers.arxiv_2601_07547.counterexample_claim_four` (refutes both unadjusted equalities on
    the alternating family for every $q \ge 2$).
* **Sharp repair**:
  * Exact repaired equalities: `Papers.arxiv_2601_07547.claim_four_one_exact`,
    `Papers.arxiv_2601_07547.claim_four_two_exact` (from
    `card_leftDiagUnion_sdiff_eSingle` and `card_rightDiagUnion_sdiff_eSingle`).
  * Since $\delta_1, \delta_2 \ge 0$, the upper-bound direction $\le$ holds verbatim:
    `Papers.arxiv_2601_07547.claim_four_one_le`, `Papers.arxiv_2601_07547.claim_four_two_le`.
  * In the proof of Lemma 5 (Eq. (22), lines 1299–1302), dropping the term
    $-(q^2 - 8q + 4)(\sigma_1 + \sigma_2)$ assumes $q^2 - 8q + 4 \ge 0$ (i.e., $q \ge 8$);
    retaining the combined nonnegative factor $2(q - 1)n + q^2 - 8q + 4 \ge 0$ (for $n \ge 4$) in
    `Papers.arxiv_2601_07547.eq_Sum_L_EE` establishes Lemma 5 (`lem_both_i1_i2`) for every
    $q \ge 2$.

---

### 4. Alternating Sequence Example (Lines 1391–1401) and Theorem 1 Tightness at $q = 2$ (Lines 278–282)

* **Location**: `Reconstruction_Codes_for_Single-deletion_two-substitution_channel_-_arXiv.tex:278-282`
  (Theorem 1 tightness statement); `1391-1401` (alternating sequence example).
* **Compiled statements**:
  1. Lines 1396–1401 claim that the alternating pair $\bm x = 101010A_{n-6}(10)$ and
     $\bm x' = 100110A_{n-6}(10)$ ($n \ge 6$) achieves
     $|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| = (q^2 - 1)n^2 - (3q^2 + 5q - 5)n + O_q(1)$.
  2. Theorem 1 (lines 278–282) states for every fixed $q \ge 2$ that there exist
     $\bm x, \bm x' \in \Sigma_q^n$ with $d_{\mathrm{H}}(\bm x, \bm x') = 2$ and
     $|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| = (q^2 - 1)n^2 - (3q^2 + 5q - 5)n + O_q(1)$ (which
     evaluates to $3n^2 - 17n + O(1)$ at $q = 2$).
* **Discrepancies**:
  1. For the alternating pair $\bm x = 101010A_{n-6}(10)$, $\bm x' = 100110A_{n-6}(10)$ over any
     alphabet $q \ge 2$, both $\delta_1 = 1$ and $\delta_2 = 1$ in Erratum 3, so the exact
     intersection size is
     $$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| = (q^2 - 1)n^2 - (3q^2 + 7q - 7)n + O_q(1),$$
     which is $2(q - 1)n$ smaller than claimed.
  2. For $q = 2$, because $\Sigma_2 = \{0, 1\}$, every adjacent-swap pair automatically satisfies
     $\bar{x}_{\tau-1} = b$ whenever $\tau \ge 2$ (1-based) and $\bar{x}_{\tau+2} = a$ whenever
     $\tau \le m - 2$ (1-based). A complete case analysis over $\tau$, $\sigma_1$, $\sigma_2$, and
     all non-swap pairs proves that **every** pair $\bm x, \bm x' \in \Sigma_2^n$ with
     $d_{\mathrm{H}}(\bm x, \bm x') \ge 2$ satisfies
     $$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| \le 3n^2 - 18n + O(1).$$
     Thus the asymptotic value $3n^2 - 17n + O(1)$ is unattainable at $q = 2$.
* **Formal disproofs**:
  * Alternating sequence example: `Papers.arxiv_2601_07547.altSeq_delSubBallInter_bounds` and
    `Papers.arxiv_2601_07547.not_altSeq_claim`.
  * Binary ($q = 2$) tightness in Theorem 1: `Papers.arxiv_2601_07547.main_thm_upper_binary`,
    `Papers.arxiv_2601_07547.forall_lt_binary_claimed_tight`,
    `Papers.arxiv_2601_07547.not_main_thm_tight_binary`, and
    `Papers.arxiv_2601_07547.not_main_thm_tight_binary_eventually`.
* **Sharp repairs**:
  * For all $q \ge 3$, the periodic ternary sequence $x_k = k \bmod 3$ with an adjacent swap at
    positions $(3, 4)$ ($0$-based) satisfies $\delta_1 = \delta_2 = 0$ and attains
    $(q^2 - 1)n^2 - (3q^2 + 5q - 5)n + O_q(1)$:
    `Papers.arxiv_2601_07547.main_thm_tight_of_three_le`.
  * For $q = 2$, the upper bound sharpens to $3n^2 - 18n + O(1)$
    (`Papers.arxiv_2601_07547.main_thm_upper_binary`), which is attained by the binary
    alternating sequence $0101\cdots$ swapped at the head positions $(0, 1)$:
    `Papers.arxiv_2601_07547.main_thm_tight_binary`.
