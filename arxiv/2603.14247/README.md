# Towards the characterization of minimum weight codewords of Schubert codes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors:** Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen
- **Title:** *Towards the characterization of minimum weight codewords of Schubert codes*
- **Source:** `arXiv:2603.14247v2` ([https://arxiv.org/abs/2603.14247](https://arxiv.org/abs/2603.14247))

## Overview

This package formalizes the results of Datta, Dutta, and Johnsen (`arXiv:2603.14247v2`) on hyperplane sections of Schubert subvarieties $\Omega_\alpha(\ell, V_m, \mathcal{B}) \subseteq G(\ell, V_m)$ over finite fields $\mathbb{F}_q$ and the Minimum Weight Codewords Conjecture (MWCC) for Schubert codes $C_\alpha(\ell, V_m, \mathcal{B})$ when $q > q_0(\ell) = \frac{2^{1/(\ell - 1)}}{2^{1/(\ell - 1)} - 1}$.

Specifically, under the hypothesis $q > q_0(\ell)$ (for $2 \le \ell < m$, and extended to $1 \le \ell \le m$), every Schubert hyperplane $\Pi_\alpha$ of $\mathbb{P}^{k_\alpha - 1}$ satisfies
$$|\Pi_\alpha \cap \Omega_\alpha(\ell, V_m, \mathcal{B})| \le |\Omega_\alpha(\ell, V_m, \mathcal{B})| - q^{\delta(\alpha)},$$
with equality if and only if $\Pi_\alpha$ is Schubert decomposable, and correspondingly a nonzero codeword of the Schubert code $C_\alpha(\ell, V_m, \mathcal{B})$ attains minimum Hamming weight $q^{\delta(\alpha)}$ if and only if its defining hyperplane is Schubert decomposable.

## Modules

- `Papers.arxiv_2603_14247` (`Papers/arxiv_2603_14247.lean`): umbrella entry point re-exporting all eight paper modules.
- `Papers.arxiv_2603_14247.EnumerationBound` ([`Papers/arxiv_2603_14247/EnumerationBound.lean`](Papers/arxiv_2603_14247/EnumerationBound.lean)): Schubert cell point-count expansion, combinatorial upper bound $|\Omega_\alpha| < (q / (q - 1))^\ell q^{\delta(\alpha)}$, and index operations (`IsConsecutive`, `lastGapIndex`, `schubertStepPred`, `schubertTrunc`, `prefixIndex`).
- `Papers.arxiv_2603_14247.MissingCells` ([`Papers/arxiv_2603_14247/MissingCells.lean`](Papers/arxiv_2603_14247/MissingCells.lean)): prefix Schubert cells, missing cells under hyperplane restriction, lifting map $\phi$, and Lemma `\label{lb}` (a)–(b) ($|C_{\phi(\beta)}| = q^{\ell - k}|C_\beta|$ and $q^{\alpha_{k+1} - \alpha_k - 1}(|\Omega_\alpha| - q^{\ell - k}|\Omega_{\alpha'}|) \ge q^{\delta(\alpha)}$).
- `Papers.arxiv_2603_14247.PreliminaryBound` ([`Papers/arxiv_2603_14247/PreliminaryBound.lean`](Papers/arxiv_2603_14247/PreliminaryBound.lean)): Lemma `\label{lb}` (c) for $k < \ell - 1$ (`lemma_lb_part_c`), its strengthening (`lemma_lb_part_b_sharp`) and boundary lower bound (`lemma_lb_part_b_exceptional`), the field-size threshold $q_0(\ell)$ (`thresholdQ₀`, `thresholdQ₀_def`), strict monotonicity of $q_0(\ell)$, $\lim_{\ell \to \infty} q_0(\ell)/\ell = 1/\ln 2$, and Theorem `\label{ineq:prel}`.
- `Papers.arxiv_2603_14247.StringDecomposition` ([`Papers/arxiv_2603_14247/StringDecomposition.lean`](Papers/arxiv_2603_14247/StringDecomposition.lean)): right-row-reduced echelon (RREF) coordinates, string fiber decomposition of $\Omega_\alpha \setminus \Omega_{\alpha'}$, and Proposition `\label{ineq:dec}` (a)–(b).
- `Papers.arxiv_2603_14247.HyperplaneRestriction` ([`Papers/arxiv_2603_14247/HyperplaneRestriction.lean`](Papers/arxiv_2603_14247/HyperplaneRestriction.lean)): exterior-algebra wedge identification on $\Omega_{\widecheck{\alpha}}$, Proposition `\label{case1}` (using `Grassmannian.maxSchubertHyperplaneSection`), and the decomposability lifting bridge.
- `Papers.arxiv_2603_14247.StrictContainment` ([`Papers/arxiv_2603_14247/StrictContainment.lean`](Papers/arxiv_2603_14247/StrictContainment.lean)): strictly contained Schubert family $\mathfrak{S}_\alpha(\ell, V_m, \mathcal{B})$, Remark `\label{salpha}` (a)–(b), Proposition `\label{prop1}`, double-counting Lemma `\label{dc}`, and Remark `\label{trivialcases}` (II) ($\ell = m - 1$).
- `Papers.arxiv_2603_14247.SchubertSetup` ([`Papers/arxiv_2603_14247/SchubertSetup.lean`](Papers/arxiv_2603_14247/SchubertSetup.lean)): Plücker coordinates, RREF correspondence, basis dependence, truncation invariance, Schubert decomposability, `MWCCProp` (Conjecture `\label{conj}`), unconditional proof for consecutive indices (Remark `\label{where}` (c) and Remark `\label{trivialcases}` (I)), and Remark `\label{remnotcontain}`.
- `Papers.arxiv_2603_14247.MainTheorem` ([`Papers/arxiv_2603_14247/MainTheorem.lean`](Papers/arxiv_2603_14247/MainTheorem.lean)): Section 3 recalls (`Theorem \label{thm}`, Ghorpade–Singh Theorem 5.3, Remark `\label{where}` (a)), Lemma `\label{aux}`, Theorem `\label{main}`, Concluding Remark L1104–1108 ($q_0(2) = 2$, $q_0(3) < 4$), Section 1 Schubert and Grassmann code parameters and minimum-weight codeword characterization, and unconditional $\mathbb{F}_3$ ($\ell = 2$) and $\mathbb{F}_2$ ($\ell = 1$) non-vacuity witnesses.

Reusable paper-independent foundations were also formalized in `PaperLib.LinearAlgebra.Grassmannian.{Decomposable,FiniteCard,SchubertVariety,SchubertDecomposable,SchubertSectionFibers,SchubertLowerBound,SchubertSection}` and `PaperLib.InformationTheory.Coding.SchubertCode`.

## Statement Correspondence

| Source Reference (`Final_version__accepted_.tex`, `arXiv:2603.14247v2`) | Lean 4 Declaration (`Papers.arxiv_2603_14247.*`) |
| --- | --- |
| Section 1, Schubert & Grassmann code parameters (`L160–168`) | `schubertCode_parameters`, `grassmannCode_parameters`, `Grassmannian.finrank_schubertCode`, `Grassmannian.hammingMinDist_schubertCode` |
| Section 1 & Theorem `\label{main}`, minimum-weight codewords (`q > q₀(ℓ)` for `ℓ ≥ 2`) | `schubertCode_minWeight_iff_isSchubertDecomposableHyperplane` |
| Equations `\eqref{homcoor}`, `\eqref{pl2}`, `\eqref{em}` | `plucker_homcoor_eq_minor`, `plucker_rref_eq_minor`, `grassmannianEquivRREF` |
| Remark `\label{reduction}` (a), (b) | `exists_bases_schubertSubvariety_ne`, `schubertSubvarietyTruncatedEquiv`, `map_schubertSubvariety_truncated` |
| Equation `\eqref{commd1}`, non-degeneracy (`L283`, `L288`) | `mem_schubertSubvariety_iff_pluckerEmbedding`, `projectivizationSpan_pluckerEmbedding_schubertSubvariety` |
| Equation `\eqref{hypid}`, Remark `\label{rem1:dec}` (a), (b) | `wedgePairing_exteriorPower_apply`, `isDecomposable_iff_finrank_annihilatorSubspace_eq`, `isSchubertDecomposableHyperplane_of_fin_one` |
| Definition `\label{schdec}` | `Grassmannian.IsSchubertDecomposableElem`, `Grassmannian.IsSchubertDecomposableHyperplane`, `isSchubertDecomposableHyperplane_truncated_iff` |
| Theorem `\label{thm}` (Xiang 2008 / Ghorpade–Singh 2018) | `thm_maxSchubertHyperplaneSection`, `card_schubertHyperplane_le` |
| Conjecture `\label{conj}` (MWCC) | `MWCCProp`, `mwccProp_iff` |
| Remark `\label{where}` (a), (c) & Ghorpade–Singh Thm. 5.3 (`L388`) | `isSchubertDecomposableHyperplane_of_isDecomposable_and_card_eq`, `mwcc_of_isConsecutive`, `card_schubertHyperplane_of_isSchubertDecomposableHyperplane` |
| Equation `\eqref{schen}`, Lemma `\label{lem:ineq}`, Proposition `\label{upp}`, Remark `\label{schen1}` (a) | `card_schubertSubvariety_eq_sum`, `sum_pow_schubertDim_Iic_lt`, `natCard_schubertSubvariety_lt_pow_mul_pow_schubertDim`, `natCard_schubertSubvariety_eq_sum_dimCount` |
| Definition `\label{def1}` (a)–(e), Example (`L473–475`), Definition `\label{def2}` | `lastGapIndex`, `schubertStepPred`, `schubertTrunc`, `prefixIndex`, `prefixSchubertCell`, `example_computations`, `liftIndex`, `liftCell` |
| Lemma `\label{lemcell}`, Definition `\label{deflift}` | `mem_map_schubertSubvariety_stepPred_iff`, `missingCellIndices`, `mem_missingCellIndices_iff` |
| Lemma `\label{lb}` (a), (b), (c) (`L544–551`) | `natCard_schubertCell_liftIndex`, `lemma_lb_part_b`, `lemma_lb_part_c`, `lemma_lb_part_b_sharp`, `lemma_lb_part_b_exceptional` |
| Threshold $q_0(\ell)$, Theorem `\label{ineq:prel}` | `thresholdQ₀`, `thresholdQ₀_def`, `thresholdQ₀_two`, `thresholdQ₀_strictMono`, `thm_ineq_prel_real`, `thm_ineq_prel` |
| Equations `\eqref{st1}`, `\eqref{pivot}`, Proposition `\label{ineq:dec}` (a), (b) | `schubertComplement_eq_biUnion`, `stringFiberEquiv`, `prop_ineq_dec_a`, `prop_ineq_dec_b_real`, `prop_ineq_dec_b` |
| Remark `\label{remnotcontain}`, Proposition `\label{case1}` | `not_subset_stringFiber_of_contains_stepPred`, `prop_case1` |
| Strictly contained family $\mathfrak{S}_\alpha$, Remark `\label{salpha}` (a), (b) | `strictContainedFamily`, `remark_salpha_part_a`, `remark_salpha_part_b` |
| Proposition `\label{prop1}`, Lemma `\label{dc}` | `natCard_strictContainedFamily`, `natCard_strictContainedFamily_mem_ge`, `doubleCounting_mul_le`, `doubleCounting_real_le` |
| Lemma `\label{aux}` | `lemma_aux_real`, `lemma_aux` |
| Remark `\label{trivialcases}` (I), (II) | `mwcc_of_isConsecutive`, `card_schubertSection_of_succ_eq`, `isSchubertDecomposableHyperplane_of_isSchubertHyperplane_of_succ` |
| Theorem `\label{main}` ($q > q_0(\ell)$) | `thm_main_section_le`, `thm_main_mwcc`, `thm_main`, `thm_main_of_one_le` |
| Concluding Remark (`L1104–1108`: $q_0(2) = 2$, $q_0(3) < 4$, $\lim_{\ell \to \infty} q_0(\ell)/\ell = 1/\ln 2$) | `thresholdQ₀_three_lt_four`, `mwcc_of_ell_two`, `mwcc_of_ell_three`, `tendsto_thresholdQ₀_div_atTop` |
| Non-vacuity witnesses ($\mathbb{F}_3$, $\ell = 2$, $m = 4$, $\alpha = (1, 3)$; $\mathbb{F}_2$, $\ell = 1$, $m = 3$, $\alpha = (2)$) | `thm_main_nonvacuity_witness`, `thm_main_of_one_le_ell_one_witness` |

## Source & Attribution

- **Title:** *Towards the characterization of minimum weight codewords of Schubert codes*
- **Author(s):** Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen
- **Copyright:** Copyright © 2026 Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen (retained under CC BY 4.0).
- **Source:** [https://arxiv.org/abs/2603.14247](https://arxiv.org/abs/2603.14247) (`arXiv:2603.14247v2`); arXiv math.CO (2026)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2603.14247v2`). No endorsement by or affiliation with the original authors or copyright holders is implied.
