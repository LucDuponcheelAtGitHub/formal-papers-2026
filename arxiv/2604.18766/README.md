# A Taxonomy for Controlling (In)consistency (`arXiv:2604.18766`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcelo E. Coniglio and Rafael Ongaratto, *A taxonomy for controlling (in)consistency* (`arXiv:2604.18766`). All definitions, lemmas, theorems, and corollaries of the source paper are formalized and proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *A taxonomy for controlling (in)consistency*
- **Author(s)**: Marcelo E. Coniglio, Rafael Ongaratto
- **Copyright**: Copyright © 2026 Marcelo E. Coniglio, Rafael Ongaratto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18766 (`arXiv:2604.18766v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2604_18766` and are exported through [arxiv-2604.18766.lean](Papers/arxiv_2604_18766/):

- **[Syntax.lean](Papers/arxiv_2604_18766/Syntax.lean)**: Propositional LFI language $\mathcal{L}_\Sigma$ (`Formula`), derived connectives ($\leftrightarrow$, $\sim$, $\bullet$, $\circ^n$), Tarskian and finitary consequence relations, maximal non-trivial sets and Lindenbaum's lemma (`exists_maximalNonTrivial`), Hilbert derivability (`HilbertDeriv`), the deduction metatheorem (`deduction_theorem`), and axiom systems for $\mathrm{CPL}^+$, $\mathrm{mbC}$, $\mathrm{mbCciw}$, $\mathrm{mbCci}$, $\mathrm{Cbr}$, $\mathrm{CPL}$, and the hierarchy $L_n^k$ (`LnkAx`). Proves $\vdash_{\mathrm{mbCci}} \circ^k\alpha$ for $k \ge 2$ (`mbCci_circIter`) and $\vdash_{\mathrm{mbCciw}} \circ\alpha \leftrightarrow {\sim}(\alpha \land \neg\alpha)$.
- **[Semantics.lean](Papers/arxiv_2604_18766/Semantics.lean)**: Non-deterministic matrices (`NMatrix`, `IsNMatrixVal`, `NMatrixEntails`), restricted Nmatrices (`RNMatrix`, `RNMatrixEntails`), the 5-element snapshot domain $\mathbb{B}_1^0$ (`Snapshot3`, cardinality 5) and 3-element snapshot domain $\mathbb{B}_0$ (`Snapshot2`, cardinality 3), swap-structure Nmatrices $\mathcal{M}_1^0, \mathcal{M}_1^1, \mathcal{M}_1^2, \mathcal{M}_0, \mathcal{M}_0^0, \mathcal{M}_0^1, \mathcal{M}_1$, and the uniform RNmatrices $\mathcal{R}_n^k$ (`rnMatrixRnk`).
- **[BasicLCC.lean](Papers/arxiv_2604_18766/BasicLCC.lean)**: Bivaluations (`IsL10Val`, `IsL11Val`, `IsL12Val`), representation theorem (`representation_L10`), and soundness and completeness for $L_1^0$ (`soundness_L10`, `completeness_val_L10`, `completeness_L10`), $L_1^1$ (`soundness_L11`, `completeness_val_L11`, `completeness_L11`), and $L_1^2$ (`soundness_completeness_L12`), together with soundness, completeness, and the skepticism non-derivability theorem (`mbCciw_not_deriv_circIter`) for $\mathrm{mbCciw}$, $L_0^0 = \mathrm{mbCci}$, $L_0^1 = \mathrm{Cie}$, and $\mathrm{Cbr}$.
- **[MatrixLogic.lean](Papers/arxiv_2604_18766/MatrixLogic.lean)**: Universal-algebraic matrix logics built on Mathlib's `FirstOrder.Language`, `FirstOrder.Language.Term`, and `FirstOrder.Language.Substructure`. Proves the submatrix inclusion lemma (`submatrix_isSublogic`), the maximality criterion (`submatrix_isMaximalWrt`, generalizing Theorem 2.4 of Coniglio et al. 2019 by dropping unused finiteness and Boolean-subalgebra hypotheses), and the general semantical recovery theorem (`submatrix_recovery`), together with the equivalence `Formula.equivTerm : Formula Atom ≃ lfiLang.Term Atom`.
- **[LFI3.lean](Papers/arxiv_2604_18766/LFI3.lean)**: Linear order $F < f < b < t < T$ on `Snapshot3`, the 5-valued twist structure $T_{\mathbf{2}}$ (`twistLFI3`), classicality of strong negation $\sim$ (`lfi3_strongNeg_properties`), sublogic inclusions into $\mathrm{CPL}$ and $\mathrm{LFI1}$ (`lfi3_isSublogic_cpl`, `lfi3_isSublogic_lfi1`), maximality of $\mathrm{LFI3}$ with respect to $\mathrm{LFI1}$ (`lfi3_isMaximalWrt_lfi1`), the axiomatization $\mathrm{LFI1} = \mathrm{LFI3} + (\mathrm{cc})$ (`lfi1_eq_lfi3_plus_cc`), the congruence connective $\equiv$ (`eval_congrLFI3_mem_D10_iff`, `congrLFI3_isCongruence`), the Hilbert calculus `LFI3Ax` (axioms A1--A6) with soundness and completeness (`soundness_completeness_LFI3`), the six inconsistency/consistency properties (`lfi3_properties`), the recovery operators $\circ^*$ and $\circ^\#$ (`circStar_is_consistency_operator`, `lfi3_circStar_cc`), and recovery of $\mathrm{LFI1}$ and $\mathrm{CPL}$ inside $\mathrm{LFI3}$ (`recovery_LFI1_in_LFI3`, `recovery_CPL_in_LFI3`).
- **[RNMatrixHierarchy.lean](Papers/arxiv_2604_18766/RNMatrixHierarchy.lean)**: Validity of $(\mathrm{cc}^n)$ in $\mathcal{R}_n^0$ (`rnMatrixRn0_valid_ccn`) and of $(\mathrm{ip}^1)$ in $\mathcal{R}_n^2$ (`rnMatrixRn2_valid_ip1`), canonical RNmatrix valuation from maximal non-trivial sets (`canonicalSnapshot2_mem_rnMatrixRn0`), the induction theorem $\vdash_{L_n^k} \circ^j\alpha \leftrightarrow \circ^j\neg\alpha$ (`theorem_savior`), strong soundness and completeness of $L_n^k$ with respect to $\mathcal{R}_n^k$ (`soundness_Lnk_strong`, `completeness_Lnk_strong`, `soundness_completeness_Lnk`), explosion of $\neg\circ^m\alpha$ for $m \ge n + 2$ (`neg_circIter_explodes`), `coro_fixpoint`, and the Fixed Point Theorem $L_n^{n+1} = L_n^m$ (`fixed_point_theorem`, `fixed_point_theorem_rnMatrix`).

## Correspondence with Source Paper (`arXiv:2604.18766`)

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Def. `mbc`, `mbcciw`, `mbcci`, `definicao geral` (L105--136) | `mbCAx`, `mbCciwAx`, `mbCciAx`, `LnkAx` |
| Thm. `bolinha dupla teorema` (L123) | `mbCci_circIter` |
| Def. `l_um_zero`, `semantica_1` (L149--176) | `L10Ax`, `Snapshot3`, `D10`, `nmatrixM10` |
| Thm. `soundness` for $L_1^0$ (L199) | `soundness_L10`, `nmatrixM10_valid_cc1`, `nmatrixM10_valid_ciw` |
| Def. `maximal non trivial`, `valuation function` (L233--250) | `IsMaximalNonTrivial`, `IsL10Val` |
| Thm. `valuation2`, `completeness-val`, `representation theorem`, `completeness` (L255--297) | `maximalNonTrivial_induces_L10Val`, `completeness_val_L10`, `representation_L10`, `completeness_L10` |
| Defs. & Thms. for $L_1^1$ and $L_1^2$ (L313--425) | `L11Ax`, `nmatrixM11`, `soundness_L11`, `IsL11Val`, `completeness_val_L11`, `completeness_L11`, `L12Ax`, `nmatrixM12`, `soundness_completeness_L12` |
| Def. `twist:LFI3` & strong negation Thm. (L459--493) | `twistLFI3`, `lfi3Matrix`, `lfi3_strongNeg_properties` |
| Lemma `IncMat`, Thm. (CPL), Thm. `sublogiclfi1` (L497--511) | `submatrix_isSublogic`, `lfi3_isSublogic_cpl`, `lfi3_isSublogic_lfi1` |
| Def. 2.1, Lemma `maximalitylemma`, Thm. `maximalitylfi3`, Cor. `corollary` (L516--551) | `IsMaximalWrt`, `submatrix_isMaximalWrt`, `lfi3_isMaximalWrt_lfi1`, `lfi1_eq_lfi3_plus_cc` |
| Def. $\equiv$ & congruence Thm. (L562--578) | `Formula.congrLFI3`, `eval_congrLFI3_mem_D10_iff`, `congrLFI3_isCongruence` |
| Hilbert calculus for $\mathrm{LFI3}$ & Soundness/Completeness (L588--607) | `LFI3Ax`, `soundness_completeness_LFI3` |
| Six properties in $\mathrm{LFI3}$ (L613--629) | `lfi3_properties` |
| Defs. $\circ^*, \circ^\#$, consistency operator Thm., Thm. `geralzao`, recovery Thms. (L645--724) | `Formula.circStar`, `Formula.circHash`, `circStar_is_consistency_operator`, `submatrix_recovery`, `recovery_LFI1_in_LFI3`, `recovery_CPL_in_LFI3` |
| Swap structures for $\mathrm{mbCciw}$, $L_0^0$, $L_0^1$ (L764--820) | `Snapshot2`, `D0`, `nmatrixM0`, `nmatrixM00`, `nmatrixM01`, `soundness_completeness_mbCciw`, `mbCciw_not_deriv_circIter`, `soundness_completeness_L00`, `soundness_completeness_L01` |
| Def. `def:RNmatrix`, Thm. $\vDash_{\mathcal{R}_n^0} \circ^{n+2}\alpha$, Thm. `completenessL2` (L851--919) | `RNMatrix`, `rnMatrixRn0`, `rnMatrixRn0_valid_ccn`, `canonicalSnapshot2_mem_rnMatrixRn0` |
| Defs. $\mathcal{R}_n^1, \mathcal{R}_n^2, \mathcal{R}_n^k$, Thm. $(\mathrm{ip}^1)$, Soundness, `theorem_savior`, Completeness (L934--1000) | `rnMatrixRn1`, `rnMatrixRn2`, `rnMatrixRnk`, `rnMatrixRn2_valid_ip1`, `soundness_Lnk`, `theorem_savior`, `completeness_Lnk`, `soundness_completeness_Lnk` |
| Lemma, Cor. `coro:fixpoint`, Fixed Point Theorem (L1025--1038) | `neg_circIter_explodes`, `coro_fixpoint`, `fixed_point_theorem`, `fixed_point_theorem_rnMatrix` |
