# Bluebirds and Mockingbirds Cannot Produce a Fixed-Point Combinator

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Takuma Imamura, *Bluebirds and mockingbirds cannot produce a fixed-point combinator* (`arXiv:2609.21765`).

## Source & Attribution

- **Title**: *Bluebirds and mockingbirds cannot produce a fixed-point combinator*
- **Author(s)**: Takuma Imamura
- **Copyright**: Copyright © 2026 Takuma Imamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21765 (`arXiv:2609.21765v3`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2609_21765.BMIBetaEtaFixedPointProblem` states the open $\beta\eta$-fixed-point question in Section 5 (`main.tex:1097–1099`) as a `Prop` definition without asserting or refuting it.

## Scope & Architecture

- All definitions, constructions, intermediate lemmas, theorems, corollaries, and examples from Sections 1–5 of `main.tex` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or `sorry`s.
- All declarations live inside `namespace Papers.arxiv_2609_21765` and reuse `Mathlib.Logic.Relation` and `PaperLib.Logic.ProofTheory.Rewriting` for rewriting relations, normal forms, confluence, and Church–Rosser uniqueness.
- As in the paper (where the variable set $\mathcal{V}$ is nonempty), the non-existence corollaries `bmi_no_fixedPointCombinator` and `bm_no_fixedPointCombinator` take `[Nonempty V]`, while the unresolved open problem `BMIBetaEtaFixedPointProblem` in Section 5 includes `Nonempty V` explicitly to avoid vacuous truth on an empty variable type.

## Module Map

| Module | Source sections | Main declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2609_21765.Terms` | Section 1.1–1.2 | `CombConst`, `bmiBasis`, `bmBasis`, `bwiBasis`, `CombTerm`, `CombTerm.iterApp`, `CombTerm.varCount`, `CombTerm.XFree`, `CombTerm.Closed`, `Contraction`, `WeakRed`, `WeakEq`, `IsFixedPointCombinator` |
| `Papers.arxiv_2609_21765.LeftmostInnermost` | Section 1.2 | `isHeadRedex`, `isSyntaxNormal`, `isSyntaxNormal_eq_true_iff`, `LeftmostInnermost`, `LeftmostInnermost.deterministic`, `liStep`, `existsUnique_leftmostInnermost_of_not_isNormalForm` |
| `Papers.arxiv_2609_21765.Normalisation` | Section 1.2 (`lem:li-normalisation`) | `ParDev`, `completeDev`, `weakRed_isConfluent`, `hasNormalForm_imp_acc`, `liSeq`, `liSeqOpt`, `weakRed_reflTransGen_iff_leftmostInnermost`, `liSeqOpt_terminates_iff_exists_hasNormalForm` |
| `Papers.arxiv_2609_21765.Traces` | Section 2.1–2.2 (`lem:infinite-events`, `lem:prefix`) | `ValidDupBasis`, `liStepInfo`, `liStepRule`, `infinite_dup_events`, `bmi_infinite_m_events`, `bwi_infinite_w_events`, `dupStepIdx`, `xTrace`, `TailEquiv`, `Alg`, `traceInv`, `traceInv_eq_of_reflTransGen_leftmostInnermost`, `shiftSeq`, `shiftQuot` |
| `Papers.arxiv_2609_21765.TraceAlgebra` | Section 2.3 (`thm:homomorphism`, `thm:identities`, `thm:invariance`), Section 3.2 (`lem:head-xs-shift-trace`) | `algMul`, `algMul_respects_tailEquiv`, `traceInv_app`, `bmi_algMul_identities`, `bwi_algMul_identities`, `traceInv_eq_of_weakEq_bmi`, `traceInv_eq_of_weakEq_bwi`, `traceInv_iterApp_var` |
| `Papers.arxiv_2609_21765.MainTheorem` | Section 3 (`lem:rightmost`, `lem:increase`, `cor:increasing`, `lem:separation`, `thm:main`, `cor:BM`) | `CombTerm.subtermAt`, `ContainsRightmost`, `rightmost_invariant_of_reflTransGen_leftmostInnermost`, `bmi_consecutive_m_dupVarCount_lt`, `bmi_px_trace_second_strictMono`, `not_tailEquiv_shiftSeq`, `bmi_traceInv_ne_iterApp_var`, `bmi_not_weakEq_iterApp_var`, `bmi_no_fixedPointCombinator`, `bm_not_weakEq_iterApp_var`, `bm_no_fixedPointCombinator` |
| `Papers.arxiv_2609_21765.Examples` | Section 4.1–4.3 (`ex:nonuniform`, `ex:nonstandard`, `ex:bwi`), Section 5 | `nonuniformFix`, `nonuniformFix_xTrace`, `nonuniformFix_traceInv_iterApp`, `statmanTermBM`, `statmanTermBMI`, `statmanTerm_reduces_iterApp`, `statmanTerm_xTrace`, `statmanTerm_not_weakEq_iterApp_var`, `statmanTermBM_not_weakEq_iterApp_var`, `bwiFixedPointComb`, `bwiFixedPointComb_isFixedPointCombinator`, `bwiFixedPointComb_xTrace`, `bwiFixedPointComb_traceInv_eq`, `bwiFixedPointComb_fails_rightmost`, `bwiFixedPointComb_constant_dupVarCount`, `LambdaTerm`, `toLambdaBMI`, `BetaEq`, `BetaEtaEq`, `bii_betaEq_i`, `bii_traceInv_ne_i`, `BMIBetaEtaFixedPointProblem` |
| `Papers.arxiv_2609_21765` | Root export | Re-exports all seven submodules |
