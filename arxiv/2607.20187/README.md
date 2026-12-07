# Phase Semantic Cut-Elimination for Intuitionistic Linear Logic with Fixed Points (`arXiv:2607.20187v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jun Suzuki, Charles Grellois, and Katsuhiko Sano,
*Phase Semantic Cut-elimination for Intuitionistic Linear Logic with Fixed Points*
(`arXiv:2607.20187v1`, EPTCS 449, 2026, pp. 221–238, DOI `10.4204/EPTCS.449.14`).

## Formalization Notes

- **Syntax and $\alpha$-equivalence**: Well-formed $\mu\mathbf{IMALL}$ formulas (`MuIMALLFormula V A`) are formalized using a locally nameless representation over an arbitrary variable type `V` and atom type `A` (disjoint by construction via `V ⊕ A`), so $\alpha$-equivalent formulas are definitionally equal (`mu_alpha_equiv`, `nu_alpha_equiv`), while the positivity restriction on $\mu x. A$ and $\nu x. A$ is enforced in the formula type itself. Results requiring fresh bound variables (Lemma 3.4 and Section 5) assume `[Infinite V]`, generalizing a countably infinite variable set.
- **Cut-free functoriality**: Lemma 3.4 (`MuIMALLProves.functoriality`) is proved uniformly for both $\mu\mathbf{IMALL}$ (`allowCut = true`) and cut-free $\mu\mathbf{IMALL}^-$ (`allowCut = false`), matching its cut-free application in the proof of Lemma 5.3.

## Source & Attribution

- **Title**: *Phase Semantic Cut-elimination for Intuitionistic Linear Logic with Fixed Points*
  (also titled *Phase Semantic Cut-elimination for Intuitionistic Linear Logic with Least and
  Greatest Fixed Points* in the source metadata)
- **Author(s)**: Jun Suzuki, Charles Grellois, Katsuhiko Sano
- **Copyright**: Copyright © 2026 Jun Suzuki, Charles Grellois, Katsuhiko Sano (retained by the
  authors under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2607.20187 (`arXiv:2607.20187v1`); EPTCS 449, 2026,
  pp. 221–238; DOI `10.4204/EPTCS.449.14`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided without warranties as set out in
  Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 formalization in `Papers/arxiv_2607_20187.lean`
  and `Papers/arxiv_2607_20187/*.lean`, together with `README.md`, is an
  AI-generated adaptation translating the mathematical definitions, lemmas, propositions, and
  theorems of the source preprint into Lean 4. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope and Module Overview

The formalization covers all definitions, lemmas, propositions, theorems, and corollaries in
Sections 2–5 of the paper under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`s, no custom axioms, and no conditional or open-conjecture
assumptions. All paper-specific declarations live in `namespace Papers.arxiv_2607_20187` and are
re-exported by [`Papers/arxiv_2607_20187.lean`](Papers/arxiv_2607_20187/).

General intuitionistic phase spaces and phase closure operators (Section 2, Definition 2.2 and
Propositions 2.3–2.4) are developed in `PaperLib.Logic.LinearLogic.PhaseSpace`
(`LinearLogic.setLolli`, `LinearLogic.IntuitionisticPhaseSpace`,
`LinearLogic.IntuitionisticPhaseSpace.closure`,
`LinearLogic.IntuitionisticPhaseSpace.toClosureOperator`,
`LinearLogic.IntuitionisticPhaseSpace.ofGenerator`).

| Module | Paper section (`example.tex`) | Main Lean declarations |
|:--- |:--- |:--- |
| [`IMALL.lean`](Papers/arxiv_2607_20187/IMALL.lean) | Section 2 (Table 1, Lemma 2.1, Props. 2.5–2.6, Def. 2.7, Props. 2.8–2.10, Cor. 2.11) | `IMALLFormula`, `IMALLDeriv`, `IMALLProves`, `IMALLProves.inv_lolliR`, `IMALLProves.inv_tensorL`, `IMALLPhaseModel`, `IMALLProves.soundness`, `imallSyntacticModel`, `imallSyntacticModel_singleton_mem_and_subset`, `imall_cutFree_completeness`, `imall_cut_elimination_empty`, `imall_cut_elimination` |
| [`Syntax.lean`](Papers/arxiv_2607_20187/Syntax.lean) | Section 3.1 (Syntax $\mathcal{L}_\mu$, positivity, $\alpha$-equivalence, Def. 3.1, Remark 3.2) | `MuRawFormula`, `MuIMALLFormula`, `MuIMALLFormula.freeVars`, `MuIMALLFormula.IsPosVar`, `MuIMALLFormula.IsNegVar`, `MuIMALLFormula.mu`, `MuIMALLFormula.nu`, `MuIMALLFormula.mu_alpha_equiv`, `MuIMALLFormula.nu_alpha_equiv`, `MuIMALLFormula.psubst`, `MuIMALLFormula.substTuple`, `MuIMALLFormula.subst` |
| [`Sequent.lean`](Papers/arxiv_2607_20187/Sequent.lean) | Sections 3.2–3.3 (Sequent calculus $\mu\mathbf{IMALL}$, Lemma 3.3, Lemma 3.4) | `MuIMALLDeriv`, `MuIMALLProves`, `MuIMALLProves.inv_lolliR`, `MuIMALLProves.inv_tensorL`, `MuIMALLProves.functoriality_psubst`, `MuIMALLProves.functoriality_tuple`, `MuIMALLProves.functoriality` |
| [`PhaseSemantics.lean`](Papers/arxiv_2607_20187/PhaseSemantics.lean) | Section 4 (Defs. 4.1–4.2, Lemmas 4.3–4.4) | `MuPhaseSpace`, `MuPhaseModel`, `MuPhaseSpace.interp`, `MuPhaseSpace.interp_mu`, `MuPhaseSpace.interp_nu`, `MuPhaseModel.IsAdmissible`, `MuPhaseModel.isAdmissible_of_candidates_eq_closedSets`, `MuPhaseModel.monotonicity`, `MuIMALLProves.soundness`, `MuIMALLProves.soundness_empty` |
| [`CutElimination.lean`](Papers/arxiv_2607_20187/CutElimination.lean) | Section 5 (Def. 5.1, Lemmas 5.2–5.3, 5.5–5.6, Theorem 5.7) | `muPrCf`, `muSyntacticSpace`, `muSyntacticCandidates`, `muSyntacticModel`, `muSyntactic_fundamental`, `muSyntactic_singleton_mem_and_subset`, `isAdmissible_muSyntacticModel`, `muIMALL_cutFree_completeness`, `muIMALL_cut_elimination` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Logic.LinearLogic Papers.arxiv_2607_20187
lake exe runLinter --no-build PaperLib.Logic.LinearLogic Papers.arxiv_2607_20187
lake exe module-system PaperLib Papers
lake exe axioms --module PaperLib.Logic.LinearLogic
lake exe axioms --module Papers.arxiv_2607_20187
```
