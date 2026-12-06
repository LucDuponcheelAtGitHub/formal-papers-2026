# Regular automorphisms of periodic $p'$-groups need not be splitting (`arXiv:2610.15360v1`)

Lean 4 formalization of Sections 1–6 of V. S. Atabekyan's preprint *Regular automorphisms of periodic $p'$-groups need not be splitting* (`arXiv:2610.15360v1`, 2026-10-31), giving a negative answer to V. D. Mazurov's question from the Kourovka Notebook (Problem 17.71(b)) for every prime $p \ge 3$.

## Formalization Notes

None.

All mathematical statements and proof steps in `arXiv:2610.15360v1` (dated `2026-10-31`) formalize directly without mathematical discrepancies.

## Axioms

All results in Sections 1–3 and the non-splitting lemma (Lemma `\ref{ns}`) are proved using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The centralizer deductions in Sections 4–6 (`Papers/arxiv_2610_15360/Centralizers.lean` and `Papers/arxiv_2610_15360/MainTheorem.lean`) additionally depend on a single `PaperLib` `@[megatheorem]` declaration:

- `Monoid.CoprodI.ivanovOlshanskii_centralizer_strictlyBurnsideProduct` (`PaperLib/GroupTheory/StrictlyBurnside/CentralizerPillar.lean`): the Ivanov–Ol'shanskii centralizer theorem for strictly Burnside $n$-products of involution-free groups with odd $n > 10^{10}$ (Ivanov 1993, *Trans. Moscow Math. Soc.* 54, §3; Ol'shanskii 1991, *Geometry of Defining Relations in Groups*, Ch. 11, §36, item 2, p. 403), cited as Lemma `\ref{IO}` in the paper.

## Source & Attribution

- **Title**: Regular automorphisms of periodic $p'$-groups need not be splitting
- **Author**: V. S. Atabekyan (Department of Mathematics, Yerevan State University, Armenia)
- **Copyright**: Copyright © 2026 V. S. Atabekyan (retained under CC BY 4.0)
- **Source**: [arXiv:2610.15360v1](https://arxiv.org/abs/2610.15360v1) (`arXiv:2610.15360v1`, dated `2026-10-31`)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint is distributed under CC BY 4.0 without warranties of any kind (see Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>); this Lean 4 formalization is likewise provided as-is without warranties.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2610_15360/*.lean`, `README.md`, and the supporting library modules under `PaperLib/GroupTheory/`) is an AI-generated work adapted from the source preprint, translating its definitions, lemmas, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This formalization covers all definitions, lemmas, and main results of Sections 1–6 of `arXiv:2610.15360v1`, including splitting automorphisms, strictly Burnside $n$-products $\bigcirc^n G_\mu$, the factor-order, periodicity, and non-splitting lemmas for $\langle a \rangle_p \bigcirc^q \langle b \rangle_q$, and the Section 4–6 centralizer and main theorem deductions (with Lemma `\ref{IO}` citing Ivanov 1993 and Ol'shanskii 1991).

## Module Structure & Source Correspondence

| Source location | Formalized declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1 (definitions & finite contrast) | `PaperLib.Group.IsPPrimeGroup`, `PaperLib.MulAut.IsSplitting`, `PaperLib.Group.HasNoInvolutions`, `PaperLib.MulAut.isSplitting_iff_fixedPointFree_of_finite_of_isPPrimeGroup` | `PaperLib/GroupTheory/Automorphism/SplittingAutomorphism.lean` |
| Section 2 (`\label{p2}`, `\eqref{gamma}`, `\eqref{N}`, `\eqref{alphabeta}`) | `Papers.arxiv_2610_15360.StrictlyBurnsidePair`, `gamma`, `burnsideRelSubgroup`, `alpha`, `beta`, `betaQuot`, `delta`, `elemA`, `elemB`, `normalClosureB`, `innerA`, `innerARestrict` | `Papers/arxiv_2610_15360/Construction.lean` |
| Section 3 (normal form) | `Papers.arxiv_2610_15360.existsUnique_normalForm` | `Papers/arxiv_2610_15360/Properties.lean` |
| Section 3 (Lemmas `\ref{a,b}`, `\ref{pq}`, `\ref{ab}`) | `orderOf_elemA`, `orderOf_elemB`, `isMulTorsion_strictlyBurnsidePair`, `orderOf_elemA_mul_elemB`, `exponent_strictlyBurnsidePair` | `Papers/arxiv_2610_15360/Properties.lean` |
| Section 3 (Lemmas `\ref{acap}`, `\ref{bFN}`) | `inf_zpowers_elemA_normalClosureB`, `mem_normalClosureB_iff_delta_beta_eq_one`, `exponent_normalClosureB`, `isPPrimeGroup_normalClosureB` | `Papers/arxiv_2610_15360/Properties.lean` |
| Section 4 (Lemma `\ref{IO}`) | `Monoid.CoprodI.ivanovOlshanskii_centralizer_strictlyBurnsideProduct`, `Monoid.Coprod.StrictlyBurnsideProduct.centralizer_inl_eq_zpowers`, `centralizer_inr_eq_zpowers` | `PaperLib/GroupTheory/StrictlyBurnside/CentralizerPillar.lean` |
| Section 4 (Lemma `\ref{1.2}`) | `centralizer_mem_zpowers_elemA`, `centralizer_mem_zpowers_elemB` | `Papers/arxiv_2610_15360/Centralizers.lean` |
| Section 5 (Lemmas `\ref{reg}`, `\ref{ns}`) | `innerARestrict_fixedPointFree`, `orderOf_innerARestrict`, `innerARestrict_regular_and_orderOf`, `innerARestrict_not_isSplitting` | `Papers/arxiv_2610_15360/Centralizers.lean` |
| Theorem `\ref{th}` & Section 6 (`\label{p6}`) | `regular_automorphism_not_splitting`, `normalClosureB_counterexample_mazurov`, `mazurov_problem_negative_answer`, `infinite_normalClosureB`, `infinite_strictlyBurnsidePair` | `Papers/arxiv_2610_15360/MainTheorem.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
