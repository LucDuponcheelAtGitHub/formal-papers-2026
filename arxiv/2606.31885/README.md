# Halo Semantics for Modal Logic (`arXiv:2606.31885v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yoàv Montacute**, *Halo Semantics for Modal Logic*, `arXiv:2606.31885`
(`arXiv:2606.31885v1`), published in *Electronic Proceedings in Theoretical Computer Science*
(EPTCS) 447, 2026, pp. 623–635, DOI `10.4204/EPTCS.447.35`.

## Scope

Every definition, construction, worked example, lemma, proposition, theorem, and corollary in the
compiled paper (`main.tex`) is formalized inside
`namespace Papers.arxiv_2606_31885` and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or unproved
conjecture hypotheses.

Where converse modal correspondence results construct a valuation witnessing a topological
property (such as Proposition 6.11 characterizing $T_1$ spaces and the converse direction of
Lemma 6.17 characterizing $\omega$-scatteredness via Löb's axiom), the type of propositional
variables `K` carries `[Nonempty K]`, matching the paper's standing convention (`main.tex`,
Section 3.1: a set $\mathrm{Prop} = \{p, q, r, \dots\}$ of propositional variables).

## Module Map

| Module | Paper Section(s) | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv-2606.31885/Nonstandard.lean` | Section 2 (`2.1`–`2.2`) | Subset language `subsetLanguage`, polysaturated `NonstandardExtension`, `ofGoodUltrafilter` via Kunen's countably incomplete good ultrafilters, star-map transfer lemmas (`lem:star`), `halo`, `beacon`, and nonstandard characterizations of closure, closed/open sets, derived sets, isolated points, $T_1$, and $T_2$ (`prop:nschar`). |
| `Papers/arxiv-2606.31885/HilbertSystems.lean` | Preliminaries (`Sections 4–6`) | Normal modal Hilbert systems $\mathsf{S4}$, $\mathsf{K4}$, $\mathsf{wK4}$, and $\mathsf{GL}$ (`ModalSystem`, `ModalProvable`), derived rules, derivability of Axiom `4` in $\mathsf{GL}$, and Kripke frame soundness. |
| `Papers/arxiv-2606.31885/KripkeCompleteness.lean` | Preliminaries (`Sections 4–6`) | Finite-frame Kripke countermodels for $\mathsf{S4}$, $\mathsf{K4}$, and $\mathsf{GL}$, plus Zorn maximal-consistent-set Kripke countermodels for $\mathsf{wK4}$. |
| `Papers/arxiv-2606.31885/HaloSemantics.lean` | Sections 3–4 (`3.1`–`3.2`, `4`) | `TopModel`, parameterized `haloDiamond` (`def:excl`), canonical exclusions `exclSt`, `exclC`, `exclD`, `exclNs`, multimodal language `MultiHaloFormula`, inclusion/incomparability (`prop:order`) and decomposition (`prop:decomp`), worked examples on $\mathbb{R}$ (`ex:R`) and the Sierpiński space (`ex:sierpinski`), specialization-preorder semantics (`prop:stgeneral`), $T_1$ collapse (`cor:stdeg`), and Alexandroff $\mathsf{S4}$ completeness for $\Diamond_{\mathrm{st}}$ (`cor:stalexandroff`). |
| `Papers/arxiv-2606.31885/TreeMorphisms.lean` | Sections 5.2 & 6.3 (`BEG`) | Classical Cantor derivative semantics `derivedTruthSet`, $d$-morphisms `IsDMorphism`, and the Bezhanishvili–Esakia–Gabelaia metrizable (and scattered for finite irreflexive frames) tree space `BEGSpace`. |
| `Papers/arxiv-2606.31885/ClosureDerivative.lean` | Section 5 | Closure equivalence (`prop:clequiv`), McKinsey–Tarski $\mathsf{S4}$ completeness on all and finite spaces, Cantor derivative equivalence (`prop:dequiv`), nonstandard halo proof of Axiom $\mathsf{w4}$ (`thm:wK4`), $T_D$ spaces `TDSpace`, finite cluster filtration for $\mathsf{wK4}$, and Esakia $\mathsf{wK4}$ completeness on all and finite spaces (`thm:soundd`(i)). |
| `Papers/arxiv-2606.31885/NonstandardOperator.lean` | Sections 6.1–6.2 | Basic validities of $\Diamond_{\mathrm{ns}}$ (`prop:nsbasic`), failure of Axiom $\mathsf{T}$ on $\mathbb{R}$ (`prop:nsrefl`), $\omega$-accumulation `omegaAcc` (`keyprop`, `thm:omegaacc`), Axiom $K$ (`lem:nsK`), $T_1$ coincidence with $\Diamond_d$ (`thm:coincide`, `cor:T1axioms`), finite degeneracy and failure of FMP (`thm:degenerate`, `cor:nofmp`), Kripke undefinability (`prop:nonKripke`), bimodal $T_1$ characterization (`prop:T1char`), $\omega$-perfect sets and $\omega$-scattered spaces (`def:omegaperf`), closedness of $\omega(A)$ (`lem:omegaclosed`), and $\omega$-Cantor–Bendixson (`thm:omegaCB`). |
| `Papers/arxiv-2606.31885/TopologicalCompleteness.lean` | Sections 5.2 & 6.3 | Esakia $\mathsf{K4}$ completeness for $\Diamond_d$ over $T_D$ and $T_1$ spaces (`thm:soundd`(ii)), unconditional transitivity $\omega(\omega(A)) \subseteq \omega(A)$ (`thm:nsK4`), $\mathsf{K4}$ completeness for $\Diamond_{\mathrm{ns}}$ over infinite spaces (`thm:nscompleteness`), Löb's axiom correspondence with $\omega$-scatteredness (`thm:GLchar`), $\mathsf{GL}$ completeness for $\Diamond_{\mathrm{ns}}$ over infinite $\omega$-scattered spaces (`cor:GLcomplete`), and non-discrete joint non-vacuity witness. |

## Formalization Notes

Author: Yoàv Montacute (`arXiv:2606.31885`, version `arXiv:2606.31885v1`, EPTCS 447, 2026,
pp. 623–635, DOI `10.4204/EPTCS.447.35`).

None.

## Source & Attribution

- **Title**: *Halo Semantics for Modal Logic*
- **Author(s)**: Yoàv Montacute
- **Copyright**: Copyright © 2026 Yoàv Montacute (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31885 (`arXiv:2606.31885`, version `arXiv:2606.31885v1`);
  DOI: https://doi.org/10.4204/EPTCS.447.35; *Electronic Proceedings in Theoretical Computer
  Science* (EPTCS) 447, 2026, pp. 623–635.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2606.31885.lean` and
  `Papers/arxiv-2606.31885/*.lean`) and companion `README.md` documentation are an
  AI-generated mathematical formalization adapted from the source paper. No endorsement by or
  affiliation with the original author or copyright holder is implied.
