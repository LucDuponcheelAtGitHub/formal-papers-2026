# Modal Measurable Logics via a Modal Loomis–Sikorski Representation Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor statement discrepancies identified in the compiled LaTeX source
`aiml.tex` of Nick Bezhanishvili, Jim de Groot, and Lawrence S. Moss,
*Modal Measurable Logics via a Modal Loomis-Sikorski Representation Theorem* (`arXiv:2606.31862`,
EPTCS 447, 2026, pp. 158–172), together with the formal repairs used in `Papers/arxiv_2606_31862/`
and compiling counterexamples in `Papers/arxiv_2606_31862/Errata.lean`.

### 1. Definition 3.1 (`aiml.tex:353`): Abbreviation for Falsum $\bot$

- **Source statement**: Definition 3.1 (`aiml.tex:352-354`) defines binary disjunction
  $\varphi \vee \psi := \bigvee(\varphi, \psi, \psi, \psi, \ldots)$ and then writes
  $\bot := p \vee \neg p$, defining $\top, \to, \bigwedge, \wedge$, and $\Box$ as expected.
- **Note**: In classical Boolean and $\sigma$-modal semantics, $p \vee \neg p$ defines verum
  $\top$ rather than falsum $\bot$ (which should be $\bot := \neg(p \vee \neg p)$). If $\bot$ were
  defined as $p \vee \neg p$, then $\Diamond \bot = \bot$ would fail whenever $\Diamond \top \ne \bot$,
  and $\bot$ would evaluate to $\top$ in every nontrivial $\sigma$-modal algebra.
- **Counterexample and repair (`Papers/arxiv_2606_31862/Errata.lean`)**:
  - `sourceBotFormula` encodes $p_0 \vee \neg p_0$. On the nontrivial complex algebra
    `bernoulliMMMSpace.ComplexAlgebra` of the Bernoulli marked modal measurable space from Example 6.2,
    `source_bot_formula_eval_eq_top` and `source_bot_formula_eval_ne_bot` prove that
    `sourceBotFormula.eval v = ⊤ ≠ ⊥` for every valuation `v`.
  - In `Papers/arxiv_2606_31862/Syntax.lean`, `Formula.top` is defined as
    `Formula.or (.var 0) (.neg (.var 0))` and `Formula.bot` as `Formula.neg Formula.top`, for which
    `repaired_bot_formula_eval_eq_bot` proves `Formula.bot.eval v = ⊥` in every $\sigma$-modal algebra.

### 2. Definition 6.1 (`aiml.tex:759-765`): Descending-Chain Hypothesis in Marked Modal Measurable Spaces

- **Source statement**: Definition 6.1 (`aiml.tex:753-766`) defines a marked modal measurable space
  (`mmm`-space) $(X, R, \Sigma, N)$ by requiring that $N$ is a modal $\sigma$-ideal on
  $\mathfrak{F}^+ = (\Sigma, \ddiamond)$ such that for *all* countable collections of measurable sets
  $(a_n)_{n \in \omega}$,
  \[
    \bigcap_{n \in \omega} a_n \in N \implies \bigcap_{n \in \omega} \ddiamond a_n \in N.
  \]
- **Note**: Without restricting $(a_n)_{n \in \omega}$ to descending chains
  $a_0 \supseteq a_1 \supseteq a_2 \supseteq \cdots$ (matching Definition 4.1, `aiml.tex:433-440`), this
  condition fails even for finite discrete modal measurable spaces with $N = \{\emptyset\}$ whose
  complex algebras are measurable $\sigma$-modal algebras, as well as for the canonical Baire
  `mmm`-space constructed in the proof of Theorem 8.6 (`aiml.tex:1160-1165`) from an arbitrary
  measurable $\sigma$-modal algebra.
- **Counterexample and repair (`Papers/arxiv_2606_31862/Errata.lean`)**:
  - `twoPointUniversalMMS` is the two-point discrete modal measurable space
    $(\{0, 1\}, R_{\mathrm{univ}}, \mathcal{P}(\{0, 1\}))$ with $N = \{\emptyset\}$.
    `twoPointUniversal_complexAlgebra_measurable` proves that its complex algebra is a nontrivial
    measurable $\sigma$-modal algebra, while `twoPointUniversal_alternating_counterexample` constructs
    the alternating sequence $a_n = \{\mathrm{decide}(n \bmod 2 = 0)\}$ and proves
    $\bigcap_{n \in \mathbb{N}} a_n = \emptyset \in N$ whereas
    $\bigcap_{n \in \mathbb{N}} \ddiamond a_n = \{0, 1\} \notin N$.
  - In `Papers/arxiv_2606_31862/MarkedSpaces.lean`, `MarkedModalMeasurableSpace.cinf_diamond_mem`
    includes the antitone hypothesis `Antitone a` ($a_0 \supseteq a_1 \supseteq \cdots$). With this
    hypothesis, `MarkedModalMeasurableSpace.instMeasurableSigmaModalAlgebra` proves that the complex
    algebra $\mathfrak{F}^\dagger = (\Sigma, \ddiamond)/N$ of every `mmm`-space is a measurable
    $\sigma$-modal algebra, and `MarkedModalMeasurableSpace.ofStoneSpectrum` constructs the canonical
    Baire `mmm`-space of every measurable $\sigma$-modal algebra to establish Theorem 8.6
    (`mls_sound_and_complete_mmm`).

## Source & Attribution

- **Title**: *Modal Measurable Logics via a Modal Loomis-Sikorski Representation Theorem*
- **Author(s)**: Nick Bezhanishvili, Jim de Groot, Lawrence S. Moss
- **Copyright**: Copyright © 2026 Nick Bezhanishvili, Jim de Groot, Lawrence S. Moss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31862 (`arXiv:2606.31862v1`); DOI: https://doi.org/10.4204/EPTCS.447.9; EPTCS 447, 2026, pp. 158-172
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of every mathematical definition, lemma,
proposition, theorem, and worked example in *Modal Measurable Logics via a Modal Loomis-Sikorski
Representation Theorem* (`arXiv:2606.31862`, compiled source `aiml.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All paper-specific declarations live inside `namespace Papers.arxiv_2606_31862` and are built
directly on canonical algebraic, order-theoretic, topological, and measure-theoretic types from
`Mathlib` and `PaperLib` (`SigmaBooleanAlgebra`, `SigmaIdeal`, `IsSigmaStoneSpace`,
`IsBaireNullSet`, `SigmaModalAlgebra`, `MeasurableSigmaModalAlgebra`, `ModalSigmaIdeal`,
`ModalSigmaField`, `IsSigmaModalSpace`, `IsMeasurableSigmaModalSpace`, `modalBaireField`,
`modalBaireNullIdeal`).

## Section-to-Module Mapping

| Paper Section | Compiled Results (`aiml.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §2 Stone & Jónsson–Tarski duality | Stone & $\sigma$-Stone duality (`thm:dual-sba`), Jónsson–Tarski duality | `PaperLib.Order.SigmaBoolean.Basic`, `PaperLib.Logic.SigmaModalAlgebra.Basic` | `SigmaBooleanAlgebra`, `IsSigmaStoneSpace`, `StoneSpectrum.instIsSigmaStoneSpace`, `IsModalSpace` |
| §3 $\sigma$-modal logic & $\mathsf{MLS}$ | Language $\mathcal{L}_\sigma$ (Def. 3.1), logics $\mathsf{K}_\sigma \oplus \mathrm{Ax}$ & $\mathsf{MLS} \oplus \mathrm{Ax}$ with `(IDC)` (Def. 3.2), derived rules | `Papers/arxiv_2606_31862/Syntax.lean` | `Formula`, `Provable`, `KSigmaProvable`, `MLSProvable`, `prov_bigAnd_elim`, `prov_rule_bigAnd`, `prov_necessitation`, `prov_box_bigAnd_iff` |
| §4 Algebraic semantics | (Measurable) $\sigma$-modal algebras (Def. 4.1), compactness remark (Rem. 4.2), modal $\sigma$-ideal quotients (Def. 4.3–Prop. 4.5), algebraic completeness (`thm:alg-comp`) | `Papers/arxiv_2606_31862/AlgebraicSemantics.lean` | `Formula.eval`, `AlgValid`, `SigmaMAValid`, `MMAValid`, `LindenbaumAlgebra`, `ksigma_sound_and_complete`, `mls_sound_and_complete` |
| §5 Modal measurable spaces | Modal measurable spaces & models (Def. 5.1–5.3), measurability of truth sets (Lem. 5.2), complex algebra $\mathfrak{F}^+$ (Lem. 5.4), pointwise measurable compactness (`lem:ls`), $\omega$-counterexample (Ex. 5.7), soundness (Thm. 5.8) | `Papers/arxiv_2606_31862/ModalMeasurableSpaces.lean` | `ModalMeasurableSpace`, `ModalMeasurableModel`, `truthSet_mem`, `IsPointwiseMeasurablyCompact`, `nonempty_measurableSigmaModalAlgebra_iff_isPointwiseMeasurablyCompact`, `natUniversalMMS`, `ksigma_sound_mms`, `mls_sound_pmms` |
| §6 Marked modal measurable spaces | `mmm`-spaces & $\mathfrak{F}^\dagger$ (Def. 6.1), measure-preserving systems & Bernoulli map on $[0,1]$ (`bernoulli`), `mmm`-models (Def. 6.3), soundness (`thm:mls-sound`) | `Papers/arxiv_2606_31862/MarkedSpaces.lean` | `MarkedModalMeasurableSpace`, `MarkedModalMeasurableSpace.instMeasurableSigmaModalAlgebra`, `ofMeasurePreserving`, `bernoulliMap`, `measurePreserving_bernoulliMap`, `bernoulliMMMSpace`, `markedTruthSet`, `mls_sound_mmm` |
| §7 Restricted Jónsson–Tarski duality | Baire null-sets (Def. 7.1), (measurable) $\sigma$-modal spaces (Def. 7.2), object duality (`thm:JT-restriction`), meagreness (Rem. 7.4) | `Papers/arxiv_2606_31862/Completeness.lean` | `jonssonTarski_sigmaModalAlgebra_iff`, `jonssonTarski_measurableSigmaModalAlgebra_iff`, `baireNullSet_isMeagre` |
| §8 Modal Loomis–Sikorski & completeness | Modal $\sigma$-fields & $\mathrm{Baire}(\mathbb{X})$ (Def. 8.1–8.2), modal Baire null-ideal & unique clopen representatives (Lem. 8.3–8.4), Modal Loomis–Sikorski (`thm:modal-LS`), completeness (`LS-compl`) | `Papers/arxiv_2606_31862/Completeness.lean` | `modal_loomis_sikorski`, `MarkedModalMeasurableSpace.ofStoneSpectrum`, `MarkedModalMeasurableSpace.ofStoneSpectrum_complexAlgebra_iso`, `mls_complete_mmm`, `mls_sound_and_complete_mmm`, `mls_not_provable_bot` |
| Formalization notes | Counterexamples & amended statements for Def. 3.1 (`aiml.tex:353`) and Def. 6.1 (`aiml.tex:759-765`) | `Papers/arxiv_2606_31862/Errata.lean` | `source_bot_formula_eval_ne_bot`, `repaired_bot_formula_eval_eq_bot`, `twoPointUniversal_alternating_counterexample` |

## Notes on the Source Text

Two minor statement discrepancies in `aiml.tex` (`arXiv:2606.31862`) are
documented with compiling counterexamples and amended statements in `## Formalization Notes`
and `Papers/arxiv_2606_31862/Errata.lean`:

1. **Definition 3.1 (`aiml.tex:353`)**: Falsum $\bot$ is abbreviated as $p \vee \neg p$ (which defines
   $\top$) rather than $\neg(p \vee \neg p)$.
2. **Definition 6.1 (`aiml.tex:759-765`)**: The countable-intersection diamond condition for a marked
   modal measurable space $(X, R, \Sigma, N)$ omits the descending-chain hypothesis
   $a_0 \supseteq a_1 \supseteq \cdots$ required for $\mathfrak{F}^\dagger = (\Sigma, \ddiamond)/N$ to
   satisfy the Infinite Descending Chain axiom.
