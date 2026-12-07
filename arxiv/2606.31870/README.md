# Intuitionistic Monotone Modal Logic: Proof Theory and Semantics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tiziano Dalmonte and Jim de Groot, *"Intuitionistic Monotone Modal Logic: Proof Theory and Semantics"* (`arXiv:2606.31870`), proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or open conjectures.

## Source & Attribution

- **Title**: *Intuitionistic Monotone Modal Logic: Proof Theory and Semantics*
- **Author(s)**: Tiziano Dalmonte, Jim de Groot
- **Copyright**: Copyright © 2026 Tiziano Dalmonte, Jim de Groot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31870 (`arXiv:2606.31870v1`); DOI: https://doi.org/10.4204/EPTCS.447.16; EPTCS 447, 2026, pp. 278-298
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, proposition, theorem, and example in the compiled text of `calculus_IM_revision.tex` is formalized in Lean 4 inside `namespace Papers.arxiv_2606_31870`, under standard Lean axioms:

- **Section 2 (Hilbert systems, constructive neighbourhood semantics, canonical segment model)**:
  - Modal language $\mathcal{L}$, derived connectives, complexity, substitutions, and axiom schemas ($\mathsf{mnc}$, $\mathsf{I}_\Diamond$, $\mathsf{N}$, $\mathsf{P}$, $\mathsf{D}$, $\mathsf{T}$, $\mathsf{K}$, $\mathsf{C}_\Box$, $\mathsf{W}$, $\mathsf{P}_\Box$).
  - Hilbert calculi $\mathsf{CM}$, $\mathsf{WM}$, $\mathsf{IM}$, and extensions $\mathsf{WM} \oplus \mathrm{Ax}$, $\mathsf{IM} \oplus \mathrm{Ax}$, together with Lemma 2.2 axiom equivalences/inclusions and reduction to the 14 canonical extensions (`canonical14Systems`).
  - Constructive neighbourhood frames and models (reusing `Mathlib`'s `UpperSet` / `upperClosure`), Lemma 2.4 frame conditions, continual frames, soundness, and concrete multi-world countermodels separating $\mathsf{WM}$ from $\mathsf{IM}$ and pairwise separating all 14 canonical extensions.
  - $\mathrm{Ax}$-prime theories, Lindenbaum lemma, $\mathrm{Ax}$-segments, canonical segment model $\mathfrak{M}_{\mathrm{Ax}}$, Truth Lemma, and completeness of $\mathsf{IM} \oplus \mathrm{Ax}$ for every $\mathrm{Ax} \subseteq \{\mathsf{N}, \mathsf{P}, \mathsf{D}, \mathsf{T}, \mathsf{K}\}$ (Theorem 2.14).
- **Section 3 (Sequent calculi $\mathcal{C}_{\mathsf{IM}}$ and $\mathcal{C}_{\mathsf{WM}}$, cut elimination, decidability)**:
  - Single-succedent block sequents, output pruning ($\Gamma^\downarrow$), output thinning ($\Gamma^\Downarrow$), formula interpretation $i(\Gamma)$, rules of $\mathcal{C}_{\mathsf{IM}}$ and $\mathcal{C}_{\mathsf{WM}}$, Example 3.5, generalized initial sequents (Prop. 3.9), and soundness (Prop. 3.7, Theorem 3.8).
  - Height-preserving admissibility of weakening, contraction, empty-block elimination (Prop. 3.11), height-preserving invertibility (Prop. 3.10, with the $\lor^\circ$ counterexample noted in [Formalization Notes](#formalization-notes)), cut elimination (Theorem 3.12), uniform substitution, and completeness (Theorem 3.13).
  - Weighted sequent complexity $C(\Gamma)$, finite sequent support, subformula property, loop-checked computable decision procedures (`decideCIM`, `decideCWM`, `Decidable` instances) proving decidability of $\mathsf{IM}$ and $\mathsf{WM}$ (Theorem 3.14), and Section 3.3 properties of $\mathcal{C}_{\mathsf{WM}}$ (non-admissibility of `elim`, shared $\Diamond$-free fragment, distinct $\Box$-free fragment).
- **Section 4 (Sequent calculi for axiomatic extensions)**:
  - Extensions without $\mathsf{K}$ ($\mathrm{Ax} \subseteq \{\mathsf{N}, \mathsf{P}, \mathsf{D}, \mathsf{T}\}$): calculi $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$ and $\mathcal{C}_{\mathsf{WM}\oplus\mathrm{Ax}}$, Example 4.2, Remark 4.3, soundness (Theorem 4.4), structural rules (Prop. 4.5), cut elimination (Theorem 4.6), and completeness (Theorem 4.7).
  - Extension with $\mathsf{K}$: multiset-block calculus $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$, Example 4.9, soundness (Prop. 4.10), weakening, height-preserving invertibility of $\mathsf{k}$ on input blocks together with the output-block counterexample noted in [Formalization Notes](#formalization-notes) (Prop. 4.11), Proposition 4.12 (`elim`, `fctr`, `bctr`, `nctr`), cut elimination (Theorem 4.13), uniform substitution, and soundness and completeness (Theorem 4.14).

## Module Map

| Module | Summary |
| :--- | :--- |
| [Papers/arxiv_2606_31870.lean](Papers/arxiv_2606_31870/) | Top-level umbrella importing all 13 modules |
| [Formula.lean](Papers/arxiv_2606_31870/Formula.lean) | Modal language $\mathcal{L}$, subformulas, complexity, substitution, and axiom schemas |
| [Syntax.lean](Papers/arxiv_2606_31870/Syntax.lean) | Hilbert systems $\mathsf{IPL}$, $\mathsf{CM}$, $\mathsf{WM}$, $\mathsf{IM}$, extensions, and finitary consequence |
| [AxiomInclusions.lean](Papers/arxiv_2606_31870/AxiomInclusions.lean) | Axiom equivalences (Lemma 2.2) and 14-system canonical reduction |
| [Semantics.lean](Papers/arxiv_2606_31870/Semantics.lean) | Constructive neighbourhood semantics, frame correspondence (Lemma 2.4), soundness, and separation |
| [CanonicalModel.lean](Papers/arxiv_2606_31870/CanonicalModel.lean) | Prime theories, Lindenbaum lemma, segments, Truth Lemma, and completeness (Theorem 2.14) |
| [SequentDefs.lean](Papers/arxiv_2606_31870/SequentDefs.lean) | Calculi $\mathcal{C}_{\mathsf{IM}}$ and $\mathcal{C}_{\mathsf{WM}}$, Example 3.5, Prop. 3.9, and soundness (Prop. 3.7, Thm. 3.8) |
| [StructuralCut.lean](Papers/arxiv_2606_31870/StructuralCut.lean) | Structural rules (Prop. 3.11), invertibility (Prop. 3.10), cut elimination (Thm. 3.12), completeness (Thm. 3.13) |
| [DecidabilityWM.lean](Papers/arxiv_2606_31870/DecidabilityWM.lean) | Computable loop-checked decidability of $\mathsf{IM}$ and $\mathsf{WM}$ (Theorem 3.14) and Section 3.3 fragments |
| [ExtensionsNoK.lean](Papers/arxiv_2606_31870/ExtensionsNoK.lean) | Extension calculi for $\mathrm{Ax} \subseteq \{\mathsf{N}, \mathsf{P}, \mathsf{D}, \mathsf{T}\}$, Ex. 4.2, Remark 4.3, Thm. 4.4, weakening |
| [ExtensionsNoKCut.lean](Papers/arxiv_2606_31870/ExtensionsNoKCut.lean) | Invertibility, contraction, elimination (Prop. 4.5), cut elimination (Thm. 4.6), completeness (Thm. 4.7) |
| [ExtensionK.lean](Papers/arxiv_2606_31870/ExtensionK.lean) | Multiset-block calculus $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$, Ex. 4.9, Prop. 4.10, weakening, and Prop. 4.11 |
| [ExtensionKCut.lean](Papers/arxiv_2606_31870/ExtensionKCut.lean) | Invertibility, contraction/elimination (Prop. 4.12), and cut elimination (Theorem 4.13) |
| [ExtensionKComplete.lean](Papers/arxiv_2606_31870/ExtensionKComplete.lean) | Uniform substitution and soundness-and-completeness of $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$ (Theorem 4.14) |

## Formalization Notes

Two minor over-generalizations in the source preprint are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

This document records statement discrepancies encountered while formalizing Tiziano Dalmonte and Jim de Groot, *"Intuitionistic Monotone Modal Logic: Proof Theory and Semantics"* (`arXiv:2606.31870`, `calculus_IM_revision.tex`), together with the compiling counterexamples and repaired theorems formalized in `Papers/arxiv_2606_31870/`.

1. **Proposition 3.10 (`\label{prop:hp-inv-rules}`, `calculus_IM_revision.tex`, lines 1196--1199): non-invertibility of $\lor^\circ$ in $\mathcal{C}_{\mathsf{IM}}$.**

   - **Source statement**: Lists $\lor^\circ$ (`wlor`) alongside $\land^\bullet$, $\land^\circ$, $\lor^\bullet$, $\to^\circ$, $\Box^\bullet$, $\Diamond^\circ$, and $\to^\bullet$ (right premise) as height-preserving invertible rules of $\mathcal{C}_{\mathsf{IM}}$.
   - **Discrepancy and counterexample**: Because $\mathcal{C}_{\mathsf{IM}}$ is single-succedent, $\lor^\circ$ is not invertible (even without height bounds). Taking $\theta = \Box\top \lor \Diamond\top$, the theorem `Papers.arxiv_2606_31870.cimProves_wlor_counterexample` in `Papers/arxiv_2606_31870/StructuralCut.lean` proves that the sequent $\theta^\bullet, \theta^\circ$ is derivable in $\mathcal{C}_{\mathsf{IM}}$, whereas neither $\theta^\bullet, (\Box\top)^\circ$ nor $\theta^\bullet, (\Diamond\top)^\circ$ is derivable (refuted on concrete continual constructive neighbourhood models over `Unit`: the empty neighbourhood frame $\mathcal{N}(*) = \emptyset$ and the single-empty-neighbourhood frame $\mathcal{N}(*) = \{\emptyset\}$).
   - **Repaired formalization**: All remaining rules listed in Proposition 3.10 are proved height-preserving invertible in both $\mathcal{C}_{\mathsf{IM}}$ and $\mathcal{C}_{\mathsf{WM}}$ in `Papers/arxiv_2606_31870/StructuralCut.lean` (`calcDerivLe_inv_bland`, `calcDerivLe_inv_wland_left`, `calcDerivLe_inv_wland_right`, `calcDerivLe_inv_wland`, `calcDerivLe_inv_blor_left`, `calcDerivLe_inv_blor_right`, `calcDerivLe_inv_blor`, `calcDerivLe_inv_wimp`, `calcDerivLe_inv_bbox`, `calcDerivLe_inv_wdiam`, and `calcDerivLe_inv_bimp_right`). None of the downstream proofs in the paper use invertibility of $\lor^\circ$.

2. **Proposition 4.11 (`\label{prop:k-hp-adm}`, `calculus_IM_revision.tex`, lines 2241--2243): failure of $\mathsf{k}$-invertibility on output blocks in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$.**

   - **Source statement**: States without restriction that rule $\mathsf{k}$ is height-preserving invertible in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$ (merging arbitrary blocks $\{\Delta\}, \{\Sigma\}$ into $\{\Delta, \Sigma\}$).
   - **Discrepancy and counterexample**: Invertibility fails when one of the merged blocks is an output block, even without height bounds. Consider the conclusion sequent
     $$(\Box\Box\top \to \bot)^\bullet, \{(\Box\top)^\bullet\}, \{\bot^\circ\}$$
     (`erratum2Counterexample`) and the merged premise
     $$(\Box\Box\top \to \bot)^\bullet, \{(\Box\top)^\bullet, \bot^\circ\}$$
     (`erratum2Premise`). In `Papers/arxiv_2606_31870/ExtensionK.lean`, `cimkProves_erratum2Counterexample` proves that `erratum2Counterexample` is derivable in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$, whereas `not_cimkProves_erratum2Premise` refutes derivability of `erratum2Premise` via soundness (`cimkProves_sound`) on a concrete 3-world continual constructive neighbourhood frame (`Err2World`) whose neighbourhood function is closed under binary intersections (validating $\mathsf{K}$).
   - **Sharp repair and downstream impact**: Proposition 4.11 holds whenever both merged blocks are input blocks. This sharp repaired statement is formalized as `Papers.arxiv_2606_31870.cimkDerivLe_inv_rulek_inp` in `Papers/arxiv_2606_31870/ExtensionK.lean`. In all downstream arguments of Section 4.2 (contraction and empty-block elimination in Proposition 4.12, cut elimination in Theorem 4.13, and completeness in Theorem 4.14), $\mathsf{k}$-invertibility is only needed on input blocks, and all downstream results hold unchanged in `ExtensionKCut.lean` and `ExtensionKComplete.lean`.
