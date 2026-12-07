# Glivenko's Theorems from an Ecumenical Perspective (`arXiv:2605.02450v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Luiz Carlos Pereira, Victor Barroso-Nascimento, and Elaine Pimentel, *Glivenko's theorems from an ecumenical perspective* (`arXiv:2605.02450v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2605_02450.lean`](Papers/arxiv_2605_02450/): root module re-exporting all submodules below.
- [`Papers/arxiv_2605_02450/FirstOrderSyntax.lean`](Papers/arxiv_2605_02450/FirstOrderSyntax.lean): locally nameless first-order syntax over an arbitrary `FirstOrder.Language` (`NIFormula`, `NEFormula`), bound-variable substitution and lifting infrastructure, $\forall$-free fragment (`IsAllFree`), Kuroda's negative translation (`kuroda`), and classical main-operator replacement (`replaceMainClassicalOp`).
- [`Papers/arxiv_2605_02450/EcumenicalSyntax.lean`](Papers/arxiv_2605_02450/EcumenicalSyntax.lean): syntax for the ecumenical systems $\mathsf{ECI}$ (`ECIFormula`) and $\mathsf{NE}_{\mathsf{K}}$ (`NEKFormula`), syntactic translations `tECI`, `tNEK`, `tNEKFull`, and `sECI`, and their substitution commutation lemmas.
- [`Papers/arxiv_2605_02450/GlivenkoClassical.lean`](Papers/arxiv_2605_02450/GlivenkoClassical.lean): natural deduction calculi $\mathsf{NI}$ (`NIDerives`) and $\mathsf{NK}$ (`NKDerives`), structural metatheory, Kuroda's translation equivalence (`nkDerives_iff_niDerives_kuroda`), Glivenko's first and second theorems on $\forall$-free first-order formulas (`glivenko_first_allFree`, `glivenko_second_allFree`) and propositional formulas (Theorems 1 and 2), and bridge theorems to propositional Hilbert calculi.
- [`Papers/arxiv_2605_02450/PrawitzNE.lean`](Papers/arxiv_2605_02450/PrawitzNE.lean): Prawitz's ecumenical natural deduction system $\mathsf{NE}$ (`NEDerives`, Figure 1), structural metatheory, and internal ecumenical Glivenko theorems (Theorems 3 and 4: `ne_internal_glivenko_first`, `ne_internal_glivenko_second`).
- [`Papers/arxiv_2605_02450/SystemECI.lean`](Papers/arxiv_2605_02450/SystemECI.lean): Barroso-Nascimento's generalist ecumenical system $\mathsf{ECI}$ (`ECIDerives`, rules $I_C$ and $E_C$), Theorems 5 and 6 (`eci_glivenko_first`, `eci_glivenko_second`), equivalence of $A^c$ and $\neg\neg A$ (`eci_classical_iff_double_neg`), adequacy of $t\mathsf{ECI}$ (`eciDerives_iff_niDerives_tECI`), reductio-elimination across implication (`eci_reductio_imp_elim`), and embeddings from $\mathsf{NK}$.
- [`Papers/arxiv_2605_02450/SystemNEK.lean`](Papers/arxiv_2605_02450/SystemNEK.lean): Krauss-style ecumenical system $\mathsf{NE}_{\mathsf{K}}$ (`NEKDerives`, Figure 2), proof trees with harmonic $\beta$-reduction for $\forall_c$ (`NEKProof`, `nek_all_class_beta_reduce`), embedding of $\mathsf{NE}$, Lemmas 1 and 2, Corollary 1, non-idempotence of $\wedge_c$ (Footnote 10), Glivenko's second theorem for $\forall_c$, Theorem 8 item 1 (`nek_neg_all_int_bot_imp_all_class`), and deductive equivalence of $\forall_c x A(x)$ with $\neg\exists_i x \neg A(x)$.
- [`Papers/arxiv_2605_02450/EquivalenceECINEK.lean`](Papers/arxiv_2605_02450/EquivalenceECINEK.lean): explicit Section 5 proof-tree reductions, deductive equivalence between $\mathsf{ECI}$ and $\mathsf{NE}_{\mathsf{K}}$ on the $\forall$-free fragment (Theorem 7, `eciDerives_iff_nekDerives_tNEK_of_isAllFree`), conservative extension of $\mathsf{NI}$ by $\forall$-free $\mathsf{NE}_{\mathsf{K}}$, and Theorem 8 item 2 (`eci_classical_all_elim_double_neg`).
- [`Papers/arxiv_2605_02450/KripkeSeparation.lean`](Papers/arxiv_2605_02450/KripkeSeparation.lean): persistent intuitionistic Kripke semantics (`KripkeModel`, `ForcesNEK`, `ForcesECI`), soundness and consistency of $\mathsf{NE}_{\mathsf{K}}$ and $\mathsf{ECI}$, and concrete Kripke countermodels establishing the failure of Glivenko's first theorem for $\forall_c$, non-equivalence of $\forall_c x A(x)$ and $(\forall x A(x))^c$, non-idempotence of $\wedge_c$, failure of modus ponens for $\to_c$, and non-collapse of classical vs. intuitionistic disjunction.

## Scope

- All formal results cover Sections 1–7 of the compiled source (`Glivenko-Ecumenical-VF-AR.tex`, up to `\end{document}`).
- Every theorem, lemma, and corollary is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

## Source & Attribution

- **Title**: *Glivenko's theorems from an ecumenical perspective*
- **Authors**: Luiz Carlos Pereira, Victor Barroso-Nascimento, Elaine Pimentel
- **Source**: `arXiv:2605.02450v1` (<https://arxiv.org/abs/2605.02450>)
- **Copyright**: Original paper copyright © 2026 the author(s).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (see CC BY 4.0 §5).
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adapted work translating the mathematical definitions, statements, and proofs of `arXiv:2605.02450v1` into Lean 4. No endorsement by the original authors is implied.
