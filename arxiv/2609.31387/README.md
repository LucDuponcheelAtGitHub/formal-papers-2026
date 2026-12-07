# On the Order of a Finite Group with Trivial Centre and Bounded Conjugacy Classes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ilya Gorshkov's preprint *On the order of a finite group with trivial centre and bounded conjugacy classes* (`arXiv:2609.31387v1`).

## Source & Attribution

- **Title**: On the order of a finite group with trivial centre and bounded conjugacy classes
- **Author**: Ilya B. Gorshkov (Sobolev Institute of Mathematics, Novosibirsk, Russia)
- **Copyright**: Copyright © 2026 Ilya Gorshkov (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2609.31387](https://arxiv.org/abs/2609.31387) (`arXiv:2609.31387v1`, `centerless-bfc-en_1.tex`, arXiv `math.GR`, 2026-09-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), Legal Code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source paper and this adapted formalization are provided as-is, without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the Lean modules under [`Papers/arxiv_2609_31387/`](Papers/arxiv_2609_31387/) together with `README.md`) is an AI-generated adapted work translating the definitions, mathematical statements, and proofs of `arXiv:2609.31387v1` into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Formalized Results**: All substantive theorems, lemmas, propositions, corollaries, examples, conjectures, remarks, and open questions of `arXiv:2609.31387v1` are formalized inside `namespace Papers.arxiv_2609_31387` across `Preliminaries.lean`, `MainTheorem.lean`, and `Sharpness.lean`.
- **Unformalized Computational Check**: The exhaustive GAP computer search over all centerless finite groups of order at most $1000$ described in Section 4 is outside the scope of this Lean formalization; the two extremal table entries $\mathrm{AGL}(1, 19)$ and $\mathrm{AGL}(1, 32)$ are formally verified.
- **Axioms and Edge-Case Repairs**: See `## Axioms` and `## Formalization Notes` below.

## Axioms

- **Guralnick–Maróti Derived-Subgroup Pillar**: The explicit numerical order and index bounds in Theorem 1 (`finite_and_natCard_lt_of_center_eq_bot`, `finite_and_natCard_le_of_center_eq_bot`), the uniform bound in Corollary 2 (`exists_natCard_le_of_center_eq_bot`), Corollary 4 (`index_hypercenter_lt`), the centralizer-of-commutator index bounds in Step 1 of Section 3 (`index_centralizer_commutator_lt`, `index_centralizer_commutator_le`), the Section 2 derived-subgroup bounds (Lemmas 14 and 15), and the two intended-domain instantiations of Theorem 1 (`main_theorem_witness_affine_zmod_three`, `main_theorem_witness_affine_galoisField_two_two`) rely on the imported `@[megatheorem]` declaration `Group.guralnick_maroti_commutator_bound` from `PaperLib.GroupTheory.BoundedConjugacy.GuralnickMaroti` (Guralnick–Maróti, *Adv. Math.* 226 (2011), Theorem 1.8, which uses the Classification of Finite Simple Groups and yields the Neumann–Vaughan-Lee bound `Group.neumann_vaughanLee_commutator_bound` applied in Gorshkov's proof).
- **Results Under Standard Lean Axioms**: Every remaining result in the paper—Section 1 background (B. H. Neumann's characterization `isBFC_iff_finite_commutator`, $\mathrm{Ind}(G, g) = |g^G|$), Section 2 group-theoretic preliminaries (Lemmas 8–13: Poincaré's theorem, relative centralizer index bounds, logarithmic generator-rank and $|\mathrm{Aut}(G)| \le |G|^{\log_2 |G|}$, relative coset generation, $[G : Z(G)] \le n^{\mathrm{rank}(G)}$, Grün's lemma via the three-subgroup lemma), qualitative finiteness in Corollary 2 (`finite_of_center_eq_bot`) together with `finiteIndex_centralizer_commutator`, nilpotency of $C_G([G, G])$, and Steps 2–4 of Section 3, Example 3 via canonical extraspecial $p$-groups `Group.ExtraspecialPlus p (k - 1)`, Section 4 Proposition 16 and Remark 18 on $\mathrm{AGL}(1, q)$ with solvability, non-perfection, and two-sided asymptotic limit $\log |\mathrm{AGL}(1, q)| / \log q \to 2$, the $\mathrm{AGL}(1, 19)$ and $\mathrm{AGL}(1, 32)$ table verifications, the conditional implication between Gorshkov's sharp conjecture `CenterlessBFCConjecture` (Conjecture 6) and `Group.NeumannVaughanLeeConjecture` (Conjecture 5) in Corollaries 7 and 17, and all Section 5 open-question declarations (Questions 19–21)—is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Non-degeneracy guard in Conjecture 6 and Question 20**: In the source paper, Conjecture 6 states that every finite centerless $n$-BFC group satisfies $|G| \le n^2 - n$, omitting the condition $G \ne 1$ (equivalently $n \ge 2$). For the trivial $1$-BFC group $G = 1$, $|G| = 1 > 0 = 1^2 - 1$ (proved in `not_natCard_le_sq_sub_punit_one`). Both `CenterlessBFCConjecture` and its soluble restriction `SolubleCenterlessBFCQuestion` therefore include `[Nontrivial G]`, which is proved equivalent to the threshold guard `2 ≤ n` (without `[Nontrivial G]`) in `centerlessBFCConjecture_iff_two_le`.
- **Unconditional vs. strict-inequality variants**: Theorem 1 (`finite_and_natCard_le_of_center_eq_bot`) and Step 1 of Section 3 (`index_centralizer_commutator_le`) are formalized unconditionally with `≤` (and no prior finiteness assumption on $G$), while the strict-inequality sharpenings (`finite_and_natCard_lt_of_center_eq_bot`, `index_centralizer_commutator_lt`) include `[Nontrivial G]` and are used to establish the strict inequality in Corollary 4 (`index_hypercenter_lt`).
- **Axiom provenance for Lemma 14**: Although the source paper notes that the Neumann–Vaughan-Lee bound (1977) is CFSG-free, `Papers.arxiv_2609_31387.neumann_vaughanLee_commutator_bound` wraps `PaperLib`'s `Group.neumann_vaughanLee_commutator_bound`, which deduces Lemma 14 from the stronger `@[megatheorem]` `Group.guralnick_maroti_commutator_bound` (Lemma 15 / Guralnick–Maróti 2011, Theorem 1.8).

## Section-to-Module Mapping

| Paper Sections / Results | Formalized Content | Lean Module |
|:--- |:--- |:--- |
| Section 1 (background: B. H. Neumann 1954, $\mathrm{Ind}(G, g)$), Section 2 (Lemmas 8–15) | Background characterizations, Poincaré and relative centralizer bounds, logarithmic rank/automorphism/relative-generation bounds, Grün's lemma via the three-subgroup lemma, derived-subgroup bounds | [`Preliminaries.lean`](Papers/arxiv_2609_31387/Preliminaries.lean) |
| Section 1 (Theorem 1, Corollary 2, Example 3, Corollary 4), Section 3 (Steps 1–4) | Nilpotency and index of $C = C_G([G, G])$, abelian $K$, $|Z(C)| \le n^r$, $D \le Z(C)$, finiteness and $|G| \le n^{64 (\log_2 n)^5}$ (no prior finiteness assumption), extraspecial $p$-group unboundedness, hypercentral quotient index $< n^{64 (\log_2 n)^5}$ | [`MainTheorem.lean`](Papers/arxiv_2609_31387/MainTheorem.lean) |
| Section 1 (Conjectures 5–6, Corollary 7), Section 4 (Proposition 16, table entries, Corollary 17, Remark 18), Section 5 (Questions 19–21) | Open conjecture predicates, $\mathrm{AGL}(1, q)$ conjugacy classes, solvability, non-perfection, centerlessness, BFC-number $q$, order $q^2 - q$, two-sided limit $\log |\mathrm{AGL}(1, q)| / \log q \to 2$, $\mathrm{AGL}(1, 19)$ & $\mathrm{AGL}(1, 32)$ bounds, Grün reduction (Conjecture 6 → Conjecture 5), open questions | [`Sharpness.lean`](Papers/arxiv_2609_31387/Sharpness.lean) |

## Reusable Infrastructure

General BFC-group theory developed alongside this paper resides in [`PaperLib/GroupTheory/BoundedConjugacy/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/BoundedConjugacy/Basic.lean), [`PaperLib/GroupTheory/BoundedConjugacy/Neumann.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/BoundedConjugacy/Neumann.lean), and [`PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/BoundedConjugacy/GuralnickMaroti.lean).
