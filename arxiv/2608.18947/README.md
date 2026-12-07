# Translations Between Interior Preorder Structures and Coherent Neighbourhood Systems for Intuitionist Modal Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint:

> Aliel Minatti Andrade and Rogério Augusto dos Santos Fajardo, *"Translations between interior preorder structures and coherent neighbourhood systems for intuitionist modal logic"*, `arXiv:2608.18947v1` (2026).

## Formalization Notes

The notes below record statement discrepancies observed while formalizing Aliel Minatti Andrade and Rogério Augusto dos Santos Fajardo, *"Translations between interior preorder structures and coherent neighbourhood systems for intuitionist modal logic"*, `arXiv:2608.18947v1` (2026). Every item below cites the exact compiled LaTeX location and environment number, explains the discrepancy in mathematical terms, references a compiling Lean counterexample in `namespace Papers.arxiv_2608_18947`, and identifies the corresponding amended Lean declaration.

*(Typographical note on Theorem 3.11, `heyting.tex` lines 159–163: the displayed formula under the heading "Completeness of $i$" repeats the soundness implication $\Gamma \vdash A \implies \Gamma \Vdash_i A$ of Theorem 3.10 rather than the converse $\Gamma \Vdash_i A \implies \Gamma \vdash A$ used in Corollary 4.8; both `soundness_interior` and `completeness_interior` / `derivable_iff_interiorEntails` are formalized in `Papers/arxiv-2608.18947/InteriorSemantics.lean`.)*

---

### 1. Axiom $(A_2)$ Parenthesization in Definition 2.3

- **Source location (`arXiv:2608.18947v1`)**: `heyting.tex`, line 65 (Section 2, Definition 2.3, citing Definition 2.2 of de Groot and Shillito 2024).
- **Note**: Item $(A_2)$ is printed as
  $$p \to (q \to r) \to ((p \to q) \to (p \to r))$$
  without outer parentheses around the antecedent $p \to (q \to r)$ (whereas $(A_5)$ and $(A_8)$ on lines 68 and 71 parenthesize their implicational antecedents explicitly as $(p \to r) \to \dots$ and $(p \to q) \to \dots$). Under standard right-associative grouping of $\to$, $p \to ((q \to r) \to ((p \to q) \to (p \to r)))$ is strictly weaker than Frege's distribution axiom $(p \to (q \to r)) \to ((p \to q) \to (p \to r))$: evaluating formulas in the three-element chain `Fin 3` (`0 ≤ 1 ≤ 2`) with $\bot = 0$, $\land = \min$, $\lor = \max$, $\Box = \mathrm{id}$, implication $a \Rightarrow_w b := 2$ if $a \leq b$ and $1$ otherwise, and designated value $2$ validates $(A_1)$, the right-associated $(A_2)$, $(A_3)$–$(A_9)$, $(K)$, $(T)$, and $(4)$ and is closed under modus ponens, uniform substitution, and generalization, yet evaluates Frege's $(p \to (q \to r)) \to ((p \to q) \to (p \to r))$ at $(p, q, r) = (1, 2, 0)$ to $1 \neq 2$, giving a counterexample to completeness (Theorem 3.11).
- **Lean counterexamples**:
  - `axiomA2RightAssoc`, `IsRightAssocIS4hAxiom`, `RightAssocDerivable`, `not_rightAssocDerivable_empty_axiomA2`, and `not_rightAssocDerivable_empty_axiomA2_nat` (`Papers/arxiv-2608.18947/Syntax.lean`).
  - `interiorEntails_axiomA2_and_not_rightAssocDerivable_nat` (`Papers/arxiv-2608.18947/InteriorSemantics.lean`): proves on $\mathcal{L}_0 = \mathbb{N}$ that `InteriorEntails ∅ (axiomA2 0 1 2)` holds while `¬ RightAssocDerivable ∅ (axiomA2 0 1 2)`.
- **Formalized statement**: `axiomA2` in `Papers/arxiv-2608.18947/Syntax.lean` formalizes the standard Frege axiom `(p → (q → r)) → ((p → q) → (p → r))` from Definition 2.2 of de Groot and Shillito (2024), yielding `derivable_insert_iff`, `soundness_interior`, and `completeness_interior`.

---

### 2. Theorem Weakening into Nonempty Contexts in Definition 2.4

- **Source location (`arXiv:2608.18947v1`)**: `heyting.tex`, lines 79–90 (Section 2, Definition 2.4) and lines 159–163 (Section 3, Theorem 3.11).
- **Note**: In Definition 2.4, clause `(Ax)` derives axioms only from the empty context ($\varnothing \vdash A$) and `(US)` acts only on $\varnothing \vdash A$, while `(MP)` requires both premises in the same context $\Gamma$ and `(G)` derives only boxed formulas $\Gamma \vdash \Box A$ from $\varnothing \vdash A$. No rule weakens $\varnothing \vdash A$ to $\Gamma \vdash A$ when $\Gamma \neq \varnothing$. Consequently, if $\Gamma = \{p_0\}$ contains no implication formula, the literal five-rule relation can derive only $p_0$ and boxed theorems $\Box D$, so $\{p_0\} \nvdash p_0 \lor p_1$ and $\{p_0\} \nvdash \bot \to p_0$, even though $\{p_0\} \Vdash_i p_0 \lor p_1$ and $\{p_0\} \Vdash_i \bot \to p_0$ hold in all interior preorder models.
- **Lean counterexamples**:
  - `LiteralDerivable` (`Papers/arxiv-2608.18947/Syntax.lean`): exact five-clause inductive relation from Definition 2.4, proved equivalent to `Derivable` on $\Gamma = \varnothing$ in `literalDerivable_empty_iff`.
  - `interiorEntails_and_not_literalDerivable_nat` and `interiorEntails_bot_imp_and_not_literalDerivable_nat` (`Papers/arxiv-2608.18947/InteriorSemantics.lean`): prove on $\mathcal{L}_0 = \mathbb{N}$ that $\{p_0\} \Vdash_i p_0 \lor p_1$ and $\{p_0\} \Vdash_i \bot \to p_0$ hold while `¬ LiteralDerivable {var 0} (or (var 0) (var 1))` and `¬ LiteralDerivable {var 0} (imp bot (var 0))`.
- **Formalized statement**: `Derivable` (`Papers/arxiv-2608.18947/Syntax.lean`) includes theorem weakening `Derivable.of_empty : Derivable ∅ A → Derivable Γ A`, preserving theoremhood $\varnothing \vdash A$ (`literalDerivable_empty_iff`) while satisfying strong completeness `completeness_interior` and `derivable_iff_interiorEntails` (`Papers/arxiv-2608.18947/InteriorSemantics.lean`).

---

### 3. Global vs. World-Local Up-Semantic Consequence in Definition 4.3 and Corollary 4.8

- **Source location (`arXiv:2608.18947v1`)**: `neighbourhood.tex`, lines 21–23 (Section 4, Definition 4.3) and lines 73–79 (Section 4, Corollary 4.8).
- **Note**: Whereas $i$-semantic consequence in Definition 3.9 (`heyting.tex` line 148) and $\mathcal{S}$-semantic consequence in Definition 5.4 (`neighbourhood.tex` lines 110–114) are defined locally at every world ($\mathcal{M}, x \Vdash \Gamma \implies \mathcal{M}, x \Vdash A$), Definition 4.3 defines up-semantic consequence globally at the model level ($\mathcal{M} \Vdash A$, i.e., $V(A) = X$, for every up-model $\mathcal{M}$ such that $V(B) = X$ for all $B \in \Gamma$). Under model-global consequence, $\{p_0\}$ entails $\Box p_0$ because $V(p_0) = X$ implies $V(\Box p_0) = X^\circ = X$ in every topological space, whereas $\{p_0\} \nVdash_i \Box p_0$ and $\{p_0\} \nvdash \Box p_0$, giving a counterexample to the equivalence $\Gamma \vdash A \iff \Gamma \Vdash_i A \iff \Gamma \Vdash_T A$ of Corollary 4.8 for nonempty $\Gamma$.
- **Lean counterexample**:
  - `globalUpEntails_box_var_and_not_interiorEntails_nat` (`Papers/arxiv-2608.18947/UpsetTopology.lean`): on $\mathcal{L}_0 = \mathbb{N}$ (using the indiscrete upset topology on the two-element chain `Fin 2` with valuation $v(p_0) = \{1\}$), proves `GlobalUpEntails {var 0} (box (var 0))`, `¬ InteriorEntails {var 0} (box (var 0))`, and `¬ Derivable {var 0} (box (var 0))`.
- **Amended statements**:
  - Local worldwise up-semantic consequence `UpEntails` satisfies `interiorEntails_iff_upEntails`, `derivable_iff_upEntails`, and `soundness_and_completeness_upSpace` for all $\Gamma \subseteq \mathcal{L}$.
  - At $\Gamma = \varnothing$, local and global consequence coincide (`upEntails_empty_iff_globalUpEntails_empty`), giving `derivable_empty_iff_globalUpEntails`.

---

### 4. Transposed $(4)$ and $(T)$ Labels in Proposition 5.6(ii)–(iii)

- **Source location (`arXiv:2608.18947v1`)**: `neighbourhood.tex`, lines 151–206 (Section 5, Proposition 5.6, following Definition 5.5 on lines 136–140).
- **Note**: In Definition 2.3 (`heyting.tex` lines 74–75), axiom $(T)$ is $\Box p \to p$ and axiom $(4)$ is $\Box p \to \Box\Box p$, and in Definition 3.5 (`heyting.tex` lines 118–119), $(I_1)$ is $i(a) \leq a$ and $(I_2)$ is $i(a) \leq i(i(a))$. In Proposition 5.6, items (ii) and (iii) transpose the names $(4)$ and $(T)$:
  - Item (ii) states that $(4)$ is valid on $\mathcal{S}$ iff $i_N$ satisfies $(I_1)$ (writing $V(4) = V(\Box p) \rhd V(p)$ in the proof on line 195);
  - Item (iii) states that $(T)$ is valid on $\mathcal{S}$ iff $i_N$ satisfies $(I_2)$ (writing $V(T) = V(\Box p) \rhd V(\Box\Box p)$ in the proof on line 201).
- **Lean counterexamples** (`Papers/arxiv-2608.18947/NeighbourhoodSemantics.lean`, over $\mathcal{L}_0 = \mathbb{N}$ on the two-element chain `Fin 2`):
  - `exists_filtered_valid_axiomFour_not_le_self_and_not_valid_axiomT`: the filtered neighbourhood space `allNeighbourhoodSpace (Fin 2)` ($N_x = \mu(X)$, $i_N(a) = X$) satisfies $(I_2)$ and validates $(4)$ ($\Box p \to \Box\Box p$), yet violates $(I_1)$ at $a = \varnothing$ and refutes $(T)$ ($\Box p \to p$).
  - `exists_filtered_valid_axiomT_not_le_idem_and_not_valid_axiomFour`: the filtered neighbourhood space `fin2TopAtOneNeighbourhoodSpace` on `Fin 2` ($N_0 = \varnothing$, $N_1 = \{X\}$) satisfies $(I_1)$ and validates $(T)$ ($\Box p \to p$), yet violates $(I_2)$ at $a = X$ ($i_N(X) = \{1\}$ whereas $i_N(i_N(X)) = \varnothing$) and refutes $(4)$ ($\Box p \to \Box\Box p$).
- **Amended statements**: `validOnNeighbourhoodSpace_axiomT_iff` proving $(T) \iff (I_1)$, `validOnNeighbourhoodSpace_axiomFour_iff` proving $(4) \iff (I_2)$, and `NeighbourhoodSpace.IsFiltered.modal_axiom_correspondence` bundling all three clauses on filtered neighbourhood spaces.

---

### 5. Omission of Unit Condition $(I_4)$ in Definition 5.7 (Coherent Neighbourhood Systems)

- **Source location (`arXiv:2608.18947v1`)**: `neighbourhood.tex`, lines 209–211 (Section 5, Definition 5.7), lines 229–234 (Lemma 5.11), lines 237–260 (Theorem 5.12), and lines 270–277 (Corollary 5.14).
- **Note**: Definition 5.7 defines a filtered neighbourhood space $\mathcal{S} = (X, \leq, N)$ to be *coherent* if $i_N$ satisfies $(I_1)$ and $(I_2)$ (which together with filteredness gives $(I_3)$), omitting the unit axiom $(I_4)$ ($i_N(X) = X$, i.e., $X \in N_x$ for all $x \in X$) required of an interior operator in Definition 3.5. Without $(I_4)$, for any nonempty preordered set $(X, \leq)$, the empty neighbourhood space $N_x = \varnothing$ ($i_N(a) = \varnothing$ for all $a \in \mu(X)$) is filtered and satisfies $(I_1)$ and $(I_2)$, yet:
  1. $(X, \leq, i_N)$ is not an interior preorder frame because $i_N(X) = \varnothing \neq X$ (contradicting Lemma 5.11);
  2. $(X, \leq, N)$ is not in the image of $\sigma \colon (X, \leq, i) \mapsto (X, \leq, N^i)$ because $X \in N^i_x$ for every interior preorder frame and every $x \in X$ (contradicting surjectivity of $\sigma$ in Theorem 5.12);
  3. $\mathcal{S}$ provides a countermodel to the `iS4h` theorem $\Box(\bot \to p_0)$ obtained from $(A_9)$ by generalization `(G)` since $V(\Box(\bot \to p_0)) = i_N(X) = \varnothing \neq X$ (showing that soundness $\varnothing \vdash A \implies \varnothing \Vdash_{\mathcal{S}} A$ in Corollary 5.14 requires the added frame condition).
- **Lean counterexamples** (`Papers/arxiv-2608.18947/NeighbourhoodSemantics.lean`, on `Fin 2` and $\mathcal{L}_0 = \mathbb{N}$):
  - `isLiteralCoherent_emptyNeighbourhoodSpace`: `emptyNeighbourhoodSpace X` satisfies the literal three-condition predicate `NeighbourhoodSpace.IsLiteralCoherent` (which satisfies Remark 5.8 in `NeighbourhoodSpace.IsFiltered.isLiteralCoherent_iff_valid_axiomFour_and_axiomT`).
  - `not_isInteriorOperator_emptyNeighbourhoodSpace`: `¬ IsInteriorOperator (emptyNeighbourhoodSpace (Fin 2)).interiorOp`.
  - `not_exists_interiorPreorderFrame_eq_emptyNeighbourhoodSpace`: `emptyNeighbourhoodSpace (Fin 2)` is outside the image of $\sigma$.
  - `isTheorem_box_bot_imp_and_not_validOn_emptyNeighbourhoodSpace_nat`: `IsProvable (box (imp bot (var 0)))` holds while `¬ ValidOnNeighbourhoodSpace (emptyNeighbourhoodSpace (Fin 2)) (box (imp bot (var 0)))`.
- **Amended statements**: `NeighbourhoodSpace.IsCoherent` and `CoherentNeighbourhoodSpace` include $i_N(\top) = \top$ (characterized syntactically by validity of $\Box(\bot \to p)$ in `validOnNeighbourhoodSpace_box_bot_imp_iff` and `NeighbourhoodSpace.IsFiltered.isCoherent_iff_valid_axiomFour_and_axiomT_and_box_bot_imp`), under which Lemma 5.11 (`CoherentNeighbourhoodSpace.toInteriorPreorderFrame`), Theorem 5.12 (`interiorPreorderFrameEquivCoherentNeighbourhoodSpace`, `sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace`), and Corollary 5.14 (`derivable_iff_coherentNeighbourhoodEntails`, `soundness_and_completeness_coherentNeighbourhood`) hold unconditionally.

## Source & Attribution

- **Title**: *Translations between interior preorder structures and coherent neighbourhood systems for intuitionist modal logic*
- **Author(s)**: Aliel Minatti Andrade, Rogério Augusto dos Santos Fajardo
- **Copyright**: Copyright © 2026 Aliel Minatti Andrade, Rogério Augusto dos Santos Fajardo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18947 (`arXiv:2608.18947v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark, lemma, proposition, theorem, and corollary across Sections 1–6 of `arXiv:2608.18947v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external custom axioms (`#print axioms`), inside `namespace Papers.arxiv_2608_18947`:

- **Heyting algebras and the `iS4h` Hilbert calculus (Sections 1–2)**: pseudocomplement properties on Mathlib's `HeytingAlgebra`, the inductive language `Formula P` with primitive necessity $\Box$, uniform substitution `Formula.subst`, intuitionistic modal logics `IsIntModalLogic`, the `iS4h` axioms $(A_1)$–$(A_9)$, $(K)$, $(T)$, $(4)$, syntactic consequence `Derivable`, theoremhood `IsProvable`, and the deduction theorem `derivable_insert_iff`.
- **Interior Heyting algebras, interior preorder frames, and canonical completeness (Section 3)**: the complete Heyting algebra `Upset X` ($\mu(X) := (\mathrm{UpperSet}\ X)^{\mathrm{op}}$) ordered by set inclusion with explicit relative pseudocomplement $a \rhd b$, interior operators `IsInteriorOperator` and `InteriorHeytingAlgebra`, positive interior operators and `InteriorPreorderFrame`, recursive upset valuations `evalInterior`, worldwise forcing `ForcesInterior`, and $i$-semantic consequence `InteriorEntails`. Both soundness (`soundness_interior`) and strong completeness (`completeness_interior`, proved directly via Zorn's lemma on prime `iS4h` theories and the canonical interior preorder frame `canonicalInteriorFrame`, resolving the converse direction $\Gamma \Vdash_i A \implies \Gamma \vdash A$ of Theorem 3.11 where the preprint's display repeats $\Gamma \vdash A \implies \Gamma \Vdash_i A$) are proved under standard Lean axioms.
- **Upset topologies and up-spaces (Section 4)**: upset topologies `IsUpsetTopology` and `UpSpace` wrapping Mathlib's `TopologicalSpace X`, topological interior upset valuations `evalUp`, mutually inverse bijections between interior preorder frames and up-spaces (`interiorPreorderFrameEquivUpSpace` and class-level `sigmaInteriorPreorderFrameEquivUpSpace`), valuation coincidence (`evalInterior_eq_evalUp`), and soundness and completeness for up-space consequence (`derivable_iff_upEntails`, `soundness_and_completeness_upSpace`).
- **Neighbourhood spaces and coherent neighbourhood spaces (Section 5)**: monotone upset neighbourhood spaces `NeighbourhoodSpace`, the induced upset interior operator $i_N$ (`NeighbourhoodSpace.interiorOp`), filtered neighbourhood spaces (`NeighbourhoodSpace.IsFiltered`), frame correspondence for $(K)$, $(T)$, $(4)$, and unit necessity $\Box(\bot \to p)$, validity of propositional axioms $(A_1)$–$(A_9)$ on arbitrary neighbourhood spaces, coherent neighbourhood spaces `CoherentNeighbourhoodSpace`, mutually inverse bijections $\sigma$ and $\gamma$ (`interiorPreorderFrameEquivCoherentNeighbourhoodSpace` and `sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace`), valuation coincidence (`evalInterior_eq_evalNeighbourhood`), and soundness and completeness (`derivable_iff_coherentNeighbourhoodEntails`, `soundness_and_completeness_coherentNeighbourhood`).
- **Transitive equivalence across all three semantics (Section 6)**: direct composite bijections between up-spaces and coherent neighbourhood spaces (`upSpaceEquivCoherentNeighbourhoodSpace`, `sigmaUpSpaceEquivCoherentNeighbourhoodSpace`), valuation coincidence (`evalUp_eq_evalNeighbourhood`), and four-way equivalence `List.TFAE` (`is4h_consequence_tfae`, `is4h_consequence_tfae_nat`) uniting `Derivable`, `InteriorEntails`, `UpEntails`, and `CoherentNeighbourhoodEntails`, alongside a concrete non-Boolean, non-discrete benchmark on the three-element chain `Fin 3` (`fin3_three_way_eval_coincide`).

Where minor typographical or definitional discrepancies appear in `arXiv:2608.18947v1` (such as the swapped $(4)$/$(T)$ labels in Proposition 5.6(ii)–(iii) and the omitted unit axiom $(I_4)$ in Definition 5.7), the formalization includes both the literal predicate/relation with a compiling counterexample and the sharp mathematical theorem; see `## Formalization Notes` for full details.

## Section-to-Module Mapping

| Paper Section (`arXiv:2608.18947v1`) | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| Section 1 (`heyting.tex`, lines 1–35) | `Papers/arxiv-2608.18947/Syntax.lean` | `compl_anti_of_le`, `compl_bot_and_compl_top`, `le_compl_compl_self`, `compl_compl_compl_eq`, `compl_inf_compl_eq_compl_sup`, `compl_sup_compl_le_compl_inf`, `compl_inf_eq_himp_compl`, `heyting_pseudocomplement_properties` |
| Section 2 (`heyting.tex`, lines 38–91) | `Papers/arxiv-2608.18947/Syntax.lean` | `Formula`, `Formula.subst`, `IsIntModalLogic`, `IsPropositionalAxiom`, `IsIS4hAxiom`, `Derivable`, `LiteralDerivable`, `RightAssocDerivable`, `IsProvable`, `iS4hLogic`, `isIntModalLogic_iS4hLogic`, `derivable_insert_iff` |
| Section 3 (`heyting.tex`, lines 92–165) | `Papers/arxiv-2608.18947/InteriorSemantics.lean` | `Upset`, `Upset.toSet_himp`, `IsInteriorOperator`, `InteriorHeytingAlgebra`, `IsPositiveInteriorOperator`, `InteriorPreorderFrame`, `evalInterior`, `ForcesInterior`, `InteriorEntails`, `soundness_interior`, `canonicalInteriorFrame`, `completeness_interior`, `derivable_iff_interiorEntails` |
| Section 4 (`neighbourhood.tex`, lines 1–82) | `Papers/arxiv-2608.18947/UpsetTopology.lean` | `IsUpsetTopology`, `UpSpace`, `evalUp`, `ForcesUp`, `UpEntails`, `GlobalUpEntails`, `InteriorPreorderFrame.toUpSpace`, `UpSpace.toInteriorPreorderFrame`, `interiorPreorderFrameEquivUpSpace`, `sigmaInteriorPreorderFrameEquivUpSpace`, `evalInterior_eq_evalUp`, `derivable_iff_upEntails` |
| Section 5 (`neighbourhood.tex`, lines 83–277) | `Papers/arxiv-2608.18947/NeighbourhoodSemantics.lean` | `NeighbourhoodSpace`, `NeighbourhoodSpace.interiorOp`, `NeighbourhoodSpace.IsFiltered`, `NeighbourhoodSpace.IsFiltered.validOnNeighbourhoodSpace_axiomK`, `validOnNeighbourhoodSpace_axiomT_iff`, `validOnNeighbourhoodSpace_axiomFour_iff`, `NeighbourhoodSpace.IsCoherent`, `CoherentNeighbourhoodSpace`, `interiorPreorderFrameEquivCoherentNeighbourhoodSpace`, `evalInterior_eq_evalNeighbourhood`, `derivable_iff_coherentNeighbourhoodEntails` |
| Section 6 (`template-sajl.tex`, lines 149–152) | `Papers/arxiv-2608.18947/SemanticEquivalence.lean` | `upSpaceEquivCoherentNeighbourhoodSpace`, `sigmaUpSpaceEquivCoherentNeighbourhoodSpace`, `evalUp_eq_evalNeighbourhood`, `upEntails_iff_coherentNeighbourhoodEntails`, `is4h_consequence_tfae`, `is4h_consequence_tfae_nat`, `fin3_three_way_eval_coincide` |
