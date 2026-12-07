# Refutation Calculi for Lattice-Based Logics: From Display to Tableaux

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Refutation calculi for lattice-based logics: from display to tableaux** by Andrea De Domenico, Giuseppe Greco, Alessandra Palmigiano, Mario Piazza, and Andrea Sabatini (`arXiv:2605.24717`), formalized in `namespace Papers.arxiv_2605_24717` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing *Refutation calculi for lattice-based logics: from display to tableaux* (`arXiv:2605.24717`). For each item, the formalization includes both a compiling counterexample on genuine complete $\mathcal{L}$-algebras and proof calculi satisfying all standing assumptions of the paper, and the sharpened theorem proved under standard Lean axioms.

---

### 1. Distinctness Side Condition $p \neq q$ in Initial Antisequent Rule $\mathrm{Ax}4$ and Open Tableau Clashes

- **Source location**: `arXiv:2605.24717`, Section 3 (initial antisequent rule $\mathrm{Ax}4$: $\dfrac{}{p \nvdash q}$) and Section 5 (open-branch clash form $p \vdash q$).
- **Note**: In both tables, the atomic antisequent / clash form $p \nvdash q$ (resp. $p \vdash q$) is printed without the side condition $p \neq q$, although the proof of Theorem 2 ("$p \nvdash q$, with $p$ and $q$ distinct") and Example 3 (which continues past $p \vdash p$ and $q \vdash q$) rely on $p \neq q$. When $p = q$, the identity sequent $p \vdash p$ is cut-free derivable in $\underline{\mathrm{D.LE}}$ and valid in every complete $\mathcal{L}$-algebra.
- **Lean counterexamples**:
  - `Papers.arxiv_2605_24717.errata_ax4_diag_cutFreeDeriv` (`RefutationCalculus.lean`): proves `DLECutFreeDeriv L ⟨.fml .prec (.var p), .fml .succ (.var p)⟩ ∧ DLEDeriv L ⟨.fml .prec (.var p), .fml .succ (.var p)⟩`.
  - `Papers.arxiv_2605_24717.errata_tableau_diag_clash` (`Tableaux.lean`): proves `Sequent.Valid L ⟨.fml .prec (.var p), .fml .succ (.var p)⟩`, `HasClosedTableau`, and `¬ IsTableauClash`.
- **Formalized resolution**: `DLERefDeriv.ax4` and `Sequent.IsTableauClash.ax4` include `(hne : p ≠ q)`.

---

### 2. Side Conditions on Lattice Rules $\wedge_L$ and $\vee_R$ in $\mathrm{D.LE}^r$ and $\mathrm{T.LE}$

- **Source location**: `arXiv:2605.24717`, Section 3 (lattice rules $\wedge_L$ and $\vee_R$ with side condition $^{\ast\ast\ast}$) and Section 5 (contrapositive lattice tableau rules with side condition $^{***}$).
- **Note**: The printed rule schemas write $\varphi_1 \wedge \varphi_2 \nvdash \Sigma'[A_{1i} \wedge A_{2i}]_{i \in I}^{\mathrm{pre}}[B_{1j} \vee B_{2j}]_{j \in J}^{\mathrm{suc}}$ (and dually for $\vee_R$) under the side condition that the passive structure $\Sigma'$ (resp. $\Pi'$) is residual-free and not branching (Definition 3). Two implicit invariants used in the soundness proof of Theorem 1 are omitted from that wording:
  1. **Exhaustiveness of displayable $+\wedge / -\vee$ positions**: the index sets $I$ and $J$ must range over *all* displayable precedent-conjunction and succedent-disjunction formula positions of $\Sigma'$, rather than an arbitrary subset (such as $I = J = \emptyset$). Otherwise, for pairwise distinct atoms $p, q, r$, the sequent $p \wedge q \vdash (p \wedge q) \vee r$ is cut-free derivable in $\underline{\mathrm{D.LE}}$, its succedent $(p \wedge q) \vee r$ is residual-free and non-branching, and both $p \nvdash (p \wedge q) \vee r$ and $q \nvdash (p \wedge q) \vee r$ are derivable in $\mathrm{D.LE}^r$.
  2. **Reduced displayable formula leaves (`IsReducedNonBranching`)**: non-branching alone (`NoResiduals ∧ ¬ IsBranching`) permits displayable non-branching invertible leaves such as $-g(\cdots)$ or $-\bot$ on the succedent side (and $+f(\cdots)$ or $+\top$ on the precedent side) before $\mathrm{opGR} / \bot_R / \mathrm{opFL} / \top_L$ has been applied. For a unary monotone $g \in \mathcal{G}$ ($\varepsilon_g(1) = 1$) and pairwise distinct atoms $p, q, r$, the sequent $g(p) \wedge g(q) \vdash g((p \wedge q) \vee r)$ is cut-free derivable in $\underline{\mathrm{D.LE}}$; its succedent $Y = g((p \wedge q) \vee r)$ is residual-free, non-branching under Definition 3, and has no displayable $+\wedge$ or $-\vee$ formula leaves (since $(p \wedge q) \vee r$ sits inside the formula connective $g$, not under $\check{g}$), while both $g(p) \nvdash Y$ and $g(q) \nvdash Y$ are derivable in $\mathrm{D.LE}^r$. Requiring $\Sigma'$ (resp. $\Pi'$) to have reduced displayable leaves (`Struct.IsReducedNonBranching`, which holds once $g_R, f_L, \top_L, \bot_R$ have been applied, matching the case hypothesis in the proof of Theorem 2) restores soundness while preserving full completeness.
- **Lean counterexamples**:
  - `Papers.arxiv_2605_24717.errata_infL_empty_subset` and concrete `Fin 3` instantiation `errata_infL_empty_fin3` (`RefutationCalculus.lean`).
  - `Papers.arxiv_2605_24717.errata_infL_opG_nonReduced` and concrete `Fin 3` instantiation `errata_infL_opG_fin3` (`RefutationCalculus.lean`).
- **Formalized resolution**: `DLERefDeriv.infL`, `DLERefDeriv.supR`, `TableauRule.infL`, and `TableauRule.supR` quantify over all structural positions `StructPos` (`infLExtensions` / `supRExtensions` via `Struct.allPos`) and require `Struct.IsReducedNonBranching` on the passive structure; Theorems 1, 2, and 3 are proved in full generality under this formulation.

---

### 3. Residual-Freeness Hypothesis in Corollary 1 and Theorem 3

- **Source location**: `arXiv:2605.24717`, Section 4, Corollary 1 (`cor:completeness`) and Section 5, Theorem 3.
- **Note**: Theorem 2 (`th:refutationcomplete`) explicitly assumes that $\Pi \vdash \Sigma$ contains no residual connectives from $\mathcal{F}^* \cup \mathcal{G}^*$ (`Sequent.NoResiduals`), whereas Corollary 1 ("the refutation calculus $\mathrm{D.LE}^r$ is complete") and Theorem 3 ("A sequent $\Pi \vdash \Sigma$ is valid iff some closed tableau tree exists for it") omit that assumption. When a $\mathrm{D.LE}$-sequent contains residual structural connectives on both sides in a configuration where *every* display-equivalent sequent still contains at least one residual connective, the residual-freeness side conditions on the structural rules of $\mathrm{D.LE}^r$ and $\mathrm{T.LE}$ prevent any non-display rule from firing:
  - Consider `twoUnaryFSig` with a unary antitone connective $f_0 \in \mathcal{F}$ ($\varepsilon_{f_0}(1) = \partial$) and a unary monotone connective $f_1 \in \mathcal{F}$ ($\varepsilon_{f_1}(1) = 1$), and the sequent $S_0 = \hat{f}_0^\sharp(\check{\bot}) \vdash \check{f}_1^\sharp(\check{\bot})$ (`twoResidualSequent`).
  - On the three-element chain complete lattice `Fin 3` ($0 < 1 < 2$), setting $f_0(0) = 2, f_0(1) = f_0(2) = 0$ and $f_1(0) = 0, f_1(1) = f_1(2) = 2$ defines a genuine complete $\mathcal{L}$-algebra (`fin3TwoUnaryFAlgebra`) in which $\llbracket \hat{f}_0^\sharp(\check{\bot}) \rrbracket = \bigwedge \{ x \mid f_0(x) \le 0 \} = 1$ and $f_1(1) = 2 \not\le 0$, so $S_0$ is invalid (and hence underivable in $\mathrm{D.LE}$).
  - However, the `DisplayEquiv`-class of $S_0$ consists strictly of $\{ S_0,\; \hat{f}_1(\hat{f}_0^\sharp(\check{\bot})) \vdash \check{\bot},\; \hat{f}_0(\check{f}_1^\sharp(\check{\bot})) \vdash \check{\bot} \}$, each of which contains a residual connective, so $S_0$ is underivable in $\mathrm{D.LE}^r$ and admits a terminated clash-free (hence closed) tableau tree in $\mathrm{T.LE}$.
  Note that $\mathbf{L}_{\mathrm{LE}}$-formula sequents $\varphi \vdash \psi$ contain no residuals, so completeness and constructive decidability for $\mathbf{L}_{\mathrm{LE}}$ (`instDecidableBasicLEDeriv`) hold without any additional assumption.
- **Lean counterexamples**:
  - `Papers.arxiv_2605_24717.errata_twoResidualSequent_not_dleRefDeriv_fin3` (`RefutationCompleteness.lean`).
  - `Papers.arxiv_2605_24717.errata_twoResidualSequent_hasClosedTableau_fin3` (`Tableaux.lean`).
- **Formalized resolution**:
  - For $\mathrm{D.LE}$-sequents, Corollary 1 and Theorem 3 are proved both under `S.NoResiduals` (`DLERefDeriv.iff_not_valid_of_noResiduals`, `Sequent.valid_iff_hasClosedTableau_of_noResiduals`) and for any sequent display-equivalent to a residual-free sequent (`DLERefDeriv.iff_not_valid_of_displayEquiv_noResiduals`, `Sequent.valid_iff_hasClosedTableau_of_displayEquiv_noResiduals`).
  - Unconditional syntactic equivalence `S.HasClosedTableau ↔ ¬ DLERefDeriv L S` (`Sequent.hasClosedTableau_iff_not_dleRefDeriv`), unconditional termination (`Sequent.exists_terminated_tableauTree`, `Sequent.buildTerminatedTableau`), and unconditional $\mathbf{L}_{\mathrm{LE}}$-formula equivalences and decidability (`basicLEDeriv_iff_not_dleRefDeriv`, `basicLEDeriv_xor_dleRefDeriv`, `BasicLEDeriv.iff_hasClosedTableau`, `instDecidableBasicLEDeriv`) hold without restriction.

---

### 4. Inclusion of $\top_L / \bot_R$ and Passive Residuals in $f_L / g_R$ in the Section 5 Tableau Presentation

- **Source location**: `arXiv:2605.24717`, Section 5 (logical tableau rules for $f \in \mathcal{F}$ and $g \in \mathcal{G}$ with side condition $^{**}$, and lattice tableau rules).
- **Note**: Section 5 defines the tableau rules as contrapositive versions of $\mathrm{D.LE}^r$ rules, but two printed conventions in the Section 5 rule figures diverge from $\mathrm{D.LE}^r$:
  1. **Lattice unit rules $\top_L$ and $\bot_R$**: the lattice-connective figure in Section 5 omits the contrapositive rules for $\top_L$ ($\top \vdash \Sigma \longrightarrow \hat{\top} \vdash \Sigma$) and $\bot_R$ ($\Pi \vdash \bot \longrightarrow \Pi \vdash \check{\bot}$) present in Section 3's $\mathrm{D.LE}^r$. Without $\top_L$ and $\bot_R$, the invalid sequent $\top \vdash \bot$ matches none of the nine open-branch clash forms and triggers no rule, making the single-node tree $[\top \vdash \bot]$ a terminated closed tableau.
  2. **Passive residuals in $f_L$ and $g_R$**: side condition $^{**}$ ("$f_1 \neq f_2$ and $g_1 \neq g_2$, and the premises of all the other rules above should not contain residuals") sits beneath the entire logical-rule block that begins with $f_L$ and $g_R$, whereas in Section 3's $\mathrm{D.LE}^r$ the rules $f_L$ and $g_R$ carry *no* residual-freeness restriction. Requiring the premise of $f_L$ (or $g_R$) to be residual-free blocks decomposition after a display rule introduces a residual on the passive side: for unary monotone $f \in \mathcal{F}$ ($\varepsilon_f(1) = 1$) and atoms $p, q, r$, the invalid residual-free sequent $S_0 = f(f(p)) \vdash q \vee r$ has unique non-redundant steps $S_1 = \hat{f}(f(p)) \vdash q \vee r$ (`opFL`, since $f(f(p))$ is not reduced) and $S_2 = f(p) \vdash \check{f}^\sharp_1(q \vee r)$ (`display`), at which point $B_2 = [S_2, S_1, S_0]$ has no clash and every applicable rule has premise $S_2$, whose succedent contains $\check{f}^\sharp_1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2605_24717.errata_tableau_top_bot` (`Tableaux.lean`).
  - `Papers.arxiv_2605_24717.errata_tableau_opFL_residual` and concrete `Fin 3` instantiation `errata_tableau_opFL_residual_fin3` (`Tableaux.lean`).
- **Formalized resolution**: `TableauRule` includes `topL` and `botR` and leaves `opFL` and `opGR` unrestricted on passive residuals, matching $\mathrm{D.LE}^r$ 1-to-1 (`Sequent.hasClosedTableau_iff_not_dleRefDeriv`).

## Source & Attribution

- **Title**: *Refutation calculi for lattice-based logics: from display to tableaux*
- **Author(s)**: Andrea De Domenico, Giuseppe Greco, Alessandra Palmigiano, Mario Piazza, Andrea Sabatini
- **Copyright**: Copyright © 2026 Andrea De Domenico, Giuseppe Greco, Alessandra Palmigiano, Mario Piazza, Andrea Sabatini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.24717 (`arXiv:2605.24717v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled sections (Sections 2–5) of `arXiv:2605.24717` under standard Lean axioms, without external axioms or unproved hypotheses, over arbitrary signature and atom universes (`{F : Type u} {G : Type v} {AtProp : Type w}`):

1. **Non-distributive lattice-expansion logics and proper display calculi (Section 2)**:
   - Order-types (`Polarity`), arbitrary signatures $\mathcal{L}_{\mathrm{LE}}(\mathcal{F}, \mathcal{G})$ (`LESignature`), expanded residuated signatures $(\mathcal{F}^*, \mathcal{G}^*)$ (`LESignature.expanded`), the binary $(1, \partial) / (\partial, 1)$ example (`binaryExampleSig`), the basic normal $\mathcal{L}_{\mathrm{LE}}$-logic $\mathbf{L}_{\mathrm{LE}}$ (Definition 1: `BasicLEDeriv`), and the basic fully residuated $\mathcal{L}_{\mathrm{LE}}^*$-logic $\mathbf{L}_{\mathrm{LE}}^*$ (Definition 2: `ResiduatedLEDeriv`).
   - Precedent and succedent display structures (`Struct`, `PrecStruct`, `SuccStruct`), single-step and multi-step display equivalence (`DisplayStep`, `DisplayEquiv` via `Relation.EqvGen`), the proper display calculus $\mathrm{D.LE}$ (`DLEDeriv`), and its cut-free fragment $\underline{\mathrm{D.LE}}$ (`DLECutFreeDeriv`).
   - Complete $\mathcal{L}$-algebras (`CompleteLEAlgebra`) built over Mathlib's `CompleteLattice`, canonical adjoints/residuals (`CompleteLEAlgebra.sharpF`, `CompleteLEAlgebra.flatG`), soundness of $\mathrm{D.LE}$, $\underline{\mathrm{D.LE}}$, $\mathbf{L}_{\mathrm{LE}}$, and $\mathbf{L}_{\mathrm{LE}}^*$, syntactic Dedekind–MacNeille/polarity completion via Mathlib's formal concept lattices (`CutFreeConcept`, `cutFreeConceptAlgebra`) yielding algebraic completeness and cut elimination (`Sequent.valid_iff_dleCutFreeDeriv`, `Sequent.valid_iff_dleDeriv`, `DLEDeriv.cut_elimination`), and Gehrke filter–ideal canonical extension (`PolarityConcept`, `polarityAlgebra`) yielding algebraic completeness of $\mathbf{L}_{\mathrm{LE}}$ and conservativity of $\mathrm{D.LE}$ and $\mathbf{L}_{\mathrm{LE}}^*$ (`BasicLEDeriv.iff_valid`, `BasicLEDeriv.iff_dleDeriv`, `BasicLEDeriv.iff_residuatedLEDeriv`).
2. **Refutation display calculus $\mathrm{D.LE}^r$ (Section 3)**:
   - Signed generation trees and branching formulas, structures, and sequents (Definition 3: `Formula.IsBranching`, `Struct.IsBranching`, `Sequent.IsBranching`), reduced non-branching structures (`Struct.IsReducedNonBranching`), structural display positions (`StructPos`, `Struct.allPos`), and the four-case characterization of display equivalence on residual-free sequents (`DisplayEquiv.four_cases_of_noResiduals`).
   - The refutation display calculus $\mathrm{D.LE}^r$ (`DLERefDeriv`), Example 1 ($g(p \vee q) \nvdash g(p) \vee g(q)$: `opG_sup_not_distrib_refDeriv`, `opG_sup_not_distrib_refDeriv_fin2`), and Example 2 illustrating why the branching and residual-freeness side conditions cannot be dropped (`opG_inf_distrib_cutFreeDeriv`, `opG_inf_branching_premises_refDeriv`, `checkG_inf_isBranching`, `sharpF_opF_not_noResiduals`).
3. **Soundness, completeness, and decidability via $\mathrm{D.LE}^r$ (Section 4)**:
   - Contrapositive cut-free $\underline{\mathrm{D.LE}}$ proof-analysis lemmas (`DLECutFreeDeriv.hatFBot_inv`, `topCheckG_inv`, `hatFVar_inv`, `varCheckG_inv`, `hatFCheckG_inv`, `opFR_inv`, `opGL_inv`, `opFRNe_inv`, `opGLNe_inv`, `infL_inv`, `supR_inv`) and Theorem 1 (`DLERefDeriv.not_dleCutFreeDeriv`, `DLERefDeriv.not_dleDeriv`, `DLERefDeriv.not_valid`).
   - Operational formula counterparts on residual-free structures (`Struct.opCounterpart`), Theorem 2 (`DLERefDeriv.of_not_dleDeriv`), and Corollary 1 (`DLERefDeriv.iff_not_valid_of_noResiduals`, `DLERefDeriv.iff_not_valid_of_displayEquiv_noResiduals`, `dleDeriv_xor_dleRefDeriv_of_noResiduals`, `basicLEDeriv_iff_not_dleRefDeriv`, `basicLEDeriv_xor_dleRefDeriv`, and computable `instDecidableBasicLEDeriv` / `BasicLEDeriv.decideBool` under `[DecidableEq F] [DecidableEq G] [DecidableEq AtProp]`).
4. **Tableau calculus $\mathrm{T.LE}$ and executable decision procedures (Section 5)**:
   - Contrapositive tableau rules (`TableauRule`), open-branch clashes (`Sequent.IsTableauClash`), cumulative-branch tableau trees (`TableauTree`), finite reachability bounds (`ReachableBound`, `Sequent.finite_reachableBound`), termination (`Sequent.exists_terminated_tableauTree` and computable `Sequent.buildTerminatedTableau`), confluence of terminated tableau trees (`TableauTree.isClosed_iff_of_isTerminated`), syntactic equivalence between closed tableaux and non-refutability in $\mathrm{D.LE}^r$ (`Sequent.hasClosedTableau_iff_not_dleRefDeriv`), Theorem 3 (`Sequent.valid_iff_hasClosedTableau_of_noResiduals`, `Sequent.valid_iff_hasClosedTableau_of_displayEquiv_noResiduals`, `BasicLEDeriv.iff_hasClosedTableau`), Example 3 (`opG_sup_not_distrib_open_tableau`, `opG_sup_not_distrib_open_tableau_fin2`), and computable `Decidable` instances in `Decidability.lean`.

Where printed rule side conditions or corollary statements in `arXiv:2605.24717` omit conditions used in the proofs (such as $p \neq q$ in atomic clashes, exhaustive $+\wedge / -\vee$ replacement and reduced passive leaves in $\wedge_L / \vee_R$, residual-freeness up to display equivalence in Corollary 1 and Theorem 3, $\top_L / \bot_R$ in the tableau figure, and passive residuals in tableau $f_L / g_R$), both the sharpened rules/theorems and explicit finite counterexamples to the unsharpened readings are formalized and documented in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2605_24717/Syntax.lean` | §2 | Order-types, signatures $\mathcal{L}_{\mathrm{LE}}$ and $\mathcal{L}_{\mathrm{LE}}^*$, logics $\mathbf{L}_{\mathrm{LE}}$ (Definition 1) and $\mathbf{L}_{\mathrm{LE}}^*$ (Definition 2), display structures, display postulates, $\mathrm{D.LE}$ and cut-free $\underline{\mathrm{D.LE}}$, residual-freeness, and sequent complexity |
| `Papers/arxiv_2605_24717/AlgebraicSemantics.lean` | §2 | Complete $\mathcal{L}$-algebras (`CompleteLEAlgebra`), canonical residuals, concrete benchmark algebras, formula/structure/sequent evaluation, and soundness of $\mathrm{D.LE}$, $\underline{\mathrm{D.LE}}$, $\mathbf{L}_{\mathrm{LE}}$, and $\mathbf{L}_{\mathrm{LE}}^*$ |
| `Papers/arxiv_2605_24717/Completeness.lean` | §2, §4 | Formal-concept-lattice completeness (`cutFreeConceptAlgebra`), algebraic cut elimination (`DLEDeriv.cut_elimination`), and Gehrke filter–ideal polarity completion (`polarityAlgebra`, `BasicLEDeriv.iff_valid`, `BasicLEDeriv.iff_dleDeriv`, `BasicLEDeriv.iff_residuatedLEDeriv`) |
| `Papers/arxiv_2605_24717/RefutationCalculus.lean` | §3, §4 | Signed generation trees and branching (Definition 3: `IsBranching`, `IsReducedNonBranching`), structural display zippers (`StructPos`), four-case display decomposition (`DisplayEquiv.four_cases_of_noResiduals`), $\mathrm{D.LE}^r$ (`DLERefDeriv`), Examples 1 & 2, and §3 counterexamples |
| `Papers/arxiv_2605_24717/RefutationSoundness.lean` | §4 | Contrapositive cut-free $\underline{\mathrm{D.LE}}$ proof-analysis lemmas and Theorem 1 (`DLERefDeriv.not_dleCutFreeDeriv`, `DLERefDeriv.not_dleDeriv`, `DLERefDeriv.not_valid`) |
| `Papers/arxiv_2605_24717/RefutationCompleteness.lean` | §4 | Operational counterparts (`Struct.opCounterpart`), Theorem 2 (`DLERefDeriv.of_not_dleDeriv`), Corollary 1 (`DLERefDeriv.iff_not_valid_of_noResiduals`, `dleDeriv_xor_dleRefDeriv_of_noResiduals`, `basicLEDeriv_xor_dleRefDeriv`), and the `Fin 3` residual counterexample (`errata_twoResidualSequent_not_dleRefDeriv_fin3`) |
| `Papers/arxiv_2605_24717/Tableaux.lean` | §5 | Contrapositive tableau rules (`TableauRule`), cumulative tableau trees (`TableauTree`), termination (`Sequent.exists_terminated_tableauTree`), confluence, Theorem 3 (`Sequent.valid_iff_hasClosedTableau_of_noResiduals`, `BasicLEDeriv.iff_hasClosedTableau`), Example 3, and §5 counterexamples |
| `Papers/arxiv_2605_24717/Decidability.lean` | §4, §5 | Computable (`noncomputable`-free) terminated-tableau builder (`Sequent.buildTerminatedTableau`) and `Decidable` decision procedures for `Sequent.HasClosedTableau`, `DLERefDeriv`, residual-free `DLEDeriv`, and `BasicLEDeriv` (Corollary 1) |
