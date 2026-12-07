# Formalization of `arXiv:2608.06432` — *Solution Space Partitioning for Extremal Set Theory*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Jesse Looney, Jonah McDonald, Allison Klingler, Gloria Wu, Jonad Pulaj, and Haoze Wu,
  *Solution Space Partitioning for Extremal Set Theory*
  ([`arXiv:2608.06432v2`](https://arxiv.org/abs/2608.06432),
  DOI [`10.34727/2026/isbn.978-3-85448-093-8_75`](https://doi.org/10.34727/2026/isbn.978-3-85448-093-8_75))
- **Root module**: `Papers/arxiv_2608_06432.lean` (`Papers.arxiv_2608_06432`)
- **Supporting set-family module**: `PaperLib/Combinatorics/SetFamily/DownsetMatching.lean`
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
  `sorry` or custom megatheorem axioms.

## Source & Attribution

- **Title**: *Solution Space Partitioning for Extremal Set Theory*
- **Author(s)**: Jesse Looney, Jonah McDonald, Allison Klingler, Gloria Wu, Jonad Pulaj, and
  Haoze Wu
- **Source**: [https://arxiv.org/abs/2608.06432](https://arxiv.org/abs/2608.06432)
  (`arXiv:2608.06432`, published in *Formal Methods in Computer-Aided Design 2026*, TU Wien Academic
  Press, DOI [`10.34727/2026/isbn.978-3-85448-093-8_75`](https://doi.org/10.34727/2026/isbn.978-3-85448-093-8_75))
- **Copyright**: Copyright © 2026 Jesse Looney, Jonah McDonald, Allison Klingler, Gloria Wu, Jonad
  Pulaj, and Haoze Wu (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2608_06432.lean` and
  `Papers/arxiv_2608_06432/*.lean`) and accompanying `README.md` files are a modified,
  adapted work generated autonomously by AI from the source paper: informal definitions, examples,
  lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs.
  Original paper source files are not redistributed here. Nothing in this formalization implies
  endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope & Boundaries

This formalization covers every mathematical definition, worked example, lemma, and theorem across
the compiled paper (`main.tex` §§2, 4, 4.1–4.3, 5.1, 6.3 and `appendix.tex` Appendix A) in Lean with
standard axioms:

1. **Core partitioning calculus (§2, §4, §4.1, Appendix A)**:
   Finite ground sets `Fin n`, stars (`Papers.arxiv_2608_06432.principalStar`,
   `Papers.arxiv_2608_06432.IsStar`), family isomorphism classes (`Papers.arxiv_2608_06432.isoClass` built
   on `Finset.FamilyIsomorphic`), existential and isomorphism-invariant family predicates, Example 1
   (`Papers.arxiv_2608_06432.chvatalPred` and its equivalence with `Finset.HasChvatalStarBoundOn`),
   extension-completion pairs (`Papers.arxiv_2608_06432.IsExtCompPair`), `Node` and state
   concretizations, the `Branch` and `Prune` rules, Example 2, Lemmas 1–5, Theorem 1 (soundness and
   completeness of `symbreak`), Theorem 2 (preservation of pairwise-disjoint concretizations), and
   Theorem 3 (strong normalization via `Relation.wellFounded_tupleLex` on node-magnitude multiplicity
   tuples).
2. **Isomorphism-aware symmetry breaking and SAT/ILP pruning (§4.2, §4.3, Appendix A)**:
   `Papers.arxiv_2608_06432.extIso` and `Papers.arxiv_2608_06432.compIso`, Example 3 (banning all
   singletons in one branch), Lemmas 6–8, Theorem 4 (`IsExtCompPair extIso compIso`), Theorem 5
   (strict decrease of concretization cardinalities), Appendix Theorem 1 (branching never bans a
   child's current family), Boolean variable assignments, node-restricted predicates `nodePred`,
   SAT node formulas `psiNode` and CNF clause sets (`alphaClauses`, `betaClauses` over
   `BooleanFunction.Literal`), 0–1 integer linear programming node constraints
   (`NodeILPConstraints`), Lemma 9, Theorem 6 (`nodePred` pruning equivalence), symmetry-refined
   predicates `nodePredSym` and `sigmaFormula = sigmaCNFFormula`, and Theorem 7.
3. **Chvátal's Conjecture SAT & ILP encodings and downset matchings (§5.1, §6.3)**:
   - In `PaperLib/Combinatorics/SetFamily/DownsetMatching.lean`, we prove the Harris–Kleitman /
     Hall disjoint-matching theorem between downsets, the sharp cross-intersecting sum bound
     `#ℱ + #𝒢 ≤ max #𝒜 #ℬ`, and the unconditional elimination of sets of size `≤ 2` (and singleton
     downset padding) for Chvátal counterexamples.
   - In `Papers/arxiv_2608_06432/ChvatalSAT.lean`, we prove Theorem 8 (existence of minimal-downset,
     maximal-intersecting counterexamples), formalize all seven SAT constraints `(c1)`–`(c7)` and
     Table 1 characterizations alongside explicit CNF clauses on `BooleanFunction.Literal (2 * 2 ^ n)`,
     and prove equisatisfiability with `chvatalPred` and isomorphism invariance of `chvatalSATPred`.
   - In `Papers/arxiv_2608_06432/ChvatalILP.lean` and `Papers/arxiv_2608_06432.lean`, we formalize
     the Eifler–Gleixner–Pulaj integer linear program $P_{\mathrm{red}} \setminus \{(7\mathrm{h})\}$
     with attained optimal value `chvatalILPOptVal`, prove equisatisfiability with `chvatalPred` and
     isomorphism invariance of `chvatalILPPred`, verify that initial branching on `{{1, 2, 3, 4}}`
     recovers `(7h)` on the left child while excluding all 4-subsets on the right child, prove the
     end-to-end partitioned leaf-certificate soundness theorem
     `hasChvatalStarBoundOn_of_symbreakSteps_iso_leaf_optVal_pos`, and establish Chvátal's bound and
     ILP/SAT unsatisfiability unconditionally for `1 ≤ n ≤ 3`.

**Scope boundary on empirical benchmarks and external `n = 8` VIPR certificates**: Sections 5 (Rust
library architecture) and 6.1–6.3 (empirical runtime comparisons of `symbreak` against `march_cu`,
Kissat, and SCIP, together with the external 14 GB Zenodo archive of 38 VIPR branch-and-bound
certificates for `n = 8`) are computational experiments and external solver artifacts that are not
replayed inside Lean. Instead, `hasChvatalStarBoundOn_of_symbreakSteps_iso_leaf_optVal_pos`
formalizes the deductive partitioning bridge highlighted in §6.3 (`main.tex` L700–703): for any
`n ≥ 1`, any `symbreak` partition from `{⟨∅, ∅⟩}` whose leaf node ILPs all have positive optimal
objective value implies `Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n))`.

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2608.06432`) | Module | Key Declarations |
|:--- |:--- |:--- |
| §2 & §4 Preliminaries, Example 1 (`φ^{Chv}`), Eqs. `(1)`–`(3)` | `Papers/arxiv_2608_06432/Calculus.lean` | `Papers.arxiv_2608_06432.principalStar`, `Papers.arxiv_2608_06432.IsStar`, `Papers.arxiv_2608_06432.isoClass`, `Papers.arxiv_2608_06432.existsPred`, `Papers.arxiv_2608_06432.IsIsoInvariant`, `Papers.arxiv_2608_06432.IsSatisfiable`, `Papers.arxiv_2608_06432.chvatalPred`, `Papers.arxiv_2608_06432.not_existsPred_chvatalPred_univ_iff_hasChvatalStarBoundOn`, `Papers.arxiv_2608_06432.IsExtCompPair`, `Papers.arxiv_2608_06432.basicExt`, `Papers.arxiv_2608_06432.basicComp`, `Papers.arxiv_2608_06432.isExtCompPair_basicExt_basicComp` |
| §4.1 Core calculus (`Node`, `Branch`, `Prune`), Example 2 | `Papers/arxiv_2608_06432/Calculus.lean` | `Papers.arxiv_2608_06432.Node`, `Papers.arxiv_2608_06432.compSet`, `Papers.arxiv_2608_06432.Node.concretization`, `Papers.arxiv_2608_06432.stateConcretization`, `Papers.arxiv_2608_06432.CanBranch`, `Papers.arxiv_2608_06432.BranchStep`, `Papers.arxiv_2608_06432.PruneStep`, `Papers.arxiv_2608_06432.SymbreakStep`, `Papers.arxiv_2608_06432.SymbreakSteps`, `Papers.arxiv_2608_06432.symbreakSteps_example_emptySet` |
| §4.1 Lemmas 1–2 (`lem:children-union`, `lem:children-intersection`) | `Papers/arxiv_2608_06432/Calculus.lean` | `Papers.arxiv_2608_06432.children_concretization_union`, `Papers.arxiv_2608_06432.children_concretization_inter`, `Papers.arxiv_2608_06432.disjoint_children_concretization` |
| §4.1 & App. A Theorems 1–2 (`thm:symbreak-preserves-counterexamples`, `thm:symbreak-preserves-disjoint`) | `Papers/arxiv_2608_06432/Calculus.lean` | `Papers.arxiv_2608_06432.existsPred_stateConcretization_iff_of_symbreakSteps`, `Papers.arxiv_2608_06432.existsPred_stateConcretization_iff_of_reflTransGen`, `Papers.arxiv_2608_06432.pairwiseDisjoint_of_symbreakSteps`, `Papers.arxiv_2608_06432.pairwiseDisjoint_of_reflTransGen` |
| §4.1 Lemmas 3–5 & App. A Theorem 3 (`thm:symbreak-terminates`) | `Papers/arxiv_2608_06432/Calculus.lean` | `Papers.arxiv_2608_06432.not_canBranch_of_concretization_eq_empty`, `Papers.arxiv_2608_06432.Node.magnitude`, `Papers.arxiv_2608_06432.concretization_eq_empty_of_magnitude_eq_zero`, `Papers.arxiv_2608_06432.magnitude_branchChildren_lt`, `Papers.arxiv_2608_06432.isTerminating_symbreakStep`, `Papers.arxiv_2608_06432.not_exists_infinite_symbreakStep_seq` |
| §4.2 `extIso`, `compIso`, Example 3, Lemmas 6–7, Theorem 4 | `Papers/arxiv_2608_06432/SymmetryBreaking.lean` | `Papers.arxiv_2608_06432.extIso`, `Papers.arxiv_2608_06432.compIso`, `Papers.arxiv_2608_06432.singleton_symmetry_reduction_of_two_le`, `Papers.arxiv_2608_06432.self_mem_compIso`, `Papers.arxiv_2608_06432.compIso_subset_of_mem_compIso`, `Papers.arxiv_2608_06432.isExtCompPair_extIso_compIso` |
| §4.2 Lemma 8, Theorem 5 (`thm:branch-decreases-card`), App. A Theorem 1 (`thm:branch-never-bans-f`) | `Papers/arxiv_2608_06432/SymmetryBreaking.lean` | `Papers.arxiv_2608_06432.not_canBranch_of_curr_mem_compSet_compIso`, `Papers.arxiv_2608_06432.card_concretization_branchLeft_lt`, `Papers.arxiv_2608_06432.card_concretization_branchRight_lt`, `Papers.arxiv_2608_06432.branch_never_bans_curr` |
| §4.3 `φ_N`, SAT `ψ_N`, ILP Eqs. `(11)`–`(12)`, Lemma 9, Theorem 6 (`thm:prune-formula`) | `Papers/arxiv_2608_06432/SymmetryBreaking.lean` | `Papers.arxiv_2608_06432.familyAssignmentEquiv`, `Papers.arxiv_2608_06432.predOfConstraints`, `Papers.arxiv_2608_06432.nodePred`, `Papers.arxiv_2608_06432.psiNode`, `Papers.arxiv_2608_06432.alphaClauses`, `Papers.arxiv_2608_06432.betaClauses`, `Papers.arxiv_2608_06432.NodeILPConstraints`, `Papers.arxiv_2608_06432.mem_compSet_compIso_of_familyIsomorphic`, `Papers.arxiv_2608_06432.existsPred_concretization_compIso_iff_isSatisfiable_nodePred` |
| §4.3 & App. A `φ_N^p`, `σ_p`, Theorem 7 (`thm:prune-formula-sym`) | `Papers/arxiv_2608_06432/SymmetryBreaking.lean` | `Papers.arxiv_2608_06432.nodePredSym`, `Papers.arxiv_2608_06432.sigmaFormula_eq_sigmaCNFFormula`, `Papers.arxiv_2608_06432.psiNodeSym`, `Papers.arxiv_2608_06432.sigmaClauses`, `Papers.arxiv_2608_06432.existsPred_concretization_compIso_iff_isSatisfiable_nodePredSym` |
| §5.1 Downset disjoint matchings & Chvátal `(7f)`/`(7g)` reductions | `PaperLib/Combinatorics/SetFamily/DownsetMatching.lean` | `Finset.card_le_card_filter_exists_disjoint_of_isLowerSet`, `Finset.exists_disjoint_injOn_of_isLowerSet`, `Finset.card_add_card_le_max_of_crossIntersecting_isLowerSet`, `Finset.card_le_sup_star_of_exists_card_le_two`, `Finset.three_le_card_of_mem_of_sup_star_lt`, `Finset.sup_star_union_singletons_lt_of_sup_star_lt` |
| §5.1 Theorem 8, SAT encoding `(c1)`–`(c7)`, Table 1, `φ^{SAT}` | `Papers/arxiv_2608_06432/ChvatalSAT.lean`, `Papers/arxiv_2608_06432.lean` | `Papers.arxiv_2608_06432.exists_minimal_downset_maximal_intersecting_counterexample`, `Papers.arxiv_2608_06432.ChvatalSATPair`, `Papers.arxiv_2608_06432.chvatalSATPred`, `Papers.arxiv_2608_06432.boolConj_chvatalSATClauses_and_card_iff_chvatalSATPair`, `Papers.arxiv_2608_06432.isSatisfiable_chvatalSATPred_iff_chvatalPred`, `Papers.arxiv_2608_06432.isIsoInvariant_chvatalSATPred` |
| §5.1 & §6.3 ILP encoding $P_{\mathrm{red}} \setminus \{(7\mathrm{h})\}$, `{{1,2,3,4}}` branch, partitioned leaf soundness | `Papers/arxiv_2608_06432/ChvatalILP.lean`, `Papers/arxiv_2608_06432.lean` | `Papers.arxiv_2608_06432.ChvatalILPFeasible`, `Papers.arxiv_2608_06432.chvatalILPOptVal`, `Papers.arxiv_2608_06432.chvatalILPPred`, `Papers.arxiv_2608_06432.isSatisfiable_chvatalILPPred_iff_chvatalPred`, `Papers.arxiv_2608_06432.isIsoInvariant_chvatalILPPred`, `Papers.arxiv_2608_06432.chvatalILPSerialFeasible_of_branchLeft_fourElemSet`, `Papers.arxiv_2608_06432.y_eq_zero_of_card_eq_four_of_branchRight_fourElemSet`, `Papers.arxiv_2608_06432.hasChvatalStarBoundOn_of_symbreakSteps_iso_leaf_optVal_pos` |
