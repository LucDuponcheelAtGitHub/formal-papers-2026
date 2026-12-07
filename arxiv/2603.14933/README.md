# From Herbrand Schemes to Functional Interpretation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sebastian Enqvist-Pyk, *From Herbrand schemes to functional interpretation* (`arXiv:2603.14933v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *From Herbrand schemes to functional interpretation*
- **Author(s)**: Sebastian Enqvist-Pyk
- **Copyright**: Copyright © 2026 Sebastian Enqvist-Pyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14933v1 (`arXiv:2603.14933v1`, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper presents a functional interpretation (a variant of Shoenfield's functional interpretation without Gödel's recursor) for classical first-order logic over an arbitrary language $\mathcal{L}$ containing at least one constant symbol, with the goal of giving a direct, self-contained proof of Herbrand's theorem via a simply typed $\lambda$-calculus extended with quantifier-free propositional case distinctions $[u \text{ if } A \text{ else } v]$.

All declarations live in `namespace Papers.arxiv_2603_14933`, built directly over Mathlib's `FirstOrder.Language`, `FirstOrder.Language.Term`, `Relation.ReflTransGen`, `Relation.EqvGen`, `Relation.Terminating`, `Multiset`, and `Finset`, and organized across the modules in `Papers/arxiv_2603_14933/`.

## Formalized Results

Every compiled definition, proposition, and theorem in the source paper (`main.tex`) is formalized in `Papers/arxiv_2603_14933/`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| §2 Type theory $\mathcal{L}^+$, terms, quantifier-free propositions (`main.tex:380-436`) | `Ty`, `Var`, `Term`, `QfProp` | `Syntax.lean` |
| **Proposition 1** (`main.tex:440-446`): every type is inhabited by a closed term | `Term.inhabitant`, `type_inhabited` | `Syntax.lean` |
| §2 Capture-avoiding individual-variable substitution $t[s/\alpha]$ | `Term.substInd`, `QfProp.substInd` | `SubstInd.lean` |
| §2 Literal and repaired reduction relations (`main.tex:448-465`) | `StepLiteral`, `PropStepLiteral`, `Step`, `PropStep`, `Steps`, `Conv`, `PropConv`, `prop2_literal_counterexample` | `Reduction.lean` |
| **Proposition 2** (`main.tex:467-494`): strong normalization and closed normal-form shape | `step_terminating`, `propStep_terminating`, `ClosedNFShape`, `closed_normal_form_shape`, `exists_closed_normal_form` | `Normalization.lean` |
| §2 Quantifier-free calculus $\mathsf{QF}$ (`main.tex:503-525`) | `QfsLiteral`, `Qfs`, `Qfs.sound_env`, `Qfs.sound`, `Qfs.substRule`, `QfsLiteral.toQfs`, `qfs_literal_contraction_counterexample` | `Qfs.lean` |
| §3 Extended $\mathcal{L}^+$-formulas and pure first-order $\mathcal{L}$-formulas (`main.tex:535-680`) | `Formula`, `FOFormula`, `FOFormula.toFormula`, `FOFormula.toQfProp` | `Formula.lean` |
| §3.1–3.2 Two-sided `G1c`, one-sided sequent calculus, translation $\tau$, and regularization (`main.tex:538-861`) | `G1c`, `OneSidedProof`, `OneSidedMultiset`, `translateG1c_multiset`, `translateG1c`, `OneSidedProof.substProof`, `OneSidedProof.regularize`, `OneSidedProof.closeFreeVars` | `G1c.lean`, `Sequent.lean` |
| §4.1 Evidence/counter-evidence types and winning formulas (`main.tex:869-948`) | `evidenceTy`, `counterEvidenceTy`, `winForm` | `Interpretation.lean` |
| **Proposition 3** (`main.tex:950-953`): convertibility preserves winning formulas in $\mathsf{QF}$ | `winForm_equiv_of_conv`, `winForm_subst0_equiv_of_conv` | `Interpretation.lean` |
| **Proposition 4** (`main.tex:956-959`): winning formulas of quantifier-free formulas | `winForm_of_quantifierFree`, `winForm_of_quantifierFree_closed` | `Interpretation.lean` |
| **Definition 1** (`main.tex:965-971`) & §4.2 Proof term transformers $F^p_i$ (`main.tex:972-1254`) | `TermTransformer` (`ren_nat`), `TermTransformer.isClosed`, `TermTransformer.weaken`, `TermTransformer.liftClosed`, `termTransformer`, `proofTermTransformer` | `ArgCombinators.lean`, `TermTransformer.lean`, `TermTransformerSubst.lean` |
| **Proposition 5** (`main.tex:1259-1262`): substitution lemma for $F^p_i$ | `termTransformer_substInd_general`, `termTransformer_substInd` | `SubstLemma.lean` |
| **Theorem 1** (`main.tex:1281-1285`, §5 `main.tex:1290-1626`): soundness of the functional interpretation | `soundness`, `soundness_regularized` | `Soundness.lean` |
| **Theorem 2 (Herbrand's Theorem)** (§6 `main.tex:1629-1647`): Herbrand term extraction and disjunction | `extractHerbrandTerms`, `herbrand_from_termTransformer_of_closed`, `herbrand_from_termTransformer`, `herbrand_theorem_oneSided`, `herbrand_theorem`, `herbrand_theorem_valid` | `Herbrand.lean` |
| Literal-`QF` soundness counterexample & intended-domain non-vacuity witnesses | `qfs_literal_soundness_counterexample`, `HerbrandSampleLang`, `soundness_nonvacuity_witness`, `herbrand_nonvacuity_witness` | `Herbrand.lean` |

## Formalization Notes

During formalization of `arXiv:2603.14933v1`, two localized omissions were identified in the literal formulations of the rewrite system and the quantifier-free equational calculus in §2. Both are repairable without changing any theorem statement or proof architecture downstream: in each case, we formalize the literal definition alongside a public standard-Lean-axioms counterexample, and prove all downstream results (Propositions 2–5, Theorem 1, and Theorem 2) over the sharp repaired definitions.

1. **Case-commutation rewrite rules for projections and function symbols (`main.tex:450-478`, `arXiv:2603.14933v1`)**:
   - The five rewrite rules listed in the figure at `main.tex:450-463` include case-lifting through function application (`f [u if A else v] ⟶ [f u if A else f v]` and `[f if A else g] u ⟶ [f u if A else g u]`), but omit the corresponding commuting conversions for projections (`π₁([u if A else v]) ⟶ [π₁(u) if A else π₁(v)]`, `π₂([u if A else v]) ⟶ [π₂(u) if A else π₂(v)]`) and first-order function symbols (`f(..., [u if A else v], ...) ⟶ [f(..., u, ...) if A else f(..., v, ...)]`).
   - Under the literal five rules (`StepLiteral`), the closed term `π₁([(c, c) if c ≡ c else (c, c)]) : ι` is a closed normal form that is neither a first-order $\mathcal{L}$-term nor a case distinction, so the normal-form shape clause of Proposition 2 (`main.tex:469-478`) does not hold literally. This is verified by `Papers.arxiv_2603_14933.prop2_literal_counterexample` in `Reduction.lean`.
   - Adding the commuting conversions `fstIte`, `sndIte`, and `funcIte` yields the repaired relation `Step`, for which both strong normalization (`step_terminating`, `propStep_terminating`) and the full closed normal-form classification (`closed_normal_form_shape`) hold in `Normalization.lean`.

2. **Implicational Leibniz equality axiom vs. unconditional substitution rule in $\mathsf{QF}$ (`main.tex:504-521, 1281-1285, 1393, 1636-1638`, `arXiv:2603.14933v1`)**:
   - The system $\mathsf{QF}$ at `main.tex:504-521` introduces equality elimination as an unconditional inference rule (`from A[u/x] and u ≡ v, infer A[v/x]`), whereas the contraction step in §5 (`main.tex:1393`) and the case-split step in §6 (`main.tex:1636, 1638`) reason conditionally under the case guard $W$ (using $W \to (A[[u \text{ if } W \text{ else } v]/x] \leftrightarrow A[u/x])$ and $\neg W \to (A[[u \text{ if } W \text{ else } v]/x] \leftrightarrow A[v/x])$).
   - Because the literal Hilbert-style calculus `QfsLiteral` lacks a deduction theorem for its unconditional substitution rule, conditional case-replacement fails to be derivable in `QfsLiteral`, as does Theorem 1 on regular closed contraction proofs. Both facts are witnessed under standard Lean axioms by `Papers.arxiv_2603_14933.qfs_literal_contraction_counterexample` (`Qfs.lean`) and `Papers.arxiv_2603_14933.qfs_literal_soundness_counterexample` (`Herbrand.lean`), via a non-standard Boolean valuation `nonstandardVal` validating all equations `u ≡ v` and distinguishing relation atoms up to universal term equality.
   - Replacing the unconditional substitution rule with the standard implicational Leibniz axiom schema `(u ≡ v) → (A[u/x] → A[v/x])` yields the repaired calculus `Qfs` (`Qfs.lean`), which strictly extends `QfsLiteral` (`QfsLiteral.toQfs`, deriving `Qfs.substRule`), remains sound for standard first-order structures (`Qfs.sound`), and validates Propositions 3–5, Theorem 1 (`soundness`), and Theorem 2 (`herbrand_theorem`).
