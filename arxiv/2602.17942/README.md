# Convergent Gate Elimination and Constructive Circuit Lower Bounds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Marco Carmosino, Ngu Dang, and Tim Jackman, *Convergent Gate Elimination and Constructive Circuit Lower Bounds* (`arXiv:2602.17942`, v2, 2026-02-23). All declarations live in `namespace Papers.arxiv_2602_17942`, exported via [Papers/arxiv_2602_17942.lean](Papers/arxiv_2602_17942/), and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Convergent Gate Elimination and Constructive Circuit Lower Bounds*
- **Author(s)**: Marco Carmosino, Ngu Dang, Tim Jackman
- **Copyright**: Copyright (c) 2026 Marco Carmosino, Ngu Dang, and Tim Jackman
- **Source**: https://arxiv.org/abs/2602.17942 (`arXiv:2602.17942v1`, v2, 2026-02-23)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

The formalization covers all definitions, facts, lemmas, observations, algorithms, and theorems of `arXiv:2602.17942` (Sections 1–5 and Appendices A–C), building directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers:

- **Boolean circuits and parity (`Cslib`)**: `Cslib.Circuits.Circuit`, `Cslib.Circuits.Program`, `Cslib.Circuits.Signature`, `Cslib.Circuits.Boolean.signature`, `Cslib.Circuits.Boolean.interpretation`, `Cslib.Circuits.Boolean.binaryCost`, `Cslib.parity`, `Cslib.parity_update_not`, `Cslib.Circuits.Circuit.essential_le_size`, `Cslib.Circuits.Boolean.exists_computes_parity`.
- **Fan-in, circuit encodings, and multi-tape Turing machine polynomial time (`CslibFrontier`)**: `Cslib.Circuits.Boolean.encCircuit`, `Cslib.Circuits.Boolean.computableInPolyTime_arity_code`, `Turing.MultiTapeTM.ComputableInPolyTime`, `Turing.MultiTapeTM.encBits`, `Cslib.Circuits.Program.fanInAtMost_of_arity_le`.

Note that the literal collapse-free plain-rewriting clauses of Theorem 3.12 (2) and Theorem 3.13 (2) require left-linearity of the underlying term rewriting system; both the counterexample without left-linearity and the sharp repaired statements are proved under standard Lean axioms (see [Formalization Notes](#formalization-notes)).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `DeMorganTRS.lean` | Knuth–Bendix soundness (Theorem 3.5), 25-identity equational theory `E_B` (Definition 3.2), 16-rule convergent De Morgan TRS `R_B` (Definition 3.6, Lemma 3.7), and its 10-rule left-linear fragment `R_B^{lin}`. |
| `XorBasisTRS.lean` | 16-rule convergent TRS for the `{∧, ⊕, ¬, 0, 1}` basis, soundness, binary-cost monotonicity, and normal-form trichotomy. |
| `TermGraph.lean` | Ranked term signatures `SigTerm`, arity preservation, term rewriting `TRS.Step`, Plump hypergraphs and acyclic term graphs `TermGraph`, morphisms (Definition 3.8), `termAt`/`term`, bisimilarity, collapse steps (Definition 3.14), and maximally shared graphs. |
| `TermGraphRewrite.lean` | Plump term-graph rewriting (Definition 3.10), garbage collection `gc`, collapse-TRS `CollapseTRS`, **Plump Corollary 1.7.4** (`plump_collapse_convergent`), **Plump Theorem 1.7.12** (`plump_plain_convergent_of_leftLinear`), and termination + normal-form bisimilarity for arbitrary convergent TRSs. |
| `XorTermGraph.lean` | Term-graph simplification system `S` for `{∧, ⊕, ¬, 0, 1}` and convergence up to isomorphism (`xor_system_S_convergent_up_to_iso`). |
| `DeMorganTermGraph.lean` | De Morgan term-graph simplification systems `S` and `S'`, circuit-to-term-graph embedding (`circuitToTermGraph`), convergence of `S` up to isomorphism (`system_S_convergent_up_to_iso`), convergence of left-linear `S'` up to bisimilarity (`plain_rewriting_RBLin_convergent_up_to_bisim`), and the 5-vertex counterexample refuting confluence up to bisimilarity of non-left-linear plain `R_B` (`plain_rewriting_RB_not_confluent_up_to_bisim`, `plump_plain_confluent_false_without_leftLinear`). |
| `NormDAG.lean` | Normalized constant-free De Morgan circuit DAGs (`NormDAG`), smart binary gate construction (`smartBin`), and compilation from `Cslib.Circuits.Circuit` (`compileCircuitToNormDAG`). |
| `NormDAGRestrict.lean` | Dead-gate garbage collection (`gcNormDAG`), input restriction (`restrictNormDAG`), semantic preservation (`restrictNormDAG_spec`), and the 3-gate-elimination theorem (`restrictNormDAG_three_gate_elimination`). |
| `BasesAndEquivalence.lean` | Boolean bases `U_2`, `B_2`, De Morgan, and `{∧, ⊕, ¬, 0, 1}` (Tables 1–4), `u2ToDeMorgan`, simultaneous size-and-depth equivalence between `U_2` and De Morgan (`u2_demorgan_size_depth_iff`), and sharpness on `f(x) = ¬x` (`negInput_u2_demorgan_gap`). |
| `XorBasisEquivalence.lean` | Translation `b2ToXorBasis` and simultaneous size-and-depth equivalence between `B_2` and `{∧, ⊕, ¬, 0, 1}` (`b2_xorBasis_size_depth_iff`). |
| `U2B2Rewriting.lean` | Direct `U_2` and `B_2` circuit DAGs, fanout, simplification rules (`U2Step`, `B2Step`), DAG isomorphism, and bisimilarity. |
| `U2B2NonConfluence.lean` | Soundness and termination of `U2Step` and `B2Step`, essential-variable lower bounds, optimality of the Figure 2 / XOR pre-restriction circuits, necessity of both negation-push directions (`u2_both_push_directions_necessary`), and non-confluence of `U_2` and `B_2` simplification (`u2_simplification_not_confluent`, `b2_simplification_not_confluent`). |
| `ParityRefuter.lean` | Parity downward self-reducibility and non-degeneracy (Section 5), Schnorr's `3(n - 1)` De Morgan and `U_2` parity lower bounds (Theorem 5.2) with matching upper-bound tightness, and the constructive refuter `refuteParity` (Algorithm 2). |
| `ParityRefuterRaw.lean` | Erasure of `NormDAG` and Algorithm 2 to raw list/Boolean/binary-`ℕ` operations (`rawRefuteParity`), exact simulation (`rawRefuteParity_eq_refuteParity`), and size/index invariants. |
| `ParityRefuterPolyTime.lean` | Multi-tape Turing machine polynomial-time certification of `refuteParity` (`computableInPolyTime_refuteParity`) and **Theorem 5.3** (`xor_constructive_lower_bound_polyTime`). |

## Source-to-Lean Result Mapping

| Source Item (`arXiv:2602.17942`) | Lean Declaration(s) in `Papers.arxiv_2602_17942` |
| :--- | :--- |
| Definition 3.1: terminating / confluent / convergent (`03-DeMorgan-Simp.tex:6-12`) | `Relation.Terminating`, `Relation.Confluent`, `Relation.Convergent`, `terminating_of_nat_measure` |
| Definition 3.2: identities `E_B` (`03-DeMorgan-Simp.tex:37-48`) | `DeMorganFormula.EBRootEq`, `DeMorganFormula.EBStep`, `DeMorganFormula.eqvGen_rbStep_eq_ebStep` |
| Definitions 3.3–3.4: De Morgan formulas & TRS (`03-DeMorgan-Simp.tex:57-75`) | `DeMorganFormula`, `SigTerm`, `TRS`, `TRS.Step` |
| Theorem 3.5: Knuth–Bendix (`03-DeMorgan-Simp.tex:79-82`) | `knuthBendix_soundness` |
| Definition 3.6: TRS `R_B` & Appendix A rules (`03-DeMorgan-Simp.tex:86-95`, `a-rules.tex`) | `DeMorganFormula.RBRootStep`, `DeMorganFormula.RBStep`, `rbTRS`, `XorFormula.RXorRootStep`, `rxorTRS` |
| Lemma 3.7: convergence of `R_B` (`03-DeMorgan-Simp.tex:98-101`) | `DeMorganFormula.rbStep_convergent`, `XorFormula.rxorStep_convergent`, `DeMorganFormula.rbLinStep_convergent` |
| Definitions 3.8–3.11 & 3.14–3.15: morphisms, term representation, TGRS, bisimilarity, collapse, pattern & redex (`03-DeMorgan-Simp.tex:119-204`) | `Hypergraph`, `TermGraph`, `TermGraph.Morphism`, `TermGraph.Iso`, `TermGraph.termAt`, `TermGraph.term`, `TermGraph.Bisimilar`, `TermGraph.CollapseStep`, `TermGraph.MatchesAt`, `TermGraph.ProperStep`, `TermGraph.CollapseTRS` |
| Theorem 3.12 (1) — Plump Cor. 1.7.4 (`03-DeMorgan-Simp.tex:163-170`) | `TermGraph.plump_collapse_convergent`, `TermGraph.plump_collapse_convergent_wellArity` |
| Theorem 3.12 (2) — Plump Thm. 1.7.12 (`03-DeMorgan-Simp.tex:163-170`) | `TermGraph.plump_plain_convergent_of_leftLinear`, `TermGraph.plump_plain_convergent_of_leftLinear_wellArity`, `TermGraph.plump_plain_terminating_and_normal_bisim` (and counterexample `plump_plain_confluent_false_without_leftLinear` without left-linearity) |
| Theorem 3.13 (1) & (2) & Algorithm 1 (`03-DeMorgan-Simp.tex:178-185,242-263`) | `system_S_convergent_up_to_iso`, `xor_system_S_convergent_up_to_iso`, `plain_rewriting_RBLin_convergent_up_to_bisim`, `plain_rewriting_RB_terminating_and_normal_bisim` (and counterexample `plain_rewriting_RB_not_confluent_up_to_bisim`) |
| Observation 4.1 & Figure 2 (`04-U2-B2-Simp.tex:22-49`) | `u2_simplification_not_confluent`, `b2_simplification_not_confluent`, `cdjFig2Pre_optimal`, `cdjFig2_normalForms_optimal`, `cdjXorPre_optimal`, `cdjXor_normalForms_optimal`, `u2_both_push_directions_necessary` |
| Section 5: definition of `XOR_n` (`05-XOR-lower-bounds.tex:14-16`) | `Cslib.parity`, `parity_eq_sum_mod_two` |
| Section 5: downward self-reducibility of `(¬)XOR` (`05-XOR-lower-bounds.tex:19-22`) | `parity_insertBit` |
| Section 5: non-degeneracy of subfunctions of `(¬)XOR` (`05-XOR-lower-bounds.tex:24-27`) | `parity_flipBit` |
| Theorem 5.2 & Appendix C (`05-XOR-lower-bounds.tex:31-33`, `c-schnorr-revisted.tex`) | `restrictNormDAG_three_gate_elimination`, `schnorr_demorgan_parity_lower_bound`, `schnorr_u2_parity_lower_bound`, `schnorr_demorgan_parity_tight_iff`, `schnorr_u2_parity_tight_iff` |
| Theorem 5.3 & Algorithm 2 (`05-XOR-lower-bounds.tex:44-100`) | `refuteParity`, `refuteParity_spec`, `computableInPolyTime_refuteParity`, `xor_constructive_lower_bound_polyTime`, `xor_constructive_lower_bound_polyTime_of_size_lt` |
| Lemma B.1 (`b-equivalence-of-demorgan-u2.tex:6-73`) | `u2_demorgan_size_depth_iff`, `b2_xorBasis_size_depth_iff`, `negInput_u2_demorgan_gap` |

## Formalization Notes

### Left-linearity hypothesis in collapse-free term-graph confluence (Theorem 3.12 (2) and Theorem 3.13 (2))

In `arXiv:2602.17942`, Theorem 3.12 (2) (`03-DeMorgan-Simp.tex:163-170`) cites Plump's Theorem 1.7.12 as asserting that for every convergent term rewriting system `R`, plain (collapse-free) term-graph rewriting `→_R` is convergent up to bisimilarity, and Theorem 3.13 (2) (`03-DeMorgan-Simp.tex:178-185`) applies this to the non-left-linear 16-rule system `R_B` (which includes the non-left-linear idempotence and complement rules `g ∧ g → g`, `g ∨ g → g`, `g ∧ ¬g → ¬1`, `g ∨ ¬g → 1`).

In Plump (1999), Theorem 1.7.12 additionally requires `R` to be **left-linear**, because without collapse rules two distinct shared nodes representing equal terms cannot be unified before applying a non-left-linear redex. Without left-linearity, plain term-graph rewriting over `R_B` is not confluent up to bisimilarity:

- **Counterexample (under standard Lean axioms):** `Papers.arxiv_2602_17942.plain_rewriting_RB_not_confluent_up_to_bisim` and `Papers.arxiv_2602_17942.plump_plain_confluent_false_without_leftLinear` (in `DeMorganTermGraph.lean`) construct a 5-vertex fully collapsed De Morgan term graph `counterexG0` representing `(¬x₀) ∧ (¬¬¬x₀)`. It reduces in 2 plain `R_B` steps (eliminating the outer double negation `¬¬(¬x₀) → ¬x₀` so both `∧`-arguments share the same `¬x₀` vertex, then applying idempotence `g ∧ g → g`) to the normal form `counterexH1` representing `¬x₀`, and in 1 plain `R_B` step (eliminating the inner double negation `¬¬x₀ → x₀`) to `counterexH2` representing `(¬x₀) ∧ (¬x₀)` with two distinct `¬x₀` vertices. Because `counterexH2` has distinct `¬x₀` argument vertices, the non-left-linear idempotence rule `g ∧ g → g` cannot match without collapse; thus `counterexH2` is a plain `R_B` normal form that is not bisimilar to `counterexH1`.
- **Sharp repairs (proved in full):**
  1. With collapse enabled (`S`, Plump Corollary 1.7.4), convergence up to isomorphism holds for arbitrary convergent TRSs without left-linearity (`Papers.arxiv_2602_17942.TermGraph.plump_collapse_convergent`, `Papers.arxiv_2602_17942.system_S_convergent_up_to_iso`, and `Papers.arxiv_2602_17942.xor_system_S_convergent_up_to_iso`).
  2. For left-linear convergent TRSs (Plump Theorem 1.7.12), collapse-free plain rewriting is convergent up to bisimilarity (`Papers.arxiv_2602_17942.TermGraph.plump_plain_convergent_of_leftLinear`, instantiated on the 10-rule left-linear fragment `R_B^{lin}` in `Papers.arxiv_2602_17942.plain_rewriting_RBLin_convergent_up_to_bisim`).
  3. For arbitrary convergent TRSs (including full `R_B`), collapse-free plain rewriting remains terminating and satisfies uniqueness of normal forms up to bisimilarity on graphs whose normal forms contain no uncollapsed non-left-linear redexes (`Papers.arxiv_2602_17942.TermGraph.plump_plain_terminating_and_normal_bisim`, `Papers.arxiv_2602_17942.plain_rewriting_RB_terminating_and_normal_bisim`). All downstream results in Section 5 and Appendix C (Schnorr's lower bound and the polynomial-time parity refuter) rely only on soundness, termination, and the concrete DAG normalization/restriction steps, and hold unconditionally.
