# Tao's Equational Proof Challenge Accepted (Technical Report)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Tao's Equational Proof Challenge Accepted (Technical Report)*
- **Author(s)**: Lydia Kondylidou, Jasmin Blanchette, and Marijn J. H. Heule
- **Source**: https://arxiv.org/abs/2605.21200
- **Source Paper License**: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/)
- **Copyright**: Copyright © 2026 Lydia Kondylidou, Jasmin Blanchette, and Marijn J. H. Heule (retained under CC-BY-4.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

Lean 4 (`v4.36.0`) formalization of Lydia Kondylidou, Jasmin Blanchette, and Marijn J. H. Heule,
*Tao's Equational Proof Challenge Accepted (Technical Report)* (`arXiv:2605.21200v1`).

All theorems and formal step-count certificates are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source, Attribution & Licensing

- **Title**: *Tao's Equational Proof Challenge Accepted (Technical Report)*
- **Author(s)**: Lydia Kondylidou, Jasmin Blanchette, Marijn J. H. Heule
- **Copyright**: Copyright © 2026 Lydia Kondylidou, Jasmin Blanchette, Marijn J. H. Heule (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21200 (`arXiv:2605.21200v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0) — governs the Lean 4 formalization code and documentation in this package (`Papers/arxiv_2605_21200/`), alongside the CC BY 4.0 attribution for the adapted source paper.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`Papers/arxiv_2605_21200/README.md`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
all mathematical content of `arXiv:2605.21200v1` (`main.tex`, Sections 1–7, plus Kinyon's
strengthening cited in Section 8):

- **Unit-equality first-order logic, superposition, and Twee chains (Sections 1–2):**
  soundness of equality resolution, single-hole superposition, parallel superposition, linear
  refutational superposition proofs, and Twee structured equational chain proofs, together with
  Examples 1–4.
- **Conversion from refutations to direct proofs (Section 3):**
  Skolem-constant quantifier semantics via `FirstOrder.Language.Term.constantsToVars`,
  contrapositive redirection of disequation inferences, conversion of refutational superposition
  spines into direct proofs with exact 1-step length reduction, the Section 3 contrapositive
  display inference, and Example 5.
- **Lemma problem variants, dependency DAGs, and three-segment combination (Sections 4–5):**
  big-step / small-step / abstracted problem variants, soundness of abstracted-lemma replacement,
  finite acyclic dependency DAGs, soundness via well-founded induction, unreferenced-lemma
  pruning, α-equivalence merging, three-segment proof concatenation, Segment-2 exclusion when
  Segment 3 does not depend on the arrival lemma, shortest-proof selection, and Example 7.
- **Concrete magma equational theorems and non-vacuity witnesses (Sections 4–8):**
  Tao's Equational Proof Challenge `650 ==> 448` (all nine lemmas and the 20-step proof, plus
  Kinyon's stronger consequence `∀ x y, x = x ◇ y`), `947 ==> 3897` (10-step proof), Example 8
  (5-step proof), Example 6 (lemmas, abstractions, conjecture, and subsingleton collapse), and
  explicit non-degenerate magma model witnesses.
- **Formal step-count certificates in `magmaLanguage` (Sections 5–7):**
  kernel-verified `ThreeSegmentProof` and `MixedProof` certificates establishing exact step counts
  of `20` (`7` Vampire + `13` Twee) for `650 ==> 448`, `10` (`3` Vampire + `7` Twee) for
  `947 ==> 3897`, and `5` (`1` Vampire + `4` Twee) for Example 8.

The empirical benchmark statistics over 1431 Equational Theories Project files (Section 7, Table 1)
and Krympa's Rust/OCaml/Python software implementation are experimental and engineering artifacts
outside formal mathematical theorem scope.

## Upstream Carriers Reused

- **Mathlib:** `FirstOrder.Language`, `FirstOrder.Language.Term`, `FirstOrder.Language.Structure`,
  `FirstOrder.Language.Term.realize`, `FirstOrder.Language.Term.subst`,
  `FirstOrder.Language.Term.constantsToVars`, `FirstOrder.Language.withConstants`, `Digraph`,
  `Mul`, `Finite.wellFounded_of_trans_of_irrefl`.
- **Cslib:** `Cslib.HasAlphaEquiv`, `Relation.Acyclic`, `Relation.RelatesInSteps`.

## Module Overview

All declarations live in `namespace Papers.arxiv_2605_21200` and are re-exported by
`Papers.arxiv_2605_21200` (`Papers/arxiv_2605_21200.lean`):

| Module | Contents | Paper Sections |
| :--- | :--- | :--- |
| `Papers.arxiv_2605_21200.Defs` | `UnitEq`, `UnitClause`, `TermContext`, `ParallelContext`, `IsUnifier`, `IsMGU`, `UnitEq.IsAlphaEquiv`, `UnitEq.IsAbstraction`, `magmaLanguage`, `magmaStructure` | Sections 1–5 |
| `Papers.arxiv_2605_21200.Superposition` | `equalityResolution_sound`, `superposition_sound`, `parallelSuperposition_sound`, `SupProof`, `TweeChain`, `TweeProof`, `SkolemPosRealize`, `contrapositive_superposition_sound`, `toDirectProof_sound`, `toDirectProof_length`, Examples 1–5 | Sections 2–3 |
| `Papers.arxiv_2605_21200.Minimization` | `ProblemVariant`, `LemmaProofStep`, `smallStep_replace_abstraction_sound`, `LemmaDAG`, `LemmaDAG.sound`, `LemmaDAG.prunedSteps_le_totalSteps`, `LemmaDAG.alphaMerge_sound`, `MixedProof`, `ThreeSegmentProof`, `exists_shortest_valid_proof`, Example 7 | Sections 4–5 |
| `Papers.arxiv_2605_21200.MagmaTheorems` | `tao_lemma1`–`tao_lemma9`, `equation650_implies_equation448`, `equation650_implies_leftProjection`, `eq947_lemma1`–`eq947_lemma3`, `equation947_implies_equation3897`, `example8_lemma1`–`example8_theorem`, `example6_lemma1`–`example6_conjecture`, `example6_subsingleton`, non-vacuity witnesses | Sections 4–8 |
| `Papers.arxiv_2605_21200.Certificates` | `taoChallenge_threeSegmentProof` (20 steps), `eq947_mixedProof` (10 steps), `example8_threeSegmentProof` (5 steps) | Sections 5–7 |

## Source-to-Lean Correspondence

- **Section 2.1 (`main.tex:222-320`):** `equalityResolution_sound`, `superposition_sound`,
  `parallelSuperposition_sound`, `SupProof.sound`, `SupProof.not_satisfiable`,
  `example1_selfSuperposition`, `example1_semantic`, `example2_parallelSuperposition`,
  `example3_refutationSpine_valid`, `example3_refutationSpine_length`.
- **Section 2.2 (`main.tex:322-377`):** `eqRewriteStep_sound`, `tweeChain_sound`,
  `TweeProof.sound`, `example4_tweeProof_valid`, `example4_tweeProof_length`.
- **Section 3 (`main.tex:379-440`):** `not_skolemNegRealize_iff`,
  `contrapositive_superposition_sound`, `contrapositive_parallelSuperposition_sound`,
  `toDirectProof_valid`, `toDirectProof_sound`, `toDirectProof_length`,
  `sec3_contrapositive_example`, `example5_directProof_valid`, `example5_directProof_length`.
- **Section 4 (`main.tex:442-535`):** `ProblemVariant`, `UnitEq.IsAbstraction.realize`,
  `smallStep_replace_abstraction_sound`, `example6_lemma1`, `example6_subsingleton`,
  `example6_lemma2`, `example6_abstracted_lemma1`, `example6_abstracted_lemma2`,
  `example6_conjecture`, `example6_nonvacuity`.
- **Section 5 (`main.tex:538-800`):** `LemmaDAG.sound`, `LemmaDAG.prunedSteps_le_totalSteps`,
  `LemmaDAG.prunedSteps_lt_totalSteps`, `LemmaDAG.pruneTo_valid`, `LemmaDAG.alphaMerge_sound`,
  `ThreeSegmentProof.concat_sound`, `ThreeSegmentProof.pruneSeg2_sound`,
  `ThreeSegmentProof.pruneSeg2_length_le`, `exists_shortest_valid_proof`,
  `example7_baseline_acyclic`, `example7_pruned_shorter`, `example8_lemma1`, `example8_lemma2`,
  `example8_theorem`, `example8_nonvacuity`, `example8_threeSegmentProof_valid`,
  `example8_threeSegmentProof_length`, `example8_certificate_implies_conjecture`.
- **Section 6 (`main.tex:829-1044`):** `tao_lemma1`–`tao_lemma9`,
  `equation650_implies_equation448`, `equation448_of_equation650`, `equation650_nonvacuity`,
  `taoChallenge_threeSegmentProof_valid`, `taoChallenge_threeSegmentProof_length`,
  `taoChallenge_certificate_implies_equation448`.
- **Section 7 (`main.tex:1144-1193`):** `eq947_lemma1`–`eq947_lemma3`,
  `equation947_implies_equation3897`, `equation3897_of_equation947`, `equation947_nonvacuity`,
  `eq947_mixedProof_valid`, `eq947_mixedProof_length`,
  `eq947_certificate_implies_equation3897`.
- **Section 8 (`main.tex:1199-1202`):** `equation650_implies_leftProjection`.
