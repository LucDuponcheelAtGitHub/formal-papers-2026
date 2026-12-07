# Auto formalisation of Goedel's Second Incompleteness Theorem in Binary Recursive Arithmetic

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thierry Coquand, *"Auto formalisation of Goedel's Second Incompleteness
Theorem in Binary Recursive Arithmetic"* (`arXiv:2606.01898`).

## Overview

This package formalizes Church–Guard Binary Recursive Arithmetic (BRA) — a quantifier-free Hilbert
calculus built on Church's combinator grammar (`s`, `o`, `u`, `v`, `C`, `R`) with 14 axiom schemes
and 3 inference rules (modus ponens, single-variable instantiation, and natural-number induction)
— together with the entire internal metamathematics required for Guard's proof of Gödel's First
and Second Incompleteness Theorems:

- Cantor pairing, course-of-values recursion via Church's non-standard recursor `R` (the
  nested-`R` iteration combinator and fuel-stability lemmas), and Gödel coding;
- single-variable encoded substitution (`sbt`, `sbf`, `subFun`) and the internal induction lemma
  for numeral-inertness (`sbt_num_inert`);
- Guard's 17-rule proof verifier `thmT` with the validating-decoder invariant, proved both
  internally complete (`thmT_complete`) and sound in the standard model `ℕ` (`thmT_sound`);
- Guard's Theorem 12 (internal representability `thmT_repFun₁` and `thmT_repFun₂` for every
  unary and binary function symbol in Church's grammar);
- the Diagonal Lemma (including mutual derivability of the `subFun` and `sbf` formulations of the
  Gödel sentence), Gödel's First Incompleteness Theorem, Guard's five-step decomposition, and
  Theorem 7.1 (Gödel's Second Incompleteness Theorem for BRA: `Deriv conSchema → Deriv pFalse`
  and `Provable conSchema → Provable pFalse`).

Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Auto formalisation of Goedel's Second Incompleteness Theorem in Binary Recursive Arithmetic*
- **Author(s)**: Thierry Coquand
- **Copyright**: Copyright © 2026 Thierry Coquand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.01898 (`arXiv:2606.01898v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents |
|---|---|
| `Papers/arxiv_2606_01898/Syntax.lean` | Church's `Fun₁`, `Fun₂`, `Term`, `Formula`, substitution, closedness, standard-model `eval`, 17-rule `Deriv`, `Provable`, `bra_sound`, `bra_consistent`. |
| `Papers/arxiv_2606_01898/Calculus.lean` | Propositional & equational Hilbert combinators, Carneiro lift (`impLift`, `impMp`, `impCong₁/L/R`, `impEqTrans`), Predicate-Leibniz (`substF_cong`), `ruleInst2`. |
| `Papers/arxiv_2606_01898/Arithmetic.lean` | Nested-`R` iteration (`iter`) and primitive recursive arithmetic (`add`, `pred`, `sub`, `mul`, `ifZero₁`) with internal equations. |
| `Papers/arxiv_2606_01898/Pairing.lean` | Cantor pairing (`cantorJ`, `pair`, `fst`, `snd`), universal binary lifting (`pairWith`), equality tests, and bounded dispatch (`switch₁`). |
| `Papers/arxiv_2606_01898/CourseOfValues.lean` | History-as-value course-of-values recursion (`covState`, `covLookup`, `cov`) and fuel-stability lemmas (`cov_lookup_add`, `covLookup_eq`). |
| `Papers/arxiv_2606_01898/Coding.lean` | Meta-level Gödel encoding (`encFun₁`, `encFun₂`, `encTerm`, `encFormula`, injectivity), closed code terms, `num` with `numEq`, and recognizers (`isFun`, `isTerm`, `isFormula`). |
| `Papers/arxiv_2606_01898/Subst.lean` | Encoded single-variable substitution (`sbt`, `sbf`, `subFun`), internal numeral-inertness (`sbt_num_inert`), and substitution correctness (`sbt_correct`, `sbf_correct`). |
| `Papers/arxiv_2606_01898/Verifier.lean` | Guard's 17-rule verifier `thmT`, `encDeriv`, per-rule closures (`imp_thmT_at_*`), and internal/standard-model completeness (`thmT_complete`, `eval₁_thmT_encDeriv`). |
| `Papers/arxiv_2606_01898/VerifierSoundness.lean` | Standard-model soundness of `thmT` (`thmT_sound`) and exact range characterization (`eval₁_thmT_range_iff`). |
| `Papers/arxiv_2606_01898/EncodedLogic.lean` | Encoded equality derivation builders inside `thmT` (`encEqRefl*`, `encEqSymm*`, `encEqTrans*`, `encEqCong*`) and compact `codeFun₁Fun`/`codeFun₂Fun`. |
| `Papers/arxiv_2606_01898/Representability.lean` | Guard's Theorem 12 (`repFun₁`, `repFun₂`, `thmT_repFun₁`, `thmT_repFun₂`). |
| `Papers/arxiv_2606_01898/Incompleteness.lean` | Diagonal Lemma, Gödel I, Guard's Steps 1–5b, and Theorem 7.1 (`godelII_deriv`, `godelII`, `conSchema_true`, `not_provable_conSchema`). |
| `Papers/arxiv_2606_01898.lean` | Umbrella module re-exporting all submodules. |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2606_01898`.

| Paper Section / Result (`main.tex`) | Lean Declaration |
|---|---|
| §5.1–5.3: Syntax, 14 axioms & 3 rules (`Deriv`) | `Fun₁`, `Fun₂`, `Term`, `Formula`, `Deriv`, `Provable` |
| §4: Soundness and consistency of BRA | `bra_sound`, `bra_consistent`, `thmT_sound`, `eval₁_thmT_range_iff` |
| §6.3: Nested-`R` iteration combinator | `iter`, `iter_zero`, `iter_succ`, `iter_succ_inner` |
| §6.1–6.4: Course-of-values recursion & fuel stability | `cov`, `covState`, `covLookup`, `cov_lookup_add`, `covLookup_eq` |
| §5.4, §8.1, §8.4: Gödel coding, `numEq`, closedness | `encFormula`, `encFormula_injective`, `codeFormula`, `num`, `numEq`, `closedT_codeFormula` |
| §5.5, §9: Encoded substitution & numeral-inertness | `sbt`, `sbf`, `subFun`, `sbt_num_inert`, `sbf_correct`, `ruleInst2` |
| §5.5, §8.5: Verifier `thmT`, closures & completeness | `thmT`, `encDeriv`, `imp_thmT_at_mp`, `imp_thmT_at_sb`, `thmT_complete` |
| §8.7–8.8: Carneiro lift & Predicate-Leibniz | `impLift`, `impMp`, `impCong₁`, `impCongL`, `impCongR`, `impEqTrans`, `substF_cong` |
| §5.6: Theorem 12 (internal representability) | `repFun₁`, `repFun₂`, `thmT_repFun₁`, `thmT_repFun₂` |
| §5.6, §8.2: Diagonal lemma & the two `G`'s | `diagG_sub`, `diagG_sbf`, `diag_term_eq`, `diag_term_eq_numeral`, `diagG_equiv` |
| §3, §8.2: Gödel's First Incompleteness Theorem | `godelI_deriv`, `godelI`, `godelI_sbf`, `not_provable_diagG_sub`, `diagG_sub_true` |
| §7: Steps 1–5b of Guard's proof | `godelII_step1`, `godelII_step2`, `godelII_step3`, `godelII_step4`, `godelII_step5a`, `godelII_step5b` |
| **Theorem 7.1 (`thm:godelII`, `main.tex:639–656`)** | `conSchema`, `godelII_deriv`, `godelII`, `conSchema_true`, `not_provable_conSchema` |
