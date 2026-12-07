# Cryptographic Certificates of Validity for Trustworthy AI (`arXiv:2606.23768`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical core (Sections 2 and 3) of Murdoch J. Gabbay, *Cryptographic certificates of validity for trustworthy AI* (`arXiv:2606.23768`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Cryptographic certificates of validity for trustworthy AI*
- **Author(s)**: Murdoch J. Gabbay
- **Copyright**: Copyright © 2026 Murdoch J. Gabbay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23768 (`arXiv:2606.23768v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The paper introduces a compact first-order logic with polynomial function symbols interpreted as integer matrices, compiles terms and predicates to rational polynomials in `ℚ[X]` via Lagrange interpolation on `{1, …, ln}`, proves nonnegativity and soundness/completeness of the zero-means-valid semantics, and demonstrates the framework on one-line specifications and a recursive exponentiation certificate `χ_pow`.

Sections 1 and 4–6 of the preprint are conceptual and architectural (relating the mathematical translation to AI agent governance, zk-SNARK back ends, proof-carrying code, and related work) and contain no formal theorems. All definitions, lemmas, theorems, examples, and mathematical remarks in Sections 2 and 3 are formalized in full inside `namespace Papers.arxiv_2606_23768`.

## Module Structure

- `Papers/arxiv_2606_23768.lean`: Root export module re-exporting all submodules.
- `Papers/arxiv_2606_23768/Syntax.lean`: Index sets `[n]`, signatures, mutually inductive syntax of terms and predicates (`Term`, `Pred`), range-check notation, integer matrices (`IntMatrix`), Lagrange polynomial interpolation on `(1, …, ln)` via Mathlib's `Lagrange.interpolate`, polynomial semantics (`evalTerm`, `evalPred`), validity judgements (`ValidAt`, `ValidClosed`), and constancy of closed predicate denotations.
- `Papers/arxiv_2606_23768/Soundness.lean`: Nonnegativity (`evalPred_nonneg`), zero-true / positive-false duality (`not_validAt_iff_pos`), soundness and completeness of all logical connectives (`basic_obs` and individual `*_iff` theorems), and integer range-check characterizations.
- `Papers/arxiv_2606_23768/Examples.lean`: Syntactic truth/falsehood and the one-line examples `χ_m`, `χ_a`, `χ_p`; the inductive exponentiation relation `PowRel` and derivation tree for `2^2 = 4`; partial power matrices (`EncodesPartialPow`); the exponentiation specification `χ_pow` and its soundness (`validClosed_chiPow_imp_encodesPartialPow`); all four valid witness matrices (`xmpl.pow.do`); both counterexample matrices disproving the converse plus the repaired matrix (`xmpl.pow`); binary exponentiation recurrences (`rmrk.pow.mitigate`); and a multi-symbol joint non-vacuity witness (`demoInterp_joint_witness`).

## Correspondence with the Paper

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2606_23768.*`) |
| :--- | :--- |
| Notation 2.1 (`[n]`, `R[X]`) | `rangeSet`, `Polynomial` |
| Notation 2.2 (`nttn.PQ`, `P(Q)`) | `Polynomial.comp` |
| Definition 2.3 (`defn.logical.syntax`), Figure 1 (`fig.syntax`) | `Signature`, `Term`, `Pred` |
| Notation 2.4 (`nttn.abbrv`, `t ≤ C_i ≤ t'`) | `Pred.rangeCheck`, `validClosed_rangeCheck_iff`, `validClosed_rangeCheck_one_len_iff` |
| Notation 2.5 (`nttn.matrix.nttn`) | `IntMatrix`, `IntMatrix.len`, `IntMatrix.row`, `IntMatrix.entries` |
| Definition 2.6 (`defn.interpolation`) | `Interpolates`, `interpolant`, `existsUnique_interpolant`, `existsUnique_interpolant_of_pos` |
| Definition 2.7 (`defn.the.denotation`), Figure 2 (`fig.polynomial.semantics`), Footnote 2 | `Interp`, `evalTerm`, `evalPred`, `ValidAt`, `ValidClosed`, `evalPred_closed_eval_eq`, `validClosed_iff_validAt` |
| Lemma 2.8 (`lemm.geq.0`) | `evalPred_nonneg`, `evalPred_nonneg_int` |
| Theorem 2.9 (`thrm.basic.obs`) | `validAt_eq_iff`, `validAt_and_iff`, `validAt_or_iff`, `validAt_forallMat_iff`, `validAt_ltMat_iff`, `validAt_matLt_iff`, `basic_obs` |
| Example 3.1 (`xmpl.simplest.example.semantics`) | `Pred.truePred`, `Pred.falsePred`, `validClosed_truePred`, `not_validClosed_falsePred`, `chiNeg`, `evalPred_chiNeg`, `validClosed_chiNeg_iff`, `chiAdd`, `evalPred_chiAdd`, `validClosed_chiAdd_iff`, `chiPos`, `evalPred_chiPos`, `validClosed_chiPos_iff` |
| Remark 3.2 (`rmrk.semantic.meaning`), Figure 3 (`fig.zero-true-positive-false`) | `not_validAt_iff_pos`, `not_validClosed_iff_pos` |
| Definition 3.3 (`defn.pow.clauses`), Remark 3.4 (`rmrk.derivation-tree`) | `PowRel`, `powRel_iff`, `powRel_two_two` |
| Definition 3.5 (`defn.matrix.encodes.pow`) | `EncodesPartialPow`, `encodesPartialPow_iff_nonneg`, `encodesPartialPow_zpow` |
| Definition 3.6 (`defn.pow.poly.spec`), Figure 4 (`fig.pow.poly`) | `powIn1`, `powIn2`, `powOut`, `powRec`, `powBC`, `powIS`, `chiPow`, `validClosed_chiPow_iff` |
| Lemma 3.7 (`lemm.pow.poly.spec`) | `validClosed_chiPow_imp_encodesPartialPow` |
| Example 3.8 (`xmpl.pow.do`) | `powMatrix1`–`powMatrix4`, `powMatrix1_valid`–`powMatrix4_valid` |
| Example 3.9 (`xmpl.pow`) | `powFailMatrix1`, `powFailMatrix2`, `powFailMatrix2Repaired`, `powFailMatrix1_encodes_and_not_valid`, `powFailMatrix2_encodes_and_not_valid`, `powFailMatrix2Repaired_valid`, `not_converse_pow_poly_spec` |
| Remark 3.11 (`rmrk.pow.mitigate`) | `powRel_two_mul`, `powRel_two_mul_add_one` |

## Formalization Notes

- **Interpolation degree bound at `ln = 0` (`defn.interpolation`):** Using Mathlib's `WithBot ℕ`-valued `Polynomial.degree`, `existsUnique_interpolant` states uniqueness under `P.degree < ln` for all `ln : ℕ` (including `ln = 0`, where the unique interpolant is `0` of degree `⊥`), and `existsUnique_interpolant_of_pos` states the equivalent `P.degree ≤ ln - 1` form for `1 ≤ ln`.
- **Exponent nonnegativity in `EncodesPartialPow` and Lemma 3.7 (`defn.matrix.encodes.pow`, `lemm.pow.poly.spec`):** Because `C` is an integer matrix in `ℤ^{4 × ln}`, `EncodesPartialPow` explicitly requires that each column exponent `C 1 j` be a nonnegative integer `b : ℕ` with `C 2 j = (C 0 j) ^ b` (matching the natural-number exponent domain of `defn.pow.clauses` and guarding against `Int.toNat` truncation). In the proof of `validClosed_chiPow_imp_encodesPartialPow`, nonnegativity `0 ≤ C 1 j` follows unconditionally from `⊨_ς χ_pow` by examining a column minimizing row 2, which also rules out cycles in the finite pointer graph.
- **Range-check notation (`nttn.abbrv`):** For general rational-valued terms `t₁, t₂`, `validClosed_rangeCheck_iff` captures the exact semantic meaning `(⟦t₁⟧(j) - 1 < C_{i,j}) ∧ (C_{i,j} < ⟦t₂⟧(j) + 1)`; for integer-valued endpoints such as `1` and `len(C)`, `validClosed_rangeCheck_one_len_iff` recovers the exact integer interval `1 ≤ C_{i,j} ≤ len(C)`.
- **Upstream library reuse:** Polynomial arithmetic, composition, evaluation, matrices, and Lagrange interpolation are reused directly from Mathlib (`Mathlib.Algebra.Polynomial.Eval.Defs`, `Mathlib.LinearAlgebra.Lagrange`, `Mathlib.Data.Matrix.Basic`).
