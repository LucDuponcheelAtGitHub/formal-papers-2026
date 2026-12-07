# LFPL: Revisited and Mechanized (`arXiv:2605.12893`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *LFPL: Revisited and Mechanized* by Nathaniel Glover and Jan Hoffmann
(`arXiv:2605.12893`), completed under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero megatheorems.

## Source & Attribution

- **Title**: *LFPL: Revisited and Mechanized*
- **Author(s)**: Nathaniel Glover, Jan Hoffmann
- **Copyright**: Copyright (c) 2026 Nathaniel Glover and Jan Hoffmann
- **Source**: https://arxiv.org/abs/2605.12893 (`arXiv:2605.12893`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Linear Functional Programming Language (LFPL), originally introduced by Martin Hofmann,
characterizes the polynomial-time computable functions via a linear/affine type system augmented
with a resource diamond type `⋄`. This formalization mechanizes all definitions, examples,
lemmas, propositions, and main theorems of `arXiv:2605.12893`:

1. **Minimal LFPL (Section 2)**: De Bruijn syntax with explicit affine context-partition masks,
   diamond-free types (`DiamFree`), typing judgement (`Typing` / `HasType`), set-theoretic
   denotational semantics (`tpSem`, `termSem`), Examples 1–3 (`revAppend`, `reverse`, `append`,
   `lfold`, `lunfold`, `susp`), and contraction (`dup`) on diamond-free types.
2. **Polynomial-Time Completeness (Section 3)**: Bounded `k`-stack interface (`BoundedStackImpl`)
   and correctness (`IsCorrect`, Definitions 5–6), constant/inductive/monomial/weakened/additive/
   polynomial stack constructions (Lemmas 7–12), linear and polynomial iterators (Lemmas 13–14),
   diamond-free value and function completeness (Lemmas 15–16), lossless `(d + 1)`-chunking and
   stack rescaling, bounded-stack simulation of `Cslib.Turing.SingleTapeTM`, general stack-output
   polynomial-time completeness (Theorem 17), and size-restricted polynomial-time completeness
   `L(A) ⊸ L(A)` directly for `Cslib.Turing.SingleTapeTM.PolyTimeComputable` (Theorem 4).
3. **Extended `LFPL⁺`, Operational Semantics, and Polynomial-Time Soundness (Section 4 & Appendices A–B)**:
   Extended syntax with binary trees (`BinTree`, `LFPLPlus`) and semantic embedding of minimal
   `LFPL`, cost-instrumented big-step operational semantics (`Evals`, Example 18), determinism
   (Theorem 19), type preservation (Theorem 20), denotational coherence (Theorem 21), the
   non-size-increasing property (Theorem 22), polynomial cost bounds built on
   `PaperLib.Polynomial.coeffMax` (Definitions 25–26, Example 27), logical relations (`RTerm`,
   `RVal`, `REnv`, Definitions 28–30), the Fundamental Theorem (Theorem 31), general soundness
   (Theorem 24), and concrete polynomial-time soundness for both `LFPL⁺` and minimal `LFPL`
   (Theorem 23).

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `PaperLib.Algebra.Polynomial.CoeffMax` | Shared library | Coefficientwise supremum `coeffMax` and infimum `coeffMin` on `R[X]`, degree bounds, and nonnegative evaluation bounds. |
| `Papers.arxiv_2605_12893.Syntax` | §2.1–2.3 | `SplitBy`/`Split3By`/`Split4By`, minimal `LFPL.Ty`, `DiamFree`, `Term`, `Typing`, `HasType`, `tpSem`, `termSem`, `TypedTerm` combinators. |
| `Papers.arxiv_2605_12893.Examples` | §2.4–2.5 | Examples 1–3 (`revAppend`, `reverse`, `append`, `lfold`, `lunfold`, `susp`, `suspPad`) and contraction `dup`. |
| `Papers.arxiv_2605_12893.BoundedStack` | §3.1–3.2 | `unitListPow`, `mVal`, Definitions 5–6 (`BoundedStackImpl`, `SpecAt`, `IsCorrect`), Lemma 7 (`stack_constant`), Lemma 11 (`stack_additive`). |
| `Papers.arxiv_2605_12893.PolynomialStack` | §3.2 | Lemma 8 (`stack_inductive`), Lemma 9 (`stack_monomial`), Lemma 10 (`stack_weakened`), Lemma 12 (`stack_polynomial`). |
| `Papers.arxiv_2605_12893.Iterators` | §3.3–3.4 | Lemma 13 (`linear_iterator`), Lemma 14 (`polynomial_iterator`), Lemmas 15–16 (`diamFree_complete_val`, `diamFree_complete_fun`), `chunkSplitTyped`, `scaleStack`, `chunkUnpackTyped`. |
| `Papers.arxiv_2605_12893.TapeSim` | §3.4 | Finite-state encoding `finTy`/`finEquivSem`, `normPopUnary`/`normPushUnary`, chunked input loading, `totalStep`, `tmStepLiftTyped`, `polyIter_tmStepLiftTyped_spec`. |
| `Papers.arxiv_2605_12893.Completeness` | §3.1, §3.4 | `simCoreTyped`, `unloadOutputUnary`, Theorem 17 (`completeness_general`, `completeness_general_polyTime`), Theorem 4 (`completeness_concrete`, `completeness_concrete_of_polyTime`), and binary-alphabet witness `completeness_concrete_nonvacuous`. |
| `Papers.arxiv_2605_12893.ExtendedSyntax` | §4 | `BinTree`, `treeIter`, `LFPLPlus.Ty`/`Term`/`Typing`/`tpSem`/`termSem`, and semantic embedding `ofLFPLTyping_sem_eq`. |
| `Papers.arxiv_2605_12893.Operational` | §4.1–4.2, App. A | `Val`, `Env`, `ValTyping`/`EnvTyping`, `CostConfig`, `Evals`, Example 18 (`reverse_evals_example`), Theorems 19–21 (`evals_deterministic`, `evals_preservation`, `evals_coherence`), Theorem 22 (`non_size_increasing`). |
| `Papers.arxiv_2605_12893.Soundness` | §4.2–4.3, App. B | Definitions 25–26 (`termPoly`, `valPoly`, `envPoly`), Example 27 (`reverse_cost_bound_example`), Definitions 28–30 (`RTerm`/`RVal`/`REnv`), Theorem 31 (`fundamental_theorem`), Theorem 24 (`soundness_general`), Theorem 23 (`soundness_concrete`, `lfpl_soundness_concrete`), and `soundness_concrete_nonvacuous`. |

## Main Formalized Results

| Paper Reference (`arXiv:2605.12893`) | Lean Declaration(s) |
| :--- | :--- |
| Example 1 (`sections/lfpl.tex:87-145`) | `Papers.arxiv_2605_12893.LFPL.revAppend_sem`, `reverse_sem` |
| Example 2 (`sections/lfpl.tex:147-161`) | `Papers.arxiv_2605_12893.LFPL.lfold_sem_inl`, `lfold_sem_inr`, `lunfold_sem_nil`, `lunfold_sem_cons` |
| Example 3 (`sections/lfpl.tex:163-176`) | `Papers.arxiv_2605_12893.LFPL.susp_sem` |
| Contraction (§2.5, `sections/lfpl.tex:180-199`) | `Papers.arxiv_2605_12893.LFPL.dup_sem` |
| Theorem 4 (`sections/completeness.tex:13-16`) | `Papers.arxiv_2605_12893.LFPL.completeness_concrete`, `completeness_concrete_of_polyTime` |
| Definitions 5–6 (`sections/completeness.tex:55-94`) | `Papers.arxiv_2605_12893.LFPL.BoundedStackImpl`, `BoundedStackImpl.IsCorrect` |
| Lemma 7 (`sections/completeness.tex:120-128`) | `Papers.arxiv_2605_12893.LFPL.stack_constant` |
| Lemma 8 (`sections/completeness.tex:133-148`) | `Papers.arxiv_2605_12893.LFPL.stack_inductive` |
| Lemma 9 (`sections/completeness.tex:154-157`) | `Papers.arxiv_2605_12893.LFPL.stack_monomial` |
| Lemma 10 (`sections/completeness.tex:161-167`) | `Papers.arxiv_2605_12893.LFPL.stack_weakened` |
| Lemma 11 (`sections/completeness.tex:172-178`) | `Papers.arxiv_2605_12893.LFPL.stack_additive` |
| Lemma 12 (`sections/completeness.tex:180-186`) | `Papers.arxiv_2605_12893.LFPL.stack_polynomial`, `stack_polynomial_of_natDegree_le` |
| Lemma 13 (`sections/completeness.tex:195-208`) | `Papers.arxiv_2605_12893.LFPL.linear_iterator` |
| Lemma 14 (`sections/completeness.tex:210-216`) | `Papers.arxiv_2605_12893.LFPL.polynomial_iterator` |
| Lemmas 15–16 (`sections/completeness.tex:229-235`) | `Papers.arxiv_2605_12893.LFPL.diamFree_complete_val`, `diamFree_complete_fun` |
| Theorem 17 (`sections/completeness.tex:258-266`) | `Papers.arxiv_2605_12893.LFPL.completeness_general`, `completeness_general_polyTime` |
| Example 18 (`sections/soundness.tex:44-46`) | `Papers.arxiv_2605_12893.LFPLPlus.reverse_evals_example` |
| Theorems 19–21 (`sections/soundness.tex:50-62`) | `Papers.arxiv_2605_12893.LFPLPlus.evals_deterministic`, `evals_preservation`, `evals_coherence` |
| Theorem 22 (`sections/soundness.tex:84-90`) | `Papers.arxiv_2605_12893.LFPLPlus.non_size_increasing`, `evals_typed_non_size_increasing` |
| Theorem 23 (`sections/soundness.tex:100-103`) | `Papers.arxiv_2605_12893.LFPLPlus.soundness_concrete`, `lfpl_soundness_concrete` |
| Theorem 24 (`sections/soundness.tex:116-120`) | `Papers.arxiv_2605_12893.LFPLPlus.soundness_general` |
| Example 27 (`sections/soundness.tex:161-165`) | `Papers.arxiv_2605_12893.LFPLPlus.reverse_cost_bound_example` |
| Theorem 31 (`sections/soundness.tex:201-212`, App. B) | `Papers.arxiv_2605_12893.LFPLPlus.fundamental_theorem` |
