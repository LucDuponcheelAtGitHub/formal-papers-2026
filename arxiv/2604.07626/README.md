# Token-Sensitive Enclosure Semantics for Measurement-Bearing Expressions (`arXiv:2604.07626`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, proposition, theorem, and example in David B. Hulak,
Arthur F. Ramos, and Ruy J. G. B. de Queiroz, *Token-Sensitive Enclosure Semantics for
Measurement-Bearing Expressions* (`arXiv:2604.07626`). All results are proved unconditionally
under standard Lean axioms.

## Source & Attribution

- **Title**: *Token-Sensitive Enclosure Semantics for Measurement-Bearing Expressions*
- **Author(s)**: David B. Hulak, Arthur F. Ramos, Ruy J. G. B. de Queiroz
- **Copyright**: Copyright © 2026 David B. Hulak, Arthur F. Ramos, Ruy J. G. B. de Queiroz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.07626 (`arXiv:2604.07626`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2604_07626` and are re-exported by
[`Papers/arxiv_2604_07626.lean`](Papers/arxiv_2604_07626/).

| Module | Contents |
| :--- | :--- |
| [`Semantics.lean`](Papers/arxiv_2604_07626/Semantics.lean) | `Expr`, `TokenEnv`, `TokenConsistent`, `eval`, `enclosure`, `Licensed`, and Section 1.2 example |
| [`RewriteLogic.lean`](Papers/arxiv_2604_07626/RewriteLogic.lean) | `RewritesTo`, `Interchangeable`, `OneWayOnly`, basic laws, exact-target criterion, and Section 3 exact-fragment conservativity (`IsExact`, `exactValue`) |
| [`RewriteFamilies.lean`](Papers/arxiv_2604_07626/RewriteFamilies.lean) | Section 4 same-token vs. distinct-token cancellation, background subtraction, and self-division theorems, plus sharpness results |
| [`BlindComparator.lean`](Papers/arxiv_2604_07626/BlindComparator.lean) | Section 5 `BlindExpr`, `forgetTokens`, `blindEnclosure`, over-approximation soundness, blind-agreement/rewrite-disagreement theorems, classifier insufficiency, and concrete joint witness |

## Correspondence with the Paper

All line numbers refer to `main.tex` (`arXiv:2604.07626`).

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2604_07626.*`) |
| :--- | :--- |
| Section 1.1, Definition "Expressions" (`main.tex:170-185`) | `Expr` |
| Section 1.2, Definition "Token environment" (`main.tex:195-201`) | `TokenEnv` |
| Section 1.2, Definition "Token consistency" (`main.tex:203-215`) | `TokenConsistent` |
| Section 1.2, Evaluation (`main.tex:217-232`) | `eval` |
| Section 1.2, Definition "Warranted enclosure" (`main.tex:234-242`) | `enclosure` |
| Section 1.2, Example "Token identity changes an enclosure" (`main.tex:258-266`) | `example_token_identity_changes_enclosure` |
| Section 2, Definition "Claim-tightening rewrite" (`main.tex:296-313`) | `Licensed`, `RewritesTo` |
| Section 2, Definition "Interchangeability and one-way-only rewrites" (`main.tex:315-327`) | `Interchangeable`, `OneWayOnly` |
| Section 2, Proposition "Basic laws" (`main.tex:334-349`) | `rewritesTo_refl`, `rewritesTo_trans`, `interchangeable_refl`, `interchangeable_symm`, `interchangeable_trans`, `interchangeable_equivalence`, `interchangeable_iff_rewrites_both` |
| Section 2, Proposition "Exact-target criterion" (`main.tex:351-373`) | `rewrites_to_exact_iff_mem`, `interchangeable_exact_iff_singleton` |
| Section 3, Definition "Exact fragment" (`main.tex:380-386`) | `IsExact`, `exactValue`, `eval_eq_exactValue`, `enclosure_of_isExact` |
| Section 3, Theorem "Exact-fragment conservativity" (`main.tex:388-414`) | `rewrites_exact_iff_exactValue_eq`, `interchangeable_exact_iff_exactValue_eq`, `exact_expressions_not_one_way_only` |
| Section 4.1, Theorem "Same-token cancellation" (`main.tex:426-441`) | `same_token_subtraction_interchangeable_exact_zero` |
| Section 4.1, Theorem "Distinct-token cancellation" (`main.tex:443-460`) | `distinct_token_subtraction_one_way_only_to_exact_zero` |
| Section 4.2, Theorem "Shared-background subtraction" (`main.tex:468-486`) | `shared_offset_subtraction_interchangeable_signal` |
| Section 4.2, Theorem "Distinct-background subtraction" (`main.tex:488-507`) | `distinct_background_subtraction_one_way_only_to_signal` |
| Section 4.3, Theorem "Same-token self-division" (`main.tex:513-528`) | `same_token_division_interchangeable_exact_one_positive` |
| Section 4.3, Theorem "Distinct-token self-division" (`main.tex:530-545`) | `distinct_token_division_one_way_only_to_exact_one_positive` |
| Section 5, Definition "Provenance-blind expression" (`main.tex:560-579`) | `BlindExpr`, `forgetTokens` |
| Section 5, Definition "Blind enclosure" (`main.tex:581-599`) | `blindEnclosure`, `enclosure_subset_blindEnclosure` |
| Section 5, Theorem "Blind agreement with rewrite-class disagreement" (`main.tex:601-626`) | `blind_cancellation_patterns_agree_but_rewrite_classes_differ`, `blind_background_patterns_agree_but_rewrite_classes_differ`, `blind_division_patterns_agree_but_rewrite_classes_differ` |
| Section 5, Provenance-blind insufficiency (`main.tex:628-632`) | `no_blind_classifier_for_interchangeability`, `no_blind_enclosure_classifier_for_interchangeability` |

## Formalization Notes

- **Canonical carriers and universe polymorphism:** Closed rational intervals $[\ell, u]$ with
  $\ell \le u$ are represented using Mathlib's `NonemptyInterval ℚ` (`Mathlib.Order.Interval.Basic`).
  Following the paper's remark that tokens are opaque identifiers used only up to equality
  (`main.tex:158-161`) and dimension tags are uninterpreted annotations (`main.tex:187-191`),
  `Expr` and `BlindExpr` are parameterized universe-polymorphically over arbitrary types
  `Token : Type u` and `Dim : Type v` with no `DecidableEq` requirements in public theorem
  signatures.
- **Minimal side conditions on same-token theorems:** Both
  `same_token_subtraction_interchangeable_exact_zero` and
  `same_token_division_interchangeable_exact_one_positive` hold without assuming nondegeneracy
  `I.fst < I.snd` (only `0 < I.fst` is needed for self-division, as also reflected in the paper's
  proof at `main.tex:523`), strictly generalizing the subsection framing.
- **Side-condition sharpness:** `RewriteFamilies.lean` additionally formalizes sharpness results
  for the distinct-token condition in shared-background subtraction (`main.tex:482-484`),
  nondegeneracy in distinct-token cancellation, and positivity in self-division (`main.tex:229-232`).
- **No `native_decide`:** All general theorems and concrete rational interval witnesses (including
  the Section 1.2 `[2, 5]` example and `concrete_witness_all_families`) are proved directly in the
  Lean kernel without `native_decide`.
