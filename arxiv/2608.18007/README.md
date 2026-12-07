# A Denotational Semantics for Synchronized Regular Expressions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lukas Grätz, *"A Denotational Semantics for Synchronized Regular
Expressions (extended version)"* (`arXiv:2608.18007`). Every compiled definition, lemma,
proposition, theorem, corollary, and worked example in `main.tex`
is formalized in Lean 4 under standard Lean axioms.

## Source & Attribution

- **Title**: *A Denotational Semantics for Synchronized Regular Expressions (extended version)*
- **Author(s)**: Lukas Grätz
- **Copyright**: Copyright © 2026 Lukas Grätz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18007 (`arXiv:2608.18007v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

All definitions and theorems live in `namespace Papers.arxiv_2608_18007` and are re-exported
through `Papers/arxiv_2608_18007.lean`. The formalization builds directly on canonical upstream
carriers and results from `Mathlib` and `CslibFrontier`:

- `Mathlib.Computability.RegularExpressions` (`RegularExpression`, `RegularExpression.matches'`)
  and `Mathlib.Computability.Language` (`Language`) for regular expressions and formal languages.
- `CslibFrontier.Computability.PostCorrespondence.{Basic,Undecidable}` for the Post
  Correspondence Problem (`PCP.solvable`) and its undecidability in Theorem `thm:undec`.
- `CslibFrontier.Computability.Complexity.{Classes.NP,Classes.NP.Witness,CookLevin.Completeness,Problems.SAT,Reduction}`
  and multi-tape polynomial-time combinators for `NP`, `NP`-hardness via `SAT`, and
  `NP`-completeness in `lem:NPhard`, `lem:inNP`, and `thm:recognize`.
- `CslibFrontier.Computability.Complexity.{Classes.Space,Classes.Space.Closure,Classes.Alternation.Game,Classes.Alternation.TQBF}`
  for `PSPACE` via alternating polynomial-time game characterization (`AP = PSPACE`) and closure
  under complement in Theorem `lemma:inPSPACE`.

## Module Overview

- `Defs.lean`: Syntax (`Choice`, `PureSRegex`, `FullSRegex`), concretizations (`Concretization`),
  graph predicates (`Edge`, `IsAcyclic`, `IsInjective`, `IsFull`), unique parent (`parent`),
  semantics (`evalPure`, `evalFull`, `lang`), and synchronized language predicates.
- `Concretizations.lean`: Worked examples (`ex:emptyundef`, `ex:alt_star`, `{a^n b^n c^n}`),
  acyclic/full/injective transformations (`lem:acyc`, `lem:injfull`), regular-expression adequacy
  (`prop:adequacy`), and Corollary `ex:starstar`.
- `PartialConcretizations.lean`: Partial concretizations (`PartialConcretization`), Example
  `ex:bigconc`, and polynomial-size partial-concretization bounds (`thm:pconcPoly`,
  `thm:pconcPolyFull`).
- `Pumping.lean` & `PumpingApplications.lean`: Pumping lemma for pure synchronized languages
  (`thm:pumping`) with sharp repaired bounds, counterexample to the literal multiplicity phrasing,
  non-pure-synchronizability of `{a^{n^2}}` and `{(a b^m)^n}` (`lem:pumproof1`, `lem:pumproof2`),
  and full-sregex realizations of both languages.
- `FullStarClosure.lean` & `Closure.lean`: Closure of pure and full synchronized languages under
  union, concatenation, and Kleene star, and non-closure of pure synchronized languages under
  intersection and complement.
- `Undecidability.lean`: Undecidability of intersection non-emptiness and emptiness for pure and
  full sregexes via many-one reduction from the Post Correspondence Problem (`thm:undec`).
- `ComplexityNPHard.lean`, `ComplexityVerifier.lean`, `ComplexitySoundness.lean`,
  `Complexity.lean`: NP-hardness, polynomial-time certificate verification, membership in NP, and
  NP-completeness of the pure and full word problems (`lem:NPhard`, `lem:inNP`, `thm:recognize`).
- `PSPACENFA.lean`, `PSPACEPartialEval.lean`, `PSPACESavitch.lean`, `PSPACESemantics.lean`,
  `PSPACEPolyTimeMatch.lean`, `PSPACEPolyTime.lean`, `PSPACE.lean`: Thompson NFA construction,
  partial evaluation, Savitch reachability gluing, alternating game verifier, and PSPACE
  membership of pure-sregex/regex intersection non-emptiness and emptiness (`lemma:inPSPACE`).
- `BackrefDefs.lean`, `Backreferences.lean`, `BackrefExamples.lean`: Regexes with backreferences
  under both iteration-reset and persistent-memory semantics, translation to full and pure
  sregexes under iteration-reset semantics (`thm:REGEX`), and all four Section 7.1 examples.
- `BackrefPersistentInvariants.lean`, `BackrefPersistentSwap.lean`,
  `BackrefPersistentDisproof.lean`: Separation of iteration-reset vs. persistent-memory semantics
  and full disproof of `thm:REGEX` under persistent-memory semantics.

## Theorem Inventory

All declarations below reside in `namespace Papers.arxiv_2608_18007`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Def. `def:symindex` (`main.tex:312`) | `PureSRegex` |
| Def. `def:concdef` (`main.tex:329`) | `Choice`, `Concretization` |
| Def. `def:conc` (`main.tex:341`) | `Concretization.evalPure`, `Concretization.evalPureInit` |
| Ex. `ex:emptyundef` (`main.tex:363`) | `example_emptyundef` |
| Ex. `ex:alt_star` (`main.tex:372`) | `example_alt_star` |
| Def. `def:inj` (`main.tex:388`) | `Concretization.Edge`, `Concretization.IsAcyclic`, `Concretization.IsInjective`, `Concretization.IsFull` |
| Lem. `lem:acyc` (`main.tex:400`) | `exists_acyclic_concretization` |
| Lem. `lem:injfull` (`main.tex:422`) | `exists_acyclic_injective_full_concretization` |
| Def. Pure synchronized languages (`main.tex:440`) | `PureSRegex.lang`, `IsPureSynchronized` |
| Thm. `prop:adequacy` (`main.tex:450`) | `lang_eq_matches'_of_nodup_labels`, `exists_pureSRegex_of_regularExpression` |
| Ex. `{a^n b^n c^n}` (`main.tex:501`) | `example_anbncn` |
| Cor. `ex:starstar` (`main.tex:507`) | `corollary_starstar` |
| Thm. `thm:pumping` (`main.tex:513`) | `pumping_lemma_pure`, `pumping_lemma_pure_sharp_succ`, `pumping_lemma_pure_sharp_no_prefix` |
| Prop. `lem:pumproof1` (`main.tex:553`) | `not_isPureSynchronized_squares`, `isFullSynchronized_squares` |
| Prop. `lem:pumproof2` (`main.tex:560`) | `not_isPureSynchronized_ab_pow`, `isFullSynchronized_ab_pow` |
| Def. Partial concretization (`main.tex:573`) | `PartialConcretization`, `PartialConcretization.evalPure`, `PartialConcretization.evalFull` |
| Ex. `ex:bigconc` (`main.tex:588`) | `example_bigconc` |
| Thm. `thm:pconcPoly` (`main.tex:602`) | `exists_partialConcretization_pure_size_le` |
| Def. `def:itergroups` (`main.tex:652`) | `FullSRegex`, `FullSRegex.ofPure` |
| Def. `def:concgroup` (`main.tex:670`) | `Concretization.parent`, `Concretization.evalFull`, `FullSRegex.lang`, `IsFullSynchronized` |
| Prop. Well-definedness of `def:concgroup` (`main.tex:689`) | `Concretization.existsUnique_parent`, `Concretization.evalFull_proof_irrel` |
| Thm. `thm:pconcPolyFull` (`main.tex:699`) | `exists_partialConcretization_full_size_le`, `exists_partialConcretization_full_sharp` |
| Lem. `lem:NPhard` (`main.tex:728`) | `pureWordProblem_npHard`, `fullWordProblem_npHard` |
| Lem. `lem:inNP` (`main.tex:748`) | `pureWordProblem_mem_NP`, `fullWordProblem_mem_NP` |
| Thm. `thm:recognize` (`main.tex:756`) | `pureWordProblem_npComplete`, `fullWordProblem_npComplete` |
| Prop. Closure under union (`main.tex:769`) | `isPureSynchronized_union`, `isFullSynchronized_union` |
| Prop. Closure under concatenation (`main.tex:777`) | `isPureSynchronized_mul`, `isFullSynchronized_mul` |
| Prop. Closure under Kleene star (`main.tex:791`) | `isPureSynchronized_kstar`, `isFullSynchronized_kstar` |
| Prop. Non-closure under intersection (`main.tex:803`) | `not_closed_inter_pureSynchronized` |
| Cor. Non-closure under complement (`main.tex:814`) | `not_closed_compl_pureSynchronized` |
| Thm. `thm:undec` (`main.tex:820`) | `not_computablePred_pure_inter_nonempty`, `not_computablePred_pure_inter_empty`, `not_computablePred_full_inter_nonempty`, `not_computablePred_full_inter_empty` |
| Thm. `lemma:inPSPACE` (`main.tex:830`, `main.tex:977`) | `pureRegInterNonempty_mem_PSPACE`, `pureRegInterEmpty_mem_PSPACE` |
| Thm. `thm:REGEX` (`main.tex:876`) | `backrefRegex_to_fullSRegex`, `backrefRegex_to_pureSRegex` (see Formalization Notes) |
| Ex. 1 (`main.tex:894`) | `example_backref_1` |
| Ex. 2 (`main.tex:899`) | `example_backref_2` |
| Ex. 3 (`main.tex:909`) | `example_backref_3` |
| Ex. 4 (`main.tex:916`) | `example_backref_4` |

## Formalization Notes

During formalization of `arXiv:2608.18007` (`main.tex`), four
statement-level nuances were identified, clarified, and documented with machine-checked witnesses
under standard Lean axioms:

1. **Constants in Theorem `thm:pumping` (`main.tex:520-521`)**:
   The final sentence of Theorem `thm:pumping` states that for a pure sregex `s` with each label
   occurring at most `q` times, one may take `q` and `p = |s|` directly in all three pumping
   conditions, including `|x₀| + |y₁ ⋯ y_q| ≤ p`. For
   `s = a^{*_1} (b c^{*_2} d c^{*_2})^{*_1}` (`pumpingCounterexampleRegex`, where each label occurs
   at most `q = 2` times: `Papers.arxiv_2608_18007.pumpingCounterexampleRegex_maxLabelCount`),
   for **every** `p : ℕ` (including `p = |s|`) there exists `w ∈ L(s)` with `|w| > p` admitting no
   `q = 2` decomposition `w = x₀ y₁ x₁ y₂ x₂` satisfying all three conditions simultaneously
   (`Papers.arxiv_2608_18007.pumping_literal_multiplicity_counterexample` in
   `PumpingApplications.lean`). The sharp repaired quantitative bounds are both proved in
   `Pumping.lean`: `Papers.arxiv_2608_18007.pumping_lemma_pure_sharp_succ` establishes all three
   conditions (including `|x₀| + |y₁ ⋯ y_q| ≤ p`) with `p = s.size` and `q = s.maxLabelCount + 1`,
   while `Papers.arxiv_2608_18007.pumping_lemma_pure_sharp_no_prefix` establishes
   `1 ≤ |y₁ ⋯ y_q| ≤ s.size` and pumping for all `k` with `q = s.maxLabelCount` (without `|x₀|`
   in condition 2). This immediately implies the existentially quantified Pumping Lemma
   `Papers.arxiv_2608_18007.pumping_lemma_pure` (`main.tex:513-519`) and all downstream
   non-pure-synchronizability results (`lem:pumproof1`, `lem:pumproof2`, and Section 6
   intersection/complement non-closure) unconditionally.

2. **Label reuse in the remark at `main.tex:664`**:
   In Section 4 (`main.tex:664`), the prose writes that `(a b^{*_1})_\uparrow^{*_1}` is equivalent
   to `(a (b^{*_1})_\uparrow)^{*_3}` and matches `{(a b^m)^n | m, n ∈ ℕ}`. Because both stars share
   label `1` and the uptransition evaluates the inner `*₁` in the parent world of the outer `*₁`,
   the two stars are forced to take the same iteration count `m = n`, yielding
   `{(a b^n)^n | n ∈ ℕ}` (proved in `Papers.arxiv_2608_18007.example_ab_pow_same_label_lang`).
   Using distinct labels `(a b^{*_1})_\uparrow^{*_2}` generates `{(a b^m)^n | m, n ∈ ℕ}`
   (`Papers.arxiv_2608_18007.isFullSynchronized_ab_pow`).

3. **Backreference semantics in Theorem `thm:REGEX` (`main.tex:871, 876-892`)**:
   Section 7.1 informally references Perl/Python/Java capture-group semantics (`main.tex:871`,
   where a capture group retains its last match across subsequent star iterations that do not
   re-enter the group), while the proof of Theorem `thm:REGEX` (`main.tex:880`) relies on
   iteration-reset semantics (*"for each star, backreferences can only point to the last
   iteration"*). We formalize both semantics in `BackrefDefs.lean` (`BackrefRegex.langReset` and
   `BackrefRegex.langPersist`) and prove that they coincide whenever no capture group lies inside a
   Kleene star (`BackrefRegex.langReset_eq_langPersist_of_noGroupInStar`, covering all four worked
   examples in `BackrefExamples.lean`).
   - Under **iteration-reset semantics** (`BackrefRegex.langReset`), both the full-sregex and
     pure-sregex claims of Theorem `thm:REGEX` hold unconditionally for all backreference regexes
     (`Papers.arxiv_2608_18007.backrefRegex_to_fullSRegex` and
     `Papers.arxiv_2608_18007.backrefRegex_to_pureSRegex` in `Backreferences.lean`).
   - Under **persistent-memory (Perl/Python/Java) semantics** (`BackrefRegex.langPersist`), the two
     semantics already separate on `((⟨a⟩₁ ∨ c) \1)^*`
     (`Papers.arxiv_2608_18007.persistUnrollCounterexample_distinctGroups`,
     `Papers.arxiv_2608_18007.persistUnrollCounterexample_sep` in
     `BackrefPersistentInvariants.lean`), invalidating the star-unrolling step at `main.tex:880`.
     Moreover, the theorem statement itself fails under persistent-memory semantics even for a
     distinct-group, single-star backreference regex `overlapBackref`
     (`Papers.arxiv_2608_18007.overlapBackref_distinctGroups`,
     `Papers.arxiv_2608_18007.overlapWord_mem_langPersist`), whose persistent-memory language is
     proved not recognizable by any full synchronized regular expression over any label type `L`
     (`Papers.arxiv_2608_18007.not_isFullSynchronized_overlapBackref` in
     `BackrefPersistentDisproof.lean`).

4. **Inequality sign in Section 7.1, Example 4 (`main.tex:917`)**:
   The text prints `{a^n b^n | n ≤ 0}` as a typographical slip for `{a^n b^n | n ≥ 0}`;
   `Papers.arxiv_2608_18007.example_backref_4` proves that the pure sregex `a^{*_1} b^{*_1}`
   recognizes `{a^n b^n | n ∈ ℕ}`.
