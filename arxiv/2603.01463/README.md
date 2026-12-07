# Implementing Dependent Type Theory Inhabitation and Unification (`arXiv:2603.01463`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Chase Norman and Jeremy Avigad, *Implementing Dependent Type Theory
Inhabitation and Unification* (`arXiv:2603.01463`), proving full soundness and completeness of
Canonical-min's monadic inhabitation and unification algorithms under standard Lean axioms.

## Source & Attribution

- **Title**: *Implementing Dependent Type Theory Inhabitation and Unification*
- **Author(s)**: Chase Norman, Jeremy Avigad
- **Copyright**: Copyright © 2026 Chase Norman, Jeremy Avigad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.01463 (`arXiv:2603.01463v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all core definitions, monadic combinators, type-checking and unification
algorithms, search procedures, meta-theoretic soundness and completeness claims, empty-block
compression optimization, and Lean showcase theorems from `main.tex`
under standard Lean axioms. The empirical DTTBench runtime benchmark table in Section 6
(`main.tex:542-566`, comparing Canonical-min against Twelf, sauto, and mimer under a 60-second
timeout) is an experimental evaluation and is outside formal proof scope.

All declarations live inside `namespace Papers.arxiv_2603_01463` and reuse upstream Mathlib
carriers including `ContT` (`Mathlib.Control.Monad.Cont`), `ℚ` (`Mathlib.Data.Rat.Defs`,
`Mathlib.Algebra.Order.Field.Rat`), `Relation.TransGen` (`Mathlib.Logic.Relation`), and
`Function.Surjective` (`Mathlib.Logic.Function.Basic`).

### Module Layout

| Module | Role |
| :--- | :--- |
| `Papers.arxiv_2603_01463.Syntax` | Explicit-substitution DTT syntax, environments, reachability, syntax trees, bisimulation, empty-block compression |
| `Papers.arxiv_2603_01463.Monads` | `ConstraintM`, `Constraint`, `JudgmentM`, `SearchM`, `fresh`, `MVar.assignment`, loop-iteration independence |
| `Papers.arxiv_2603_01463.Checker` | Stratified big-step operational semantics (`GroundApply`, `GroundTermEq`, `GroundCheck`), α/bisimulation invariance, fuel-indexed monadic checker |
| `Papers.arxiv_2603_01463.Suspension` | Soundness, completeness, and stuck-metavariable locality of monadic constraint suspension |
| `Papers.arxiv_2603_01463.Search` | `CanonicalState`, `CanonicalM`, `MVar.domain`, `next`, `ValidHeuristic`, `dfs`, `iddfsSteps`, `collectDfs`, `collectIddfs`, state restoration |
| `Papers.arxiv_2603_01463.Soundness` | End-to-end soundness of `dfs`, `iddfs`, and Canonical-min for inhabitation and unification |
| `Papers.arxiv_2603_01463.CompletenessMeasures` | Unassigned/unallocated/entropy measures, `SubtreeAt`, constructive realizing extensions |
| `Papers.arxiv_2603_01463.Completeness` | End-to-end completeness of `dfs`, `iddfs`, and Canonical-min for inhabitation and unification |
| `Papers.arxiv_2603_01463.Examples` | Section 6 showcase theorems (`eq_trans`, `succ_le_succ`, `transGen_lift`, `cantor`) and non-vacuity/sharpness witnesses |

## Paper-to-Lean Correspondence

| Source section / item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2603_01463` |
| :--- | :--- |
| §2.1–2.2 Definitional equality & type checking (`main.tex:103-139`) | `GroundTermEq`, `GroundWHNFEq`, `GroundCheck`, `termEqFuel`, `whnfEqFuel`, `checkFuel` |
| §3.1–3.2 Terms, types, explicit substitutions, `Term.apply`, `Typ.inputs`, `Typ.output` (`main.tex:171-322`) | `Var`, `Assignment`, `MVar`, `TypeMVar`, `Block`, `Terms`, `Types`, `Term`, `Typ`, `WHNF`, `GroundApply`, `Term.applyFuel`, `Typ.inputs`, `Typ.output`, `polyIdTyp` |
| §4 Monads & continuation-based constraint suspension (`main.tex:332-396`) | `ConstraintM`, `Constraint`, `JudgmentM`, `Judgment`, `SearchM`, `fresh`, `MVar.assignment`, `constraint`, `judgment`, `judgment_seq_independent` |
| §4–5 Suspension soundness, completeness & locality (`main.tex:373-396, 610`) | `termEqFuel_sound`, `whnfEqFuel_sound`, `checkFuel_sound`, `termEqFuel_complete`, `whnfEqFuel_complete`, `checkFuel_complete`, `termEqFuel_localized`, `checkFuel_localized` |
| §5 Search (`CanonicalState`, `assign`, `process`, `capacity`, `extend`, `domain`, `dfs`, `iddfs`) (`main.tex:403-493`) | `CanonicalState`, `CanonicalM`, `MVar.assign`, `process`, `process_push_pop`, `capacity`, `extend`, `run`, `MVar.domain`, `mvar_domain_spec`, `dfs`, `iddfsSteps`, `collectDfs`, `collectIddfs`, `collectDfsAux_preserves_state` |
| §5.1 Metavariable selection (`next`, `rigid`, `other`) & empty-block compression (`main.tex:497-535`) | `Ord (MVar × Bool)`, `Next`, `next`, `next_none_iff_allAssigned`, `next_prioritizes_rigid`, `ValidHeuristic`, `next_isValidHeuristic`, `rigid`, `other`, `other_eq_true_iff_rigid`, `compressLctx`, `compressLctx_lookup_equiv`, `lctxSlots_compressLctx` |
| §1, §6, §7 Soundness of inhabitation & unification (`main.tex:71, 86, 566, 610`) | `dfs_inhabitation_sound`, `iddfs_inhabitation_sound`, `canonicalMin_inhabitation_sound`, `dfs_unification_sound`, `iddfs_unification_sound`, `canonicalMin_unification_sound` |
| §1, §6, §7 Completeness of inhabitation & unification (`main.tex:71, 86, 566, 610`) | `dfs_inhabitation_complete`, `iddfs_inhabitation_complete`, `canonicalMin_inhabitation_complete`, `dfs_unification_complete`, `iddfs_unification_complete`, `canonicalMin_unification_complete` |
| §6 Showcase theorems (`main.tex:570-604`) | `eq_trans`, `succ_le_succ`, `transGen_lift`, `cantor`, `cantor_not_surjective` |
| End-to-end inhabitation, unification & sharpness witnesses | `witPolyId_initial_problem`, `polyId_inhabitation_witness`, `witUnif_initial_problem`, `appUnif_unification_witness`, `witUninhab_initial_problem`, `uninhabited_sharpness_witness` |

## Formalization Notes

1. **Total fuel-indexed checker paired with fuel-free operational semantics (`main.tex:103-139, 256-267`)**:
   In `arXiv:2603.01463`, `Term.apply`, `Term.eq`, `WHNF.eq`, `check`, `MVar.assignment`, `next`,
   and `dfs` are presented as Lean `partial def`s without termination proofs. To reason about them
   in Lean's kernel under standard Lean axioms, we define fuel-free stratified big-step operational
   semantics (`GroundApply`, `GroundTermEq`, `GroundWHNFEq`, `GroundCheck`) alongside structurally
   recursive fuel-indexed monadic implementations (`Term.applyFuel`, `termEqFuel`, `whnfEqFuel`,
   `checkFuel`, `nextFuel`, `dfsAux`) and prove exact equivalence via suspension soundness and
   completeness (`Suspension.lean`). Every well-founded ground derivation succeeds at a finite fuel
   and iterative-deepening step count (`canonicalMin_inhabitation_complete`,
   `canonicalMin_unification_complete`).
2. **Exact rational entropy budget (`main.tex:406-426, 508-516`)**:
   The paper's executable listing uses `Float` for the `entropy` budget (`entropy := 1000`,
   tripled on each iterative-deepening round, divided by `domain.size.toFloat`, and compared
   against `5`-per-metavariable predictions). Because IEEE-754 floating-point arithmetic saturates
   and rounds, exact unbounded completeness requires exact ordered-field arithmetic; we represent
   `entropy` in `ℚ` (`Mathlib.Data.Rat.Defs`), matching the exact mathematical intent of
   `1000 · 3^k` growing unboundedly (`collectIddfs_complete_core`).
3. **Argument order in `dfs` constraint popping (`main.tex:427, 443-449`)**:
   In `main.tex:445-449`, `process` has signature
   `(f : Array Constraint → Constraint → Array Constraint) → Array Constraint → CanonicalM Unit`
   and applies `f · c` to each bucket array (pushing or popping as explained at `main.tex:443`).
   Line `main.tex:427` prints `process (fun _ => ·.pop) constraints`, swapping the ignored constraint
   parameter and the bucket array parameter; our `dfsAux` and `collectDfsLoop` use the intended
   argument order `process (fun arr _ ↦ arr.pop) cs`, which satisfies exact push/pop cancellation
   (`process_push_pop` in `Search.lean`).
4. **Running example `(T : Type) → (t : T) → T` de Bruijn indexing (`main.tex:122, 322`)**:
   Under `check` (`main.tex:131-139`), evaluating `headType.output` pushes `.terms w.args` onto
   `headType.es`. Consequently, inside `witPolyIdTyp` (`Examples.lean`), the reference to `T` in
   `t : T` sits at de Bruijn index `1` beneath `t`'s empty argument block while the codomain `T`
   sits at de Bruijn index `0`; `polyId_inhabitation_witness` verifies that Canonical-min discovers
   `λ T t ↦ t` (`debruijn := 0, index := 1`) and `uninhabited_sharpness_witness` verifies that the
   uninhabited type `(T : Type) → T` admits zero solutions for all fuels and step counts.
