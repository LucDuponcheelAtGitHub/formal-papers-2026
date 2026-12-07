# Equational and Inductive Reasoning for Maude in Athena (`arXiv:2604.19475`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the order-sorted Maude-to-Athena translation framework, equational
provability correspondence, parametric structural induction soundness, running `PEANO` example,
and Section 5 `TOY-COMPILER` case study from *Equational and Inductive Reasoning for Maude in
Athena* (`arXiv:2604.19475`).

## Source & Attribution

- **Title**: *Equational and Inductive Reasoning for Maude in Athena*
- **Author(s)**: Mateo Sanabria, Carlos Varela, Camilo Rocha, Nicolás Cardozo
- **Copyright**: Copyright © 2026 Mateo Sanabria, Carlos Varela, Camilo Rocha, Nicolás Cardozo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19475 (`arXiv:2604.19475v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Organization

All declarations live under `namespace Papers.arxiv_2604_19475` and are exported by
`Papers/arxiv_2604_19475.lean`:

| Module | Contents |
|---|---|
| `Papers/arxiv_2604_19475/OrderSorted.lean` | Order-sorted membership equational signatures (`OSSignature`, `OSTheory`), Definitions 1–2 (`ArgCompatible`, `OSSignature.StronglySensible`, `OSSignature.MaximalArgBounding`, `OSSignature.StrictlySensible`), unique maximal representatives (`OSSignature.maxRep`) and least sorts (`RawTerm.leastSort`), order-sorted equational provability (`OSEqProvable`), oriented rewriting modulo ACU structural axioms (`AEquiv`, `RewriteStepE`, `RewriteModAStar`), and standing Maude properties (`OSTheory.IsSortDecreasing`, `OSTheory.IsOperationallyTerminating`, `OSTheory.IsConfluentModA`, `OSTheory.IsGroundConfluentModA`, `OSTheory.IsSufficientlyComplete`). |
| `Papers/arxiv_2604_19475/Athena.lean` | Many-sorted Athena signatures (`SortKind`, `MSSig`), intrinsically typed terms (`MSTerm`), many-sorted equational theories (`MSEquation`, `MSEqProvable`), Tarski algebras (`MSAlgebra`), and soundness/completeness via the quotient term algebra (`quotientAlgebra`, `MSEqProvable.complete`). |
| `Papers/arxiv_2604_19475/AthenaFOL.lean` | Bounded many-sorted first-order formulas (`MSBoundedFormula`, `MSSentence`, `MSUnaryPred`, `MSOpenAxiom`), Tarski realization (`MSBoundedFormula.Realize`), sound syntactic many-sorted FOL deduction (`MSFOLProvable`, `MSFOLProvable.sound`, `MSFOLProvable.ofMSEqProvable`, `MSFOLProvable.allListElim`), and primitive induction method evaluation (`PrimMethodResult`, `evalPrimMethod`). |
| `Papers/arxiv_2604_19475/Translation.lean` | Definition 3 translation `tr = (tr_S, tr_F, tr_T, tr_E, tr_M)` (`trSort`, `trSig`, `castChain`, `trTermAt`, `trTermKind`, `coreEquations`, `structAttrEquations`, `trFuncEquations`, `trEqs`, `trMemAxioms`, `trAxioms`), membership predicate conservativity (`trMemberships_conservative`), cast-erasure semantics (`eraseTerm`), and unconditional backward equational soundness (`equationalProvability_backward`). |
| `Papers/arxiv_2604_19475/EquationalProvability.lean` | Theorem 1 (`theo:correquality`) Sharp Repair A for exact `tr(ℰ)`: step-by-step translation of `=_A` and `→*_{E/A}`, open-term equational equivalence under open confluence modulo `A` (`equationalProvability_open_confluent`), ground-term equational equivalence under all standing Section 2.1 Maude hypotheses (`equationalProvability_ground`), and the initial-algebra quotient bijection (`initialAlgebra_kind_equiv`). |
| `Papers/arxiv_2604_19475/CastInjectivity.lean` | Theorem 1 (`theo:correquality`) Sharp Repair B: explicit cast-injectivity axioms (`castInjAxioms`, `trAxiomsWithCastInj`), open quotient algebra model (`osQuotientMSAlgebra`), and unconditional open-term equational equivalence for all strictly sensible theories with kind tops (`equationalProvability_with_castInj`). |
| `Papers/arxiv_2604_19475/Induction.lean` | Definition 4 (`def:induction_translation`, `tr_η`: `ctorSorts`, `EffectiveCtor`, `recPositions`, `effectiveCtorTerm`, `indObligation`, `CoversEffectiveCtors`, `trInductionMethod`) and Theorem 2 (`theo:soundness_induction`: `soundness_induction`, `soundness_induction_semantic`, `soundness_induction_with_castInj`, `soundness_induction_componentRec`). |
| `Papers/arxiv_2604_19475/Counterexamples.lean` | Public counterexample theorems on standard Lean axioms establishing sharpness of the hypotheses in Theorems 1 and 2 and `HasKindTop` (`counterexample_equationalProvability_open_all_standing_hyps`, `counterexample_equationalProvability_ground_no_confluence`, `counterexample_soundness_induction_no_confluence`, `counterexample_nonTopSorted_component`). |
| `Papers/arxiv_2604_19475/PeanoExample.lean` | Running example `PEANO` (`lst:Peano_maude`, `lst:peano_athena`), verification of all standing Maude hypotheses, `tr_S` domain classification (`peanoTheory_trSort_domain`), standard `ℕ`-model (`peanoNatModel`), and equational joint non-vacuity witness (`peano_witness_equationalProvability`). |
| `Papers/arxiv_2604_19475/PeanoInduction.lean` | Inductive joint non-vacuity witnesses on `PEANO` (`lst:athena_primitive_induction`): `peano_witness_induction_componentRec` (genuinely inductive proof of `plus(x, zero) = x` via `nat-induction`) and `peano_witness_induction_literal`. |
| `Papers/arxiv_2604_19475/ToyCompiler.lean` | Section 5 `TOY-COMPILER` case study (`lst:toy_compiler`), `tr_S` classification (`toyCompiler_trSort_stack`, `toyCompiler_trSort_domains`), `exp-induction` effective constructors (`toyCompiler_exp_effectiveCtors`), and compiler correctness (`toyCompiler_exec_append`, `toyCompiler_correct`). |

## Main Results

| Source Item (`main.tex`) | Formalized Lean 4 Declaration(s) (`Papers.arxiv_2604_19475`) |
|---|---|
| Definition 1 (`def:strong_sensible`, lines 820–831): Argument compatibility & strongly sensible signatures | `ArgCompatible`, `OSSignature.StronglySensible` |
| Definition 2 (`def:maxiam_argument_bounding`, lines 838–847): Maximal argument-bounding & strictly sensible signatures | `OSSignature.MaximalArgBounding`, `OSSignature.StrictlySensible`, `OSSignature.existsUnique_maxRep`, `OSSignature.maxRep`, `RawTerm.HasSort.existsUnique_leastSort` |
| Definition 3 (`def:translation`, lines 879–997): Translation function `tr = (tr_S, tr_F, tr_T, tr_E, tr_M)` | `trSort`, `trSig`, `castChain`, `trTermAt`, `trTermKind`, `coreEquations`, `structAttrEquations`, `trFuncEquations`, `trEqs`, `trMemAxioms`, `trAxioms`, `trMemberships_conservative` |
| Theorem 1 (`theo:correquality`, lines 1118–1264): Equational provability correspondence | Backward (unconditional, open): `equationalProvability_backward`; Repair A (exact `tr(ℰ)`): `equationalProvability_ground`, `equationalProvability_open_confluent`, `initialAlgebra_kind_equiv`; Repair B (cast-injective `β⁺`, unconditional open): `equationalProvability_with_castInj`; sharpness counterexamples: `counterexample_equationalProvability_open_all_standing_hyps`, `counterexample_equationalProvability_ground_no_confluence` |
| Definition 4 (`def:induction_translation`, lines 1360–1478): Induction method translation `tr_η` | `ctorSorts`, `EffectiveCtor`, `recPositions`, `effectiveCtorTerm`, `indHypFormulas`, `indObligation`, `indObligationLiteral`, `indObligationComponent`, `CoversEffectiveCtors`, `trInductionMethod` |
| Theorem 2 (`theo:soundness_induction`, lines 1540–1599): Soundness of inductive proofs | `soundness_induction`, `soundness_induction_semantic`, `soundness_induction_with_castInj`, `soundness_induction_componentRec`; sharpness counterexample: `counterexample_soundness_induction_no_confluence` |
| Running example `PEANO` (Listings `lst:Peano_maude`, `lst:peano_athena`, `lst:athena_primitive_induction`) | `peanoTheory`, `peanoSig_strictlySensible`, `peanoTheory_sortDecreasing`, `peanoTheory_terminating`, `peanoTheory_confluent`, `peanoTheory_groundConfluent`, `peanoTheory_sufficientlyComplete`, `peanoTheory_trSort_domain`, `peano_witness_equationalProvability`, `peano_witness_induction_componentRec`, `peano_witness_induction_literal` |
| Section 5 Case Study `TOY-COMPILER` (`lst:toy_compiler`, lines 1609–1806) | `toyCompilerTheory`, `toyCompilerSig_strictlySensible`, `toyCompiler_trSort_stack`, `toyCompiler_trSort_domains`, `toyCompiler_exp_effectiveCtors`, `toyCompiler_exec_append`, `toyCompiler_correct` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2604.19475`), three
technical subtleties in the stated hypotheses of Theorems 1 and 2 and Definition 4 were identified
and resolved with both sharp repairs and self-contained counterexample theorems (all proved on
standard Lean axioms in `Counterexamples.lean`):

1. **Connected-component top sort (`HasKindTop`, `main.tex:1104-1106` and Definition 4 `Cast_{s → k}`)**:
   The translation `tr_M` and `tr_η` assume that each connected component of the sort poset
   `(S, ≤)` admits a top-most supersort `kind(s)` so that every sort `s` in the component embeds
   into `kind(s)` via `Cast_{s → k}`. This property is satisfied by Maude's kind-completed sort
   posets, but does not hold for arbitrary posets (e.g., the inverted-V poset
   `{bot < left, bot < right}`, witnessed in `counterexample_nonTopSorted_component`). We make
   `HasKindTop S` an explicit hypothesis throughout.

2. **Theorem 1 (`theo:correquality`, `main.tex:1118-1264`) — cast injectivity and standing Maude hypotheses**:
   The backward direction `tr_T(t) =_β tr_T(u) → t =_ℰ u` holds unconditionally for all open
   terms (`equationalProvability_backward`). For the forward direction `t =_ℰ u → tr_T(t) =_β tr_T(u)`,
   Definition 3 (`def:translation`) includes core cast composition equalities
   `Cast_{s' → s''}(Cast_{s → s'}(x)) = Cast_{s → s''}(x)` but omits cast injectivity
   `Cast_{s → s'}(x) = Cast_{s → s'}(y) ⇒ x = y`. Consequently, in `tr(ℰ)` without cast
   injectivity:
   - On **open terms**, the forward direction fails even when `ℰ` satisfies *all* standing
     Section 2.1 Maude hypotheses (strict sensibility, kind tops, sort-decreasingness, operational
     termination, ground confluence modulo `A`, and sufficient completeness). In
     `counterexample_equationalProvability_open_all_standing_hyps`, the theory with `a < b`,
     separate sort `d`, `c : → a`, `t : → d`, `g : b → b`, `h : a → d`, and oriented equations
     `g(x : b) = c`, `g(x : b) = x`, `h(c) = t` proves `h(x) =_ℰ t` for open `x : a` via
     `x = g(x) = c`, whereas `tr_E` lifts the first two equations to sort `b` as
     `g(Cast_{a → b}(x)) = Cast_{a → b}(c)` and `g(Cast_{a → b}(x)) = Cast_{a → b}(x)`, which only
     yield `Cast_{a → b}(x) =_β Cast_{a → b}(c)` and do not imply `x =_β c` without cast
     injectivity.
   - On **ground terms**, the forward direction fails if ground confluence modulo `A` is omitted
     (even when strict sensibility, sort-decreasingness, operational termination, and sufficient
     completeness all hold), witnessed by `counterexample_equationalProvability_ground_no_confluence`.

   We formalize two complementary sharp repairs:
   - **Repair A (exact `tr(ℰ)`, `EquationalProvability.lean`)**: For ground terms under all
     standing Section 2.1 Maude hypotheses (`StrictlySensible`, `HasKindTop`, `IsSortDecreasing`,
     `IsOperationallyTerminating`, `IsGroundConfluentModA`), exact `tr(ℰ)` preserves and reflects
     equational provability (`equationalProvability_ground`) and induces an explicit initial-algebra
     bijection at every kind (`initialAlgebra_kind_equiv`). For open terms, exact `tr(ℰ)` holds
     under open confluence modulo `A` (`equationalProvability_open_confluent`).
   - **Repair B (cast-injective base `β⁺`, `CastInjectivity.lean`)**: Augmenting `β` with explicit
     cast injectivity (`trAxiomsWithCastInj`) restores unconditional open-term equational
     equivalence for every strictly sensible theory with kind tops, with no termination,
     confluence, sort-decreasingness, or sufficient-completeness hypotheses needed
     (`equationalProvability_with_castInj`).

3. **Theorem 2 (`theo:soundness_induction`, `main.tex:1540-1599`) — ground equational soundness and recursive argument positions**:
   - The proof of `theo:soundness_induction` invokes `theo:correquality` (`main.tex:1566`) to
     transfer `P` from a constructor normal form back to an arbitrary ground term `t`. When
     neither ground confluence (standing Maude hypotheses) nor cast injectivity (`β⁺`) is assumed,
     the conclusion fails even for strictly sensible, sort-decreasing, operationally terminating,
     sufficiently complete theories (`counterexample_soundness_induction_no_confluence`). We prove
     soundness both for exact `tr(ℰ)` under all standing Section 2.1 Maude hypotheses
     (`soundness_induction`, `soundness_induction_semantic`) and for `β⁺` under sufficient
     completeness alone (`soundness_induction_with_castInj`).
   - In Definition 4 (`main.tex:1393-1396`), recursive argument positions are defined as
     `I_c = { i | s_i ∈ C }` where `C` is the set of constructor target sorts in `[k]_≤`. In the
     running `PEANO` example (`lst:Peano_maude`, `lst:athena_primitive_induction`), the constructor
     targets are `C = {Even, NzNat}`, while `s : Nat → NzNat` takes its argument at sort
     `Nat ∈ [Nat]_≤ \ C`; yet Listing `lst:athena_primitive_induction` equips `s` with an inductive
     hypothesis on `x : Nat`. Both choices are sound: `soundness_induction` proves the literal
     `I_c = { i | s_i ∈ C }` formulation and `soundness_induction_componentRec` proves the
     component-wide formulation `I_c = { i | SameKind s_i k }` matching `nat-induction` (both
     witnessed on `PEANO` in `PeanoInduction.lean`).
