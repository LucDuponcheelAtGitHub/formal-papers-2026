# Nominal Techniques as an Agda Library (`arXiv:2603.03968`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Murdoch J. Gabbay and Orestis Melkonian, *Nominal techniques as an Agda
library* (`arXiv:2603.03968`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Nominal techniques as an Agda library*
- **Author(s)**: Murdoch J. Gabbay, Orestis Melkonian
- **Copyright**: Copyright © 2026 Murdoch J. Gabbay, Orestis Melkonian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.03968 (`arXiv:2603.03968v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2603_03968` and are re-exported by
[`Papers/arxiv_2603_03968.lean`](Papers/arxiv_2603_03968/).

1. **[`Nominal.lean`](Papers/arxiv_2603_03968/Nominal.lean)** — Core nominal framework (`main.tex`, lines 867–1336):
   - Abstract universe-polymorphic atoms `(Atom : Type u)` with `[DecidableEq Atom]` and
     constructive freshness `[Cslib.HasFresh Atom]` (with computable construction
     `hasFreshOfDenumerable` from `Denumerable Atom` via `Cslib.HasFresh.ofNatEmbed`).
   - Freshness quantifiers `New` (`И`) and `New2` (`И²`), equivalence with list-based exclusion
     (`new_iff_exists_list`, `new2_iff_exists_list`) and Mathlib's `Filter.cofinite`
     (`new_iff_eventually_cofinite`), and the Gabbay–Pitts Some/Any theorem
     (`new_iff_exists_notMem`, `new_iff_forall_notMem`).
   - `Swap` and `SwapLaws` (`swap_id`, `swap_rev`, `swap_sym`, `swap_swap`), base atom
     transposition `instSwapAtom` via Mathlib's `Equiv.swap`, structural instances for products,
     options, lists, finite sets, sums, and function spaces (satisfying equivariant distributivity
     `swap_apply_eq`), and the induced group action `mulActionFinitaryPerm` of the finitary
     symmetric group `FinitaryPerm Atom`.
   - `Supports`, `HasFinSupp`, `IsEquivariant`, `Fresh`, `FinitelySupported`, and constructive
     fresh-atom generation `freshAtom` (`freshAtom_notMem_supp`, `freshAtom_fresh`).
   - Atom abstractions `Abs` (`absEquivProd : Abs Atom A ≃ Atom × A`) and total concretion
     `conc` (`conc_self`, `conc_equivariant`, `isEquivariant_conc`, `Supports.conc`).
2. **[`Lambda.lean`](Papers/arxiv_2603_03968/Lambda.lean)** — Untyped λ-calculus case study (`main.tex`, lines 1392–1753):
   - Nominal λ-terms `Term Atom` (`var`, `app`, `lam : Abs Atom (Term Atom) → Term Atom`, smart
     constructor `Term.lamAbs`), computable `DecidableEq`, structural induction `Term.ind`, and
     swap-invariant structural size `Term.size`.
   - Structurally recursive swapping `swapTerm` (`↔Term`) and unconditional proofs of
     `SwapLaws Atom (Term Atom)` and `FinitelySupported Atom (Term Atom)`.
   - Freshness-quantified α-equivalence `AlphaEquiv` (`_≈_`), wired to `Cslib.HasAlphaEquiv` and
     `Setoid (Term Atom)` (`AlphaEquiv.refl`, `AlphaEquiv.symm`, `AlphaEquiv.trans`), plus
     equivariance (`AlphaEquiv.swap`), free-variable invariance (`AlphaEquiv.fv_eq`), semantic
     finite support (`AlphaEquiv.swap_of_notMem_fv`), Some/Any concretion elimination
     (`AlphaEquiv.conc_of_notMem_fv`), Gabbay–Pitts abstraction characterization
     (`AlphaEquiv.lam_iff_gabbay_pitts`), and a concrete counterexample
     (`not_conc_preserves_alphaEquiv_general`) confirming why concretion is total on raw `Abs` but
     preserves α-equivalence only at fresh atoms.
   - Terminating nominal capture-avoiding substitution `subst` (`_[_≔_]`), wired to
     `Cslib.HasSubstitution`, with equivariance modulo α-equivalence (`subst_equivariant`),
     free-variable calculation (`fv_subst`), α-congruence (`subst_congr`), fresh-binder unfolding
     (`subst_lam_fresh`), and the Barendregt substitution lemma (`subst_comm`).
3. **[`Reduction.lean`](Papers/arxiv_2603_03968/Reduction.lean)** — `Cslib` bridge, quotient nominal set, PLFA `Untyped`
   semantics, full β-confluence, and concrete witnesses (`main.tex`, lines 1643–1753):
   - Equivalence `termEquivCslib : Term Atom ≃ Cslib.LambdaCalculus.Named.Untyped.Term Atom`
     preserving `fv` and `vars`, proving 1:1 agreement of α-equivalence (`alphaEquiv_iff_cslib`)
     and α-agreement of capture-avoiding substitution (`toCslibTerm_subst_alphaEquiv`).
   - Quotient nominal set `QuotTerm Atom := Quotient instSetoidTerm` with `SwapLaws`, exact least
     support (`QuotTerm.fresh_iff_notMem_fv`), and strictly equivariant total substitution
     (`QuotTerm.subst_equivariant`).
   - PLFA `Untyped` call-by-value evaluation (`IsValue`, `CBVStep`), closedness preservation
     (`cbvStep_fv_subset`), progress (`cbv_progress`), determinism modulo α-equivalence
     (`cbv_determinism`), and equivariance (`cbvStep_equivariant`).
   - Full β-reduction (`BetaStep`, `BetaStepAlpha`, `BetaMultiAlpha`, `QuotBetaStep`), Takahashi
     parallel reduction (`ParRed`, `completeDev`, `ParRed.triangle`, `parRed_diamond`), and full
     Church–Rosser confluence (`betaOrAlpha_confluent`, `betaOrAlpha_churchRosser`,
     `quotBetaStep_confluent`, `quotBetaStep_churchRosser`).
   - Concrete non-degenerate intended-domain witness on `Atom = ℕ`
     (`nominal_lambda_nonvacuity_witness`).

## Source Correspondence (`main.tex`, `arXiv:2603.03968`)

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2603_03968.*`) |
| :--- | :--- |
| Module parameters `Atom`, `DecEq`, `Enumerable∞` (L879–896) | `[DecidableEq Atom] [Cslib.HasFresh Atom]`, `hasFreshOfDenumerable` |
| `И`, `И²` quantifiers (L915–978) | `New`, `New2`, `new_iff_exists_list`, `new2_iff_exists_list`, `new_iff_eventually_cofinite` |
| `Swap`, `↔Atom` (L988–1054) | `Swap`, `instSwapAtom`, `swap_atom_eq`, `swap_atom_eq_ite` |
| `SwapLaws` (`swap-id`, `swap-rev`, `swap-sym`, `swap-swap`, L1074–1163) | `SwapLaws`, `instSwapLawsAtom`, `instSwapLawsProd`, `instSwapLawsFun`, `mulActionFinitaryPerm` |
| `FinSupp`, `Equivariant`, `freshAtom` (L1182–1247) | `Supports`, `HasFinSupp`, `IsEquivariant`, `Fresh`, `FinitelySupported`, `freshAtom` |
| `Abs`, `conc`, `↔Abs` (L1256–1335) | `Abs`, `absEquivProd`, `conc`, `instSwapAbs`, `instSwapLawsAbs`, `conc_equivariant`, `not_conc_preserves_alphaEquiv_general` |
| `Term`, `↔Term`, `ƛ_⇒_` (L1412–1496) | `Term`, `Term.lamAbs`, `swapTerm`, `instSwapTerm` |
| `_≈_` (`ν≈`, `ξ≈`, `ζ≈`, L1542–1600) | `AlphaEquiv`, `AlphaEquiv.zeta_of_new`, `AlphaEquiv.lam_iff`, `instHasAlphaEquivTerm` |
| `ISetoid`, `SetoidLaws`, `SwapLaws`, `FinitelySupported` for `Term` (L1610–1631) | `instSetoidTerm`, `AlphaEquiv.equivalence`, `instSwapLawsTerm`, `instFinitelySupportedTerm` |
| `_[_≔_]` capture-avoiding substitution (L1662–1742) | `subst`, `instHasSubstitutionTerm`, `subst_equivariant`, `subst_congr`, `subst_comm` |
| PLFA `Untyped` development & confluence (L1643–1750) | `IsValue`, `CBVStep`, `cbv_progress`, `cbv_determinism`, `ParRed`, `betaOrAlpha_confluent`, `quotBetaStep_churchRosser` |

## Upstream Libraries Reused

- **Mathlib**: `Equiv.swap`, `Equiv.Perm`, `Filter.cofinite`, `Denumerable`, `Subgroup.closure`,
  `MulAction`, `Relation.ReflTransGen`, `Finset`.
- **Cslib**: `Cslib.HasFresh` (`Cslib.Foundations.Data.HasFresh`), `Cslib.HasAlphaEquiv`
  (`Cslib.Foundations.Syntax.HasAlphaEquiv`), `Cslib.HasSubstitution`
  (`Cslib.Foundations.Syntax.HasSubstitution`), `Relation.Diamond` / `Relation.Confluent` /
  `Relation.ChurchRosser` (`Cslib.Foundations.Relation.Confluence`), and
  `Cslib.LambdaCalculus.Named.Untyped.{Basic,Properties}` (equivalence bridge).

## Formalization Notes

- **Constructive freshness and termination**: In the printed Agda abstract (`main.tex`, L1235,
  L1444, L1607, L1656), `freshAtom` and the four `Term` instances are elided as postulates, and
  `↔Term` / `_[_≔_]` carry `{-# TERMINATING #-}` pragmas. In this Lean 4 formalization, every
  definition and theorem is proved unconditionally with zero postulates or termination bypasses:
  `freshAtom` is defined constructively from `Cslib.HasFresh` on `FinitelySupported.supp`,
  `swapTerm` is structurally recursive, and `subst` terminates by structural size `Term.size`.
- **Total concretion on raw `Abs` vs. α-equivalence classes**: Consistent with the paper's
  observation (`main.tex`, L1333–1335), `conc` is a total equivariant operation on raw `Abs Atom A`
  pairs, preserves `AlphaEquiv` at every fresh atom (`AlphaEquiv.conc_of_notMem_fv`), and does not
  preserve `AlphaEquiv` at non-fresh atoms (`not_conc_preserves_alphaEquiv_general`).
