# Dependently Typed Model Composition for Matching Logic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Dependently Typed Model Composition for Matching Logic* by Ádám Kurucz,
Péter Bereczky, and Dániel Horpácsi (`arXiv:2609.34892v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero custom axioms.

## Formalization Notes

Source: Ádám Kurucz, Péter Bereczky, and Dániel Horpácsi, *Dependently Typed Model Composition
for Matching Logic*, `arXiv:2609.34892v1` (submitted 2026-09-28; EPTCS 452, 2026, pp. 191–216,
DOI: `10.4204/EPTCS.452.13`).

Below are four mathematical clarifications and local repairs identified while formalizing the
compiled LaTeX source (`main.tex`), together with their mechanized Lean counterexamples on
carriers satisfying all standing assumptions of the paper and the amended formulations proved in
Lean with standard Lean axioms.

---

### 1. Symbol-Preimage Check in Pattern Unlifting (`unlift`, Appendix C)

- **Source location**: `arXiv:2609.34892v1`, Appendix C (*The `unlift` function*, `main.tex` lines
  874–907 and 916–924): Definition 12 (*Unlifting patterns*, `unlift`) and Proposition 2 (*Partial
  isomorphism for patterns*).
- **Note**:
  In the application branch of `unlift` for `(H : Σ₁ ≼ Σ)` (`main.tex` lines 879–883),
  `unlift (σ · ⟨φ₁, …, φₙ⟩)` checks only whether recursive calls `unlift φᵢ = Some φᵢ'` succeed
  and reconstructs `Some (σ · ⟨φ₁', …, φₙ'⟩)` without checking whether `σ` has a preimage under
  `sub₁^symb`. The accompanying discussion (`main.tex` lines 916–918) explains this omission by
  stating that having return sort `to (sub₁^sorts H.1) s` forces `σ` to belong to `Σ₁`, and that
  existential quantification is the only constructor where `unlift` can fail on its own merit.

  When `Σ₁` and `Σ₂` share a merged sort `u = to (sub₁^sorts) s₁ = to (sub₂^sorts) s₂`, however, a
  symbol `σ` originating exclusively from `Σ₂` (`from (sub₁^symb) σ = None`) can still have return
  sort `u = to (sub₁^sorts H.1) s₁` and parameter sorts in the image of `sub₁^sorts`. Specifically,
  in the paper's own Section 3.5 example (`Σ₁`, `Σ₂`, `C_Σ`, where `nat` and `pos` merge into
  `num` while `thrice : [pos] → pos` belongs only to `Σ₂`), for `H₁ = sigLeLeft C_Σ : Σ₁ ≼ combine C_Σ`,
  the pattern `thrice · ⟨fevar "x"⟩` in `combine C_Σ` has sort `num = to (sub₁^sorts H₁.1) nat`
  and its sole argument `fevar "x"` unlifts to `Some (fevar "x")`, yet `from (sub₁^symb H₁.1) thrice = None`,
  so no pattern of `Σ₁` lifts to `thrice · ⟨fevar "x"⟩`.
- **Lean counterexamples**:
  - `Papers.arxiv_2609_34892.ex_unlift_thrice_counterexample` (`Papers/arxiv_2609_34892/Examples.lean`):
    on the paper's Section 3.5 signatures `exSig₁`, `exSig₂` (with countably infinite `String`
    variable supplies) and combinability witness `exCombinable`, proves that `fevar "x"` unlifts
    to `some (.fevar "x")`, `H₁.symbPartial.invFun .thrice = none`, and no `exSig₁`-pattern lifts
    to `exGluedThriceVar` (`thrice · ⟨fevar "x"⟩`).
  - `Papers.arxiv_2609_34892.exists_shared_sort_app_unlift_eq_none`
    (`Papers/arxiv_2609_34892/SyntaxLifting.lean`): general shared-sort counterexample using a
    unary symbol (`params _ := [PUnit.unit]`) applied to a bound-closed free element variable
    `.fevar (0 : ℕ)` with infinite `EV` and `SV` variable supplies.
- **Formalized statement**:
  `Papers.arxiv_2609_34892.unlift` (`Papers/arxiv_2609_34892/SyntaxLifting.lean`) checks
  `H.symbPartial.invFun σ = some σ₁` in the application case (returning `none` when `σ` has no
  `Σ₁`-preimage), establishing the pattern partial isomorphism
  `Papers.arxiv_2609_34892.patternPartialIso` and the `unlift`-based merged-theory equivalence
  `Papers.arxiv_2609_34892.combineT_eq_unlift_set`.

---

### 2. Equivariance of `app_agree` in `Gluable` and Addition Compatibility in Section 3.5 (`G_M`)

- **Source location**: `arXiv:2609.34892v1`, Section 3.3 (`main.tex` lines 931–942, Definition 13,
  `Gluable` / `app_agree`), Section 3.4 (Proposition 3, `main.tex` lines 1053–1055), Section 3.5
  (`main.tex` lines 1134–1154 and 1174, `G_M : Gluable Σ₁ Σ₂ M₁ M₂`), and
  Appendix F (`main.tex` lines 1294–1299 and 1322).
- **Note**:
  1. In Definition 13 (*Gluable models*, `main.tex` line 938), `app_agree` is written with type
     isomorphism `app M₁ σ₁ xs ≅ app M₂ σ₂ xs` rather than equality of subsets after transporting
     arguments and outputs along the shared-sort carrier equivalences `carrier_agree`. A mere
     subset bijection (which holds between any two singleton subsets `{a₁}` and `{a₂}` regardless
     of whether `carrier_agree a₁ = a₂`) is insufficient for Proposition 3 (*Gluing preserves
     satisfaction*, `main.tex` line 1054).
  2. In the concrete example of Section 3.5 (`main.tex` lines 1137–1152 and 1174), `M₁` interprets
     `(nat, plus)` on `(ℕ, +)` (`0, 1, 2, …`) while `M₂` interprets `(pos, add)` on `(ℕ⁺, +)`
     (`1, 2, 3, …`), and line 1174 states that `nat` and `pos` are identified via the successor
     bijection `e(n) = n + 1 : ℕ ≃ ℕ⁺` while `plus` and `add` agree and merge into `gplus` to form
     `G_M : Gluable Σ₁ Σ₂ M₁ M₂`. However, `(ℕ, +)` and `(ℕ⁺, +)` are not isomorphic magmas: under
     `e(n) = n + 1`, `e(0 + 0) = 1 ≠ 2 = e(0) + e(0)` (and `(ℕ, +)` has an idempotent `0 + 0 = 0`
     whereas `a + a > a` for all `a ∈ ℕ⁺`, so no bijection `ℕ ≃ ℕ⁺` intertwines `plus` and `add`).
     Consequently, for the closed `Σ₂`-pattern
     $$\chi \coloneqq \lnot \exists_{\mathrm{pos}}.\, \bigl(\underline{0} \land
       \mathrm{add}(\mu.\, \underline{0} \lor \mathrm{add}(\underline{0}, \underline{\underline{0}}),\;
       \mu.\, \underline{0} \lor \mathrm{add}(\underline{0}, \underline{\underline{0}}))\bigr)$$
     expressing that no element equals a sum of two positive multiples of itself, we have
     `M₁ ⊨ ∅` and `M₂ ⊨ {(pos, χ)}`, whereas the Appendix F glued model dispatching `num ↦ ℕ` and
     `gplus ↦ (+)` fails to satisfy `combineT C_Σ ∅ {(pos, χ)}` (at `0 ∈ ℕ`, the existential body
     evaluates to `{0}`, so `lift₂ χ` evaluates to `ℕ \ {0} ≠ ℕ`).
- **Lean counterexamples**:
  - `Papers.arxiv_2609_34892.exists_untyped_app_bijection_violates_satisfaction`
    (`Papers/arxiv_2609_34892/ModelGluing.lean`): shows that untyped subset bijections
    `↥(M₁.app σ₁ xs₁) ≃ ↥(M₂.app σ₂ …)` do not preserve theory satisfaction under model gluing
    even when the glued carrier maps `e₁` and `e₂` are coherent with `carrierAgree` on shared
    sorts.
  - `Papers.arxiv_2609_34892.natEquivPNat_not_intertwining_plus_add`,
    `Papers.arxiv_2609_34892.no_equiv_intertwines_plus_add`,
    `Papers.arxiv_2609_34892.exModel_plus_add_subset_equiv`, and
    `Papers.arxiv_2609_34892.exAppendixFModel_not_satisfies_noIdempotentAdd`
    (`Papers/arxiv_2609_34892/Examples.lean`): prove on the exact Section 3.5 models `exModel₁`,
    `exModel₂` that singleton outputs are bijective as types, no bijection `ℕ ≃ ℕ+` intertwines
    `plus` and `add`, and the Appendix F combined model satisfies `exModel₁ ⊨ ∅` and
    `exModel₂ ⊨ {⟨.pos, exNoIdempotentAdd⟩}` yet violates
    `combineT exCombinable ∅ {⟨.pos, exNoIdempotentAdd⟩}`.
- **Amended formulations**:
  - `Papers.arxiv_2609_34892.Gluable` (`Papers/arxiv_2609_34892/ModelGluing.lean`) states
    `appAgree` as equivariance under `carrierAgree`
    (`carrierAgree _ '' M₁.app σ₁ xs₁ = M₂.app σ₂ (transportSharedHList … xs₁)`), from which
    `Papers.arxiv_2609_34892.combineM_satisfies_combineT` (and the conservativity equivalence
    `combineM_satisfies_combineT_iff`) hold unconditionally for all matching $\mu$-logic theories.
  - `Papers/arxiv_2609_34892/Examples.lean` provides two faithful repairs of the Section 3.5
    gluing example:
    1. `exModel₂Shifted` and `exGluable` keep the exact 5-symbol combined signature `exCombinable`
       and the successor bijection `natEquivPNat : ℕ ≃ ℕ+`, interpreting `add` on `ℕ+` as shifted
       addition `a + b - 1` so `(ℕ+, add)` is isomorphic to `(ℕ, +)`, while still validating
       `exTheory₂` (`exModel₂Shifted_satisfies_exTheory₂`) and yielding merged satisfaction
       `exGluedModel_satisfies_exCombinedTheory`; and
    2. `exCombinableSeparatePlusAdd` and `exGluableSeparatePlusAdd` keep `exModel₁` and `exModel₂`
       completely unmodified, unifying `nat` and `pos` into `num` via `natEquivPNat` while keeping
       `plus` and `add` as distinct symbols (`exGluedModelSeparatePlusAdd_satisfies_exCombinedTheory`).

---

### 3. Model-Order Carrier Equivalence in Valuation Unlifting (`deval`, Definition 16)

- **Source location**: `arXiv:2609.34892v1`, Section 3.4 (*Satisfaction*, `main.tex` lines
  1041–1047): Definition 16 (*Unlifting valuations*).
- **Note**:
  Definition 16 states `unlift^eval` over arbitrary models `M₁ : Model Σ₁` and `M : Model Σ`
  assuming only a signature-order witness `H : Σ₁ ⪯ Σ`, relying on the implicit carrier
  simplification of Appendix D (`main.tex` lines 981–1018), which holds only when `M` is a glued
  model constructed from `M₁`.
- **Formalized statement**:
  `Papers.arxiv_2609_34892.unliftValuation` (`Papers/arxiv_2609_34892/ModelGluing.lean`) is
  parameterized by an explicit model-order witness `HM : ModelLe H M₁ M` supplying the sort
  carrier equivalences `M₁.carrier s ≃ M.carrier (H.sortPartial.toFun s)` and symbol
  commutation, and is instantiated automatically on glued models via `unliftValuationLeft` and
  `unliftValuationRight`.

---

### 4. Overlap-Agreement Conditions in Specification-Based Extension (`CompatibleExtendable`, Appendix G)

- **Source location**: `arXiv:2609.34892v1`, Appendix G (*Thoughts on model extension*,
  `main.tex` lines 1382–1393).
- **Note**:
  In Appendix G (`main.tex` lines 1382–1393), the literal `Extendable` record snippet relaxes the
  no-junk conditions of Definition 8 (`main.tex` lines 697–714) by supplying external families
  `EV_ext`, `SV_ext`, `args_ext`, and `ret_ext`, while omitting the four overlap-agreement fields
  (`EV_agree`, `SV_agree`, `args_agree`, `ret_agree` from `main.tex` lines 705–706 and 711–712)
  and writing `UnitedSort` on line 1392 in place of `UnitedSorts`. Without overlap agreement on
  shared sorts and symbols, the extended signature `extendSig G` need not admit a right-hand
  signature embedding `sig₂ ≼ extendSig G` or commutativity.
- **Lean counterexample**:
  - `Papers.arxiv_2609_34892.exists_extendable_isEmpty_sigLe_right`
    (`Papers/arxiv_2609_34892/Examples.lean`): exhibits non-degenerate signatures `sig₁`, `sig₂`
    (with inhabited sorts and symbols and infinite `EV`/`SV` supplies) and an `Extendable`
    witness `G` sharing a symbol with mismatched parameter lists, proving
    `IsEmpty (SigLe sig₂ (extendSig G))`.
- **Formalized statement**:
  `Papers.arxiv_2609_34892.Extendable` (`Papers/arxiv_2609_34892/ModelExtension.lean`) preserves
  the literal fields of `main.tex` lines 1382–1393 (supporting `extendSig` and `sigLeExtendLeft`),
  while `Papers.arxiv_2609_34892.CompatibleExtendable` supplies `evAgree`, `svAgree`, `argsAgree`,
  and `retAgree` so that `sigLeExtendRight`, `extendSigComm`, `ExtendableModel`, `extendM`,
  `extendT`, and `extendM_satisfies_extendT` hold unconditionally.

## Source & Attribution

- **Title**: *Dependently Typed Model Composition for Matching Logic*
- **Author(s)**: Ádám Kurucz, Péter Bereczky, Dániel Horpácsi
- **Copyright**: Copyright © 2026 Á. Kurucz, P. Bereczky & D. Horpácsi (Ádám Kurucz, Péter
  Bereczky, Dániel Horpácsi; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.34892 (`arXiv:2609.34892v1`, submitted 2026-09-28);
  DOI: https://doi.org/10.4204/EPTCS.452.13; EPTCS 452, 2026, pp. 191–216
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, examples, diagrams, and appendices
of `arXiv:2609.34892v1` under standard Lean axioms inside `namespace Papers.arxiv_2609_34892`,
with zero imported custom axioms:

- **Intrinsically sorted, locally nameless matching $\mu$-logic (`Syntax.lean`, `Semantics.lean`)**:
  - Type-valued list membership `In` serving as well-scoped, well-sorted de Bruijn indices, with
    pushforward `inMap` and injective pullback `inMapR` forming a two-sided bijection on indices.
  - Heterogeneous lists `HList`, functorial mapping, pointwise equivalences, and the index-map
    equivalence `HList.mapMoveEquiv`.
  - Signatures `Signature`, empty bottom signature `emptySignature`, mutually inductive `Pattern`
    and `PatternList` (covering free/bound element and set variables, polyadic symbol application,
    negation, conjunction, sorted existential quantification, and least fixpoint $\mu$-binders),
    sort-indexed free-variable sets without decidable sort equality, fresh variable selection on
    infinite supplies, and capture-avoiding substitutions for all four variable classes.
  - Models `Model` with non-empty carriers and set-extended polyadic application `Model.appExt`,
    valuations `Valuation` with updates `updateEV` and `updateSV`, pre-fixpoint intersection least
    fixpoint `lfpSet` (shown equal to `OrderHom.lfp` on monotone endomaps and equivariant under
    carrier equivalences), pattern evaluation `eval` with locally nameless binder-opening equations
    `eval_exists_eq_of_notMem_fvEV` and `eval_mu_eq_of_notMem_fvSV`, and theory satisfaction
    `SatisfiesPattern` and `SatisfiesTheory`.
- **Signature combination and semilattice laws (`SignatureCombination.lean`)**:
  - Partial isomorphisms `PartialIso` (`to_inj`, reflexivity, transitivity, Schröder–Bernstein
    antisymmetry up to `Equiv`, `inlPartial`, `inrPartial`) and signature equivalence `SigEquiv`.
  - Combinability witnesses `Combinable`, disjoint-union combinability `defaultSum`, composite
    signature `combine`, commutativity `combineComm`, associativity `combineAssoc`, idempotence
    `combineIdem`, induced signature order `SigLe` (with bottom element `emptySignatureSigLe`),
    and constituent upper-bound embeddings `sigLeLeft`, `sigLeRight`, and `combine_greater`.
- **Syntax lifting, partial unlifting, and merged theories (`SyntaxLifting.lean`)**:
  - Recursive pattern lifting `lift` along `H : SigLe sig₁ sig`, partial inverse `unlift`, the
    pattern partial isomorphism `patternPartialIso`, closed-pattern partial isomorphism
    `closedPatternPartialIso`, merged theories `combineT`, and equivalence `combineT_eq_unlift_set`
    with the `unlift`-based characterization.
- **Model gluing and satisfaction preservation (`ModelGluing.lean`)**:
  - Model equivalence `ModelEquiv` and model order `ModelLe` (making explicit the carrier
    equivalence needed to unlift valuations along `H : SigLe sig₁ sig`, instantiated automatically
    on both constituents of `combineM` via `modelLeLeft` and `modelLeRight`), valuation unlifting
    `unliftValuation` (surjective, with `no_valuation_partialIso_of_outside_sort` formalizing the
    non-existence of a partial-isomorphism inverse across a non-trivial outside sort), and pattern
    evaluation commutation `eval_lift_eq_image`.
  - Gluable models `Gluable`, disjoint-union model gluing `defaultSumGluable`, glued model
    `combineM`, commutativity `combineMComm`, and the main theorem `combineM_satisfies_combineT`
    (together with two-way conservativity `combineM_satisfies_combineT_iff`).
- **Model extension and worked arithmetic/C-boolean example (`ModelExtension.lean`,
  `Examples.lean`)**:
  - Specification-based extension `Extendable`, `extendSig`, `CompatibleExtendable`,
    `ExtendableModel`, `extendM`, and satisfaction preservation `extendM_satisfies_extendT`, plus
    the gluing-based reduction of model extension and the necessity counterexample
    `exists_extendable_isEmpty_sigLe_right`.
  - Complete formalization of the arithmetic/boolean/C-boolean example (`exSig₁`, `exSig₂`,
    `exModel₁`, `exModel₂`, `exCombinable`, `exTheory₁`, `exTheory₂`), explicit semantic
    evaluations, constituent satisfaction proofs, deduplicated 3-axiom merged theory
    `combineT_exTheory_eq`, and both repaired non-disjoint model gluings (`exGluable` and
    `exGluableSeparatePlusAdd`).

Note on transport conventions: in the informal type-theoretic presentation (`main.tex`, Appendices B
and D), equivalences inside `H : SigLe sig₁ sig` are treated via implicit transport. In Lean 4,
`H : SigLe sig₁ sig` exposes explicit canonical partial isomorphisms `H.sortPartial` and
`H.symbPartial` and variable equivalences `H.evEquiv` and `H.svEquiv` (which reduce definitionally
to the underlying `Combinable` embeddings on `sigLeLeft G` and `sigLeRight G`).

## Module Guide

| Paper section / appendix | Lean module | Main contents |
|:--- |:--- |:--- |
| Section 2 (syntax), Appendix A | `Papers/arxiv_2609_34892/Syntax.lean` | `In`, `inMap`, `inMapR`, `HList`, `HList.mapMoveEquiv`, `Signature`, `emptySignature`, `Pattern`, `PatternList`, `fvEV`/`fvSV`, `freshEV`/`freshSV`, substitutions, `lnSumZeroPattern` |
| Section 2 (semantics) | `Papers/arxiv_2609_34892/Semantics.lean` | `Model`, `Model.appExt`, `Valuation`, `updateEV`/`updateSV`, `lfpSet`, `eval`, binder-opening theorems, `Theory`, `SatisfiesPattern`, `SatisfiesTheory` |
| Section 3, Section 3.1 | `Papers/arxiv_2609_34892/SignatureCombination.lean` | `PartialIso`, `PartialIso.to_inj`, `SigEquiv`, `Combinable`, `defaultSum`, `combine`, `combineComm`, `combineAssoc`, `combineIdem`, `SigLe`, `combine_greater` |
| Section 3.2, Appendices B–C, Section 3.4 (`combineT`) | `Papers/arxiv_2609_34892/SyntaxLifting.lean` | `lift`, `unlift`, `patternPartialIso`, `closedPatternPartialIso`, `combineT`, `combineT_eq_unlift_set` |
| Section 3.3, Section 3.4, Appendices D–E | `Papers/arxiv_2609_34892/ModelGluing.lean` | `ModelEquiv`, `ModelLe`, `unliftValuation`, `no_valuation_partialIso_of_outside_sort`, `eval_lift_eq_image`, `Gluable`, `combineM`, `combineMComm`, `combineM_satisfies_combineT` |
| Appendix G | `Papers/arxiv_2609_34892/ModelExtension.lean` | `Extendable`, `extendSig`, `CompatibleExtendable`, `ExtendableModel`, `extendM`, `extendT`, `extendM_satisfies_extendT`, concrete integer extension |
| Section 3.5, Appendices F–G | `Papers/arxiv_2609_34892/Examples.lean` | `exSig₁`, `exSig₂`, `exModel₁`, `exModel₂`, `exCombinable`, `exTheory₁`, `exTheory₂`, evaluations, `combineT_exTheory_eq`, formalization notes counterexamples, `exGluable`, `exGluableSeparatePlusAdd`, gluing-based extension |
