# Arrow Operations in Categories of Lattice-valued Relations (`arXiv:2608.16777`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fatemeh Jowkar and Michael Winter, *"Arrow Operations in Categories of
Lattice-valued Relations"* (`arXiv:2608.16777`). Every definition, construction, lemma, theorem,
figure, and matrix counterexample in the paper is formalized inside
`namespace Papers.arxiv_2608_16777` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with two minor source statement repairs and explicit `H-Rel`
non-emptiness/nontriviality hypotheses documented with machine-checked counterexamples in
`## Formalization Notes`.

## Formalization Notes

During the Lean 4 formalization of Fatemeh Jowkar and Michael Winter, *"Arrow Operations in
Categories of Lattice-valued Relations"* (`arXiv:2608.16777`, compiled source `JowkarWinter.tex`),
two minor statement discrepancies were identified, verified by concrete counterexamples on the
six-element complete Heyting algebra `ExampleHeyting` (Figure 1 of the paper), and repaired cleanly
under standard Lean axioms, alongside explicit non-emptiness and nontriviality guards for `H-Rel`.

### 1. Characterization of Uniform Objects in `Rel(H)` (`Lem:RelHobjectuniform`, `JowkarWinter.tex` lines 565–567)

- **Compiled statement**: Lemma `Lem:RelHobjectuniform` (`JowkarWinter.tex`, lines 565–567) states
  that an object `(A, α)` in `Rel(H)` is uniform if and only if `α = const (sup α)`.
- **Issue in proof**: In the forward direction (`JowkarWinter.tex`, lines 577–579), for an element
  `a ∈ A` the proof defines the indicator relation `v_a(*, a') = α(a)` if `a = a'` and `0`
  otherwise, and asserts that `v_a` is a non-zero relation. When `α(a) = 0` while `sup α ≠ 0`, the
  relation `v_a` equals the zero relation `⊥`, so the uniformity hypothesis (`up v ; ⊤ = ⊤ ; ⊤` for
  all *non-zero* `v : 1 ⟶ A`, lines 556–558) does not apply to `v_a`. Indeed, any element `a ∈ A`
  with `α(a) = 0` forces `v(*, a) ≤ 0` for every morphism `v : 1 ⟶ (A, α)` and therefore cannot
  affect `up v ; ⊤`.
- **Machine-checked counterexample**: In `Papers/arxiv_2608_16777/Examples.lean`, the object
  `counterexampleUniformObj : RelObj ExampleHeyting` on `Fin 2` with membership map `![zero, one]`
  is proved to be uniform (`isUniformObject_counterexampleUniformObj`), while its membership map is
  not constantly equal to `⨆ x, α(x) = one` (`counterexampleUniformObj_val_ne_const_iSup` and
  `counterexample_literal_relHobjectuniform`).
- **Formalized statement**: `RelObj.isUniformObject_relObj_iff` in `Papers/arxiv_2608_16777/RelH.lean`
  proves that `(A, α)` is uniform in `Rel(H)` if and only if
  `∀ a : A, α(a) ≠ ⊥ → α(a) = ⨆ a', α(a')`. Under the non-zero support hypothesis
  `∀ a, α(a) ≠ ⊥`, `RelObj.isUniformObject_relObj_iff_of_ne_bot` recovers `α = const (⨆ a, α(a))`.

### 2. Parenthesization of Universal Relations in `Th:RelHArrow` (2) and `Def:Arrow` (2) (`JowkarWinter.tex` lines 608, 985, 1037, 1116)

- **Compiled statement**: Theorem `Th:RelHArrow` (2) (`JowkarWinter.tex`, lines 608–609) states
  that in `Rel(H)`, for uniform objects `(B, β)` and `(C, γ)` and morphisms `Q : (A, α) ⟶ (B, β)`
  and `R : (B, β) ⟶ (C, γ)`,
  `up (Q ; down R) ⊓ (⊤_{AB} ; ⊤_{BC}) = (up Q ⊓ (⊤_{AC} ; ⊤_{CB})) ; down R`.
  The same outer parenthesization `(up Q ⊓ (⊤_{AC} ; ⊤_{CB})) ; down R` is copied into the display
  statements of Definition `Def:Arrow` (2) (line 985), Lemma `Lem:ArrowBasics` (5) (line 1037), and
  Theorem `Th:LUArrow` (2b) (line 1116).
- **Issue in proof**: At line 652 of `JowkarWinter.tex`, the proof of `Th:RelHArrow` (2) rewrites
  `(Q(a, b) ∧ R(b, c)^{↓_{sup β ∧ sup γ}})^{↑_{α(a) ∧ sup β ∧ sup γ}}` to
  `Q(a, b)^{↑_{α(a) ∧ sup β ∧ sup γ}} ∧ R(b, c)^{↓_{sup β ∧ sup γ}}` by invoking Lemma
  `Lem:ArrowComponents` (3) (`(u ∧ v^{↓_y})^{↑_x} = u^{↑_x} ∧ v^{↓_y}` for `u ≤ x ≤ y`). However,
  `Q(a, b)` is bounded only by `α(a) ∧ sup β` and need not satisfy `Q(a, b) ≤ sup γ` (indeed, even
  when `Q(a, b) ≤ α(a) ∧ sup β`, the meet `Q(a, b) ∧ (sup β ∧ sup γ)` can vanish when `Q(a, b)`
  and `sup γ` are disjoint non-zero elements). Notably, the paper's own proofs in Section 4
  (`JowkarWinter.tex`, lines 1090, 1097, and 1141) apply the axiom with `⊤ ≫ ⊤` *inside* `up`,
  i.e., as `up (Q ⊓ (⊤_{AC} ; ⊤_{CB})) ; down R`.
- **Machine-checked counterexample**: Using Example 3 of the paper itself (`JowkarWinter.tex`,
  lines 900–912: uniform singleton objects `exU1 = (PUnit, const 1)` and `exUd = (PUnit, const d)`
  over `ExampleHeyting`, with `exQ₃ = a` and `exR₃ = d`, where `a ∧ d = 0`), theorem
  `ex3_literal_relHArrow2_counterexample` in `Papers/arxiv_2608_16777/Examples.lean` proves that
  the left-hand side of `Th:RelHArrow` (2) / `Def:Arrow` (2) / `Th:LUArrow` (2b) evaluates to `0`
  (`⊥`) whereas the literal printed right-hand side `(up Q₃ ⊓ (⊤_{U1,Ud} ≫ ⊤_{Ud,U1})) ≫ down R₃`
  evaluates to `d ≠ 0`, and theorem `ex3_literal_arrowBasics5_counterexample` proves the dual
  counterexample `(conv exR₃, conv exQ₃)` for the literal printed right-hand side of
  `Lem:ArrowBasics` (5).
- **Formalized statement**: Replacing `(up Q ⊓ (⊤_{AC} ≫ ⊤_{CB}))` with
  `up (Q ⊓ (⊤_{AC} ≫ ⊤_{CB}))` (and dualizing in `Lem:ArrowBasics` (5)) makes `Th:RelHArrow` (2)
  hold unconditionally for all uniform objects `B, C` in `Rel(H)` (`RelObj.relUp_comp_down` in
  `Papers/arxiv_2608_16777/RelH.lean`), makes `Rel(H)`, `Rel^u(H)`, and `H-Rel` genuine models of
  `IsHeytingAllegoryWithArrows`, and allows every lemma and theorem of Section 4 (`Lem:ArrowBasics`,
  `Th:LUArrow`, and the final uniformity characterization) to be proved in
  `Papers/arxiv_2608_16777/ArrowAllegory.lean` following the paper's exact calculations.

### 3. Non-Emptiness and Nontriviality Guards on `H-Rel` (`JowkarWinter.tex` lines 668–670, 993–995, 1007–1014, 1155–1161)

- **Compiled statement**: Section 3 (`JowkarWinter.tex`, lines 668–670) defines `H-Rel` as the full
  suballegory of `Rel(H)` induced by objects with constant valuation `1`, identifying it with the
  standard arrow allegory `L-Rel` of Winter (2007). Section 4 (`JowkarWinter.tex`, lines 993–995)
  notes that arrow categories exclude null (empty-set) objects via `⊤_{AB} ≠ ⊥_{AB}`, and lines
  1007–1014 verify uniformity of `H-Rel` using `⨆ b ∈ B, 1 ∧ 1 = 1`.
- **Formalized domain guards**: If `B` is empty (and `H` is nontrivial), `⨆ b ∈ B, 1 = 0 ≠ 1` and
  `⊤_{AB} = ⊥_{AB}` (`exEmpty_top_comp_ne_top` and `exEmpty_top_eq_bot` in
  `Papers/arxiv_2608_16777/Examples.lean`). Accordingly, `RelObj.HRelObj` in
  `Papers/arxiv_2608_16777/RelH.lean` makes `nonempty : Nonempty carrier` explicit so that
  `isUniformAllegory_hRelObj` holds unconditionally for all `Order.Frame H`, while
  `RelObj.hRelObj_top_ne_bot` makes `[Nontrivial H]` explicit (matching the `⊤_{AB} ≠ ⊥_{AB}`
  hypothesis of Theorem `JowkarWinter.tex` lines 1155–1161). Note that `hRelObj_up_comp_down` in
  `Papers/arxiv_2608_16777/ArrowAllegory.lean` holds for every `Order.Frame H` without requiring
  `[Nontrivial H]`.

## Source & Attribution

- **Title**: *Arrow Operations in Categories of Lattice-valued Relations*
- **Author(s)**: Fatemeh Jowkar, Michael Winter
- **Copyright**: Copyright © 2026 Fatemeh Jowkar, Michael Winter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16777 (`arXiv:2608.16777v1`); arXiv math.CT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Complete Heyting algebras are represented via `Mathlib`'s `Order.Frame`
  (combining `CompleteLattice` and `HeytingAlgebra`), categories via `CategoryTheory.Category`,
  and Galois correspondences and Heyting algebra order isomorphisms via `GaloisConnection` and
  `OrderIso`.
- **Formalization notes repairs**: Two statement adjustments — excluding `α(a) = ⊥` elements in the
  characterization of uniform objects in `Rel(H)` (`Lem:RelHobjectuniform`) and placing
  `⊤_{AC} ≫ ⊤_{CB}` inside `up` in the composition-downward arrow law (`Th:RelHArrow` (2) and
  `Def:Arrow` (2), matching how the paper's Section 4 proofs apply the law) — together with the
  explicit `Nonempty carrier` and `[Nontrivial H]` guards for `H-Rel`, are documented with
  formal counterexamples in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_16777/Preliminaries.lean` | Section 2 & 2.1 | Relative pseudo-complement `relHimp` and down-set Heyting algebra `heytingAlgebraIic`; truth-value arrow operations `arrowUp` and `arrowDown` (`Lem:ArrowComponents`); `HeytingAllegory`, relational calculus identities (`Lem:Basics`), totality, units (`Lem:TopUnit`), and uniform allegories (`Lem:uniform`). |
| `Papers/arxiv_2608_16777/Ideals.lean` | Section 2.1 | Ideal relations `HeytingAllegory.IsIdeal` and `HeytingAllegory.Ideal`, closure under Heyting-allegory operations and endomorphism meet-composition (`Lem:IdealProps`), the Heyting algebra order isomorphism `Ideal.isoRelativeUnit` / `Ideal.toUnit_himp`, and uniformity consequences `Ideal.isoUnit` / `Ideal.isoOfUniform`. |
| `Papers/arxiv_2608_16777/RelH.lean` | Section 3 | Category `RelObj` (`Rel(H)`), Heyting allegory and unit structure (`Th:RelHHeyting`), abstract pairs of arrow operations `ArrowOperations` (`Def:PairArrows`, `Lem:PairArrowsBasics`), arrow operations on `Rel(H)` (`Th:RelHArrowPair`), uniform objects (`IsUniformObject`, `isUniformObject_relObj_iff`), main arrow properties (`Th:RelHArrow`), and full suballegories `RelUObj` (`Rel^u(H)`) and `HRelObj` (`H-Rel`, including `isUniformAllegory_hRelObj` and `HRelObj.toRelUObj`). |
| `Papers/arxiv_2608_16777/Examples.lean` | Section 3 | Six-element complete Heyting algebra `ExampleHeyting` (`fig:HeytingExample`), all four matrix counterexamples showing sharpness of uniformity and universal-relation intersections in `Rel(H)`, plus formal counterexamples to the literal printed statements of `Lem:RelHobjectuniform`, `Th:RelHArrow` (2), and `Lem:ArrowBasics` (5), and the empty-carrier obstruction for `H-Rel`. |
| `Papers/arxiv_2608_16777/ArrowAllegory.lean` | Section 4 | `IsHeytingAllegoryWithArrows` (`Def:Arrow`), instances on `Rel(H)`, `Rel^u(H)`, and `H-Rel`, uniformity of the unit (`Lem:Unituniform`), interior/closure and composition properties (`Lem:ArrowBasics`), characterization of locally uniform Heyting allegories with arrows (`Th:LUArrow`), and characterization of uniform allegories (`isUniformAllegory_iff_up_comp_down`, instantiated on `H-Rel` via `hRelObj_up_comp_down`). |
