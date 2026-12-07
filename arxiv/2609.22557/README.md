# Maximal Singular Curves over Finite Fields from Elliptic and Hyperelliptic Curves

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Cesar Hilario, Rodrigo Salomão, and Renato Vidal Martins,
*Maximal singular curves over finite fields from elliptic and hyperelliptic curves*,
`arXiv:2609.22557v3` (2026).

## Source & Attribution

- **Title:** Maximal singular curves over finite fields from elliptic and hyperelliptic curves
- **Authors:** Cesar Hilario, Rodrigo Salomão, Renato Vidal Martins
- **Identifier:** `arXiv:2609.22557v3` (https://arxiv.org/abs/2609.22557)
- **Copyright & License:** Original paper copyright (c) 2026 the author(s), licensed under
  Creative Commons Attribution 4.0 International (CC BY 4.0,
  https://creativecommons.org/licenses/by/4.0/, legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
- **Modifications & Non-Endorsement:** This directory contains an adapted Lean 4 formalization of
  the mathematical definitions, statements, proofs, and examples from `arXiv:2609.22557v3`. No
  endorsement by the original authors is implied.

## Formalization Notes

None. All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and examples
in Sections 2–4 of `arXiv:2609.22557v3` hold as stated and are formalized faithfully in Lean 4.
In Section 3.2, `StohrProjectionG1.lean` formalizes the `g = 1`
`|6 P_∞|` embedding `(1 : x : x² : x³ : y : x y)` into `ℙ⁵` and `4 × 6` linear projection
`projectionMatrixMG1` (with zero `Z = x y` coefficient), while `MainModel.lean` formalizes the
`g ≥ 2` `|(2g + 2) P_∞|` projection `projectionMatrixM` and retains
`w_notMem_riemannRochSpace_four_infty` explaining why `|4 P_∞|` does not contain `w = x φ(x)`.

## Scope

All definitions, lemmas, propositions, theorems, remarks, and examples of Sections 2–4 of
`arXiv:2609.22557v3` are formalized inside `namespace Papers.arxiv_2609_22557` on canonical
scheme and function-field carriers (`AlgebraicGeometry.Scheme`, `Scheme.IsCurveOver`,
`AlgebraicGeometry.projectiveSpace`, `TauCeti.IsFunctionField`, `TauCeti.Place`, `TauCeti.Divisor`,
`TauCeti.riemannRochSpace`, `PaperLib.FieldTheory.FunctionField.SerreBound`,
`PaperLib.FieldTheory.FunctionField.Maximal`, and `PaperLib.NumberTheory.FunctionField.ClosedPoint`).
Every declaration compiles with zero `sorry`s under standard Lean axioms.

## Section-to-Module Mapping

| Paper section & items | Lean module(s) |
|:--- |:--- |
| Background: Serre's improvement of the Hasse–Weil bound (Sec. 2.1) | `PaperLib.FieldTheory.FunctionField.SerreBound` |
| Sec. 2.1–2.3: Normalization, branches, `δ_Q`, `π`, Eq. (2) (`lem:pointcount`), Eq. (3) (`thm:AP`), Definition 2.1 (`def:maximal`), Proposition 2.2 (`prop:AIcharacterization`, Aubry–Iezzi characterization), Definition 2.3 (`def:nonsplit`), Remark 2.4 (`rem:nonsplitplane`), Lemma 2.6 (`lem:localchar`), Definition 2.7 (`def:semigroup`), Lemma 2.8 (`lem:gaps`) | `Papers/arxiv_2609_22557/CurveNormalization.lean`, `Papers/arxiv_2609_22557/SingularCurves.lean` |
| Sec. 2.2: Example 2.5 (`ex:cubic`, nodal plane cubic with a non-split node) | `Papers/arxiv_2609_22557/PlaneCubicModel.lean`, `Papers/arxiv_2609_22557/PlaneCubicExample.lean` |
| Sec. 2.4 & 3.1: Odd-degree hyperelliptic setup, interpolation polynomial `λ(x)` (Lemma 3.1, `lem:lambda`), quotient `h(x)` (Lemma 3.2, `lem:h`), functional equation (`eq:functional`) | `Papers/arxiv_2609_22557/HyperellipticSetup.lean` |
| Sec. 3.2 (and Sec. 4.2 Corollary 4.5): Projective model bridge, Stöhr embeddings `|6 P_∞|` (`g = 1`) and `|(2g + 2) P_∞|` (`g ≥ 2`), matrix `M` (`eq:matrixM`), Theorem 3.3 (`thm:construction`, parts (a)–(f)), Corollary 4.5 (`cor:standardfunctions`) | `Papers/arxiv_2609_22557/ProjectiveModelBridge.lean`, `Papers/arxiv_2609_22557/MainModel.lean`, `Papers/arxiv_2609_22557/StohrProjectionG1.lean`, `Papers/arxiv_2609_22557/MainConstruction.lean` |
| Sec. 3.3–3.4: Rosa–Stöhr canonical-pencil filtration and Maroni invariant, elliptic singular curves without extra singularities at infinity (Theorem 3.4, `thm:elliptic`), cone construction for `g ≥ 4` (Theorem 3.5, `thm:cone`, parts (a)–(d), including Maroni invariant zero), Remark 3.6 (`rem:coneswap`) | `Papers/arxiv_2609_22557/MaroniInvariant.lean`, `Papers/arxiv_2609_22557/EllipticAndConeBridge.lean`, `Papers/arxiv_2609_22557/EllipticAndCone.lean` |
| Sec. 3.5: Tafazolian's maximality theorem (`y² = x^m + 1`), admissible degree-two points (Remark 3.7, `rem:admissiblepoints`), infinite families of maximal canonical Gorenstein trigonal curves over `𝔽_{p²}` via Dirichlet's theorem (Proposition 3.8, `cor:infinitefamilies`), Examples 3.9 (`ex:g1max`), 3.10 (`ex:g1cusp`), 3.11 (`ex:g2max`), 3.12 (`ex:g2twonodes`), Remark 3.13 (`rem:cased`), plus concrete `g = 4` witnesses | `Papers/arxiv_2609_22557/ConcreteCurves.lean`, `Papers/arxiv_2609_22557/TafazolianMaximal.lean`, `Papers/arxiv_2609_22557/AdmissiblePoints.lean`, `Papers/arxiv_2609_22557/InfiniteFamilies.lean`, `Papers/arxiv_2609_22557/ExamplesSec3.lean` |
| Sec. 4.1–4.2 & 4.3 (`lem:cusp`): By-product divisors, free and base-point-free linear systems, removable and non-removable base points, singular gonality, Lemma 4.2 (`lem:normalized`), Proposition 4.3 (`prop:degformula`), Lemma 4.4 (`lem:regularity`), Lemma 4.6 (`lem:linkage`), Lemma 4.7 (`lem:cusp`) | `Papers/arxiv_2609_22557/LinearSystems.lean`, `Papers/arxiv_2609_22557/LinearSystemBasePoints.lean` |
| Sec. 4.3–4.4: Base-point-free criterion (Lemma 4.10, `lem:bpf`), Theorem 4.8 (`thm:gonality`, parts (a)–(d)), Remark 4.9 (`rem:gong4`), Theorem 4.11 (`thm:char`), Remark 4.14 (`rem:tetragonalcriterion`) | `Papers/arxiv_2609_22557/SmoothDivisorCriteria.lean`, `Papers/arxiv_2609_22557/Gonality.lean` |
| Sec. 4.4 & Table 1: Example 4.12 (`ex:F3trigonal`), Example 4.13 (`ex:F3tetragonal`), and Table 1 (`tab:gonality`) gonality realizations | `Papers/arxiv_2609_22557/ExamplesSec4.lean` |
