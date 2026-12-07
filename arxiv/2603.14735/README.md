# On Transposed Poisson Conformal Algebras (`arXiv:2603.14735v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lamei Yuan and Hao Fang, *"On transposed Poisson conformal algebras"* (`arXiv:2603.14735v1`, `TpCa.tex`). All declarations live in `namespace Papers.arxiv_2603_14735` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s.

## Formalization Notes

None.

All compiled definitions, remarks, examples, identities, constructions, propositions, lemmas, theorems, and corollaries in `TpCa.tex` (`arXiv:2603.14735v1`, Lamei Yuan and Hao Fang, *"On transposed Poisson conformal algebras"*) were verified and formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No mathematical discrepancies were found under the paper's standing assumptions.

## Source & Attribution

- **Title**: *On transposed Poisson conformal algebras*
- **Author(s)**: Lamei Yuan, Hao Fang
- **Copyright**: Copyright © 2026 Lamei Yuan, Hao Fang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14735 (`arXiv:2603.14735v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every compiled definition, remark, example, identity, construction, proposition, lemma, theorem, and corollary in `TpCa.tex` (`arXiv:2603.14735v1`, Sections 2–5) is formalized faithfully in Lean 4 (`v4.36.0`).
- **Generality**: Foundational conformal algebra structures, TPCA axioms, current/direct-sum/tensor constructions, and Novikov/pre-Lie constructions are formalized over arbitrary commutative rings `R` (requiring `[Invertible (2 : R)]` where the paper divides by `2`). The `W(a, b)` functional-equation and isomorphism classifications are proved over any characteristic-zero field `K` and explicitly specialized to `ℂ`.
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Overview

- **Root export**: [`Papers/arxiv_2603_14735.lean`](Papers/arxiv_2603_14735/) (`Papers.arxiv_2603_14735`)
- **Paper modules (`Papers/arxiv_2603_14735/`)**:
  - `Defs.lean`: transposed conformal Leibniz rule, noncommutative and commutative TPCAs, dual rule, and divided-power `n`-th product characterization.
  - `Identities.lean`: trilinear and quaternary TPCA identities, Hom-Lie conformal twist under left zeroth multiplication, and simultaneous PCA/TPCA compatibility.
  - `Examples.lean`: current TPCA on `R[X] ⊗[R] A₀` (instantiated via `Polynomial.derivative'`) and direct sum TPCA on `L₁ × L₂`.
  - `TensorProduct.lean`: tensor product TPCA on `L₁ ⊗[R[X]] L₂` and rank-`1` Virasoro non-degeneracy witnesses.
  - `Constructions.lean`: zeroth-product rescaled brackets, Novikov--Poisson / pre-Lie commutative / differential Novikov--Poisson / pre-Lie Poisson conformal algebras, sub-adjacent commutator TPCAs, derivation-twisted Wronskian brackets, and the free rank-`1` Virasoro realization.
  - `WabEquations.lean`: compatible TPCA structures on `Vir` and `W(a, b)`, the `30`-equation polynomial system, and the `a ≠ 2` vs. `a = 2` dichotomy.
  - `WabSolutions.lean`: reduced `6`-equation functional system for `W(2, b)` and the four explicit parametric solution families.
  - `WabClassification.lean`: `ConformalPairEquiv` reductions to the five canonical normal forms, non-vanishing and non-commutativity witnesses, and `ℂ`-specializations.
- **Reusable conformal algebra carriers (`PaperLib/`)**:
  - `PaperLib.Algebra.TransposedPoisson.Basic`: ungraded transposed Poisson algebras and Wronskian/derivation constructions.
  - `PaperLib.Algebra.Vertex.ConformalAlgebra.{Defs,OperatorEval,Associative,Lie,Virasoro}`: conformal `λ`-products, operator-valued spectral spaces `ConformalSpace`, associative/commutative/Novikov/left-symmetric/Lie/Hom-Lie/Poisson conformal algebras, and universal rank-`1` (`Vir`) and rank-`2` (`W(a, b)`) algebras.

## Source-to-Lean Correspondence (`TpCa.tex`, `arXiv:2603.14735v1`)

| Source item | Location | Lean module & main declarations |
|:--- |:--- |:--- |
| Conformal, associative, Lie, Hom-Lie, left-symmetric, Poisson conformal algebras; `Vir`, `W(a, b)` | Sec. 2 (L136–L240) | `PaperLib.Algebra.Vertex.ConformalAlgebra.*` (`ConformalProd`, `IsAssociative`, `IsLieConformal`, `IsHomLieConformal`, `IsLeftSymmetric`, `IsNovikov`, `IsPoissonConformal`, `virasoroBracket`, `wabBracket`) |
| Ordinary transposed Poisson algebras | Sec. 2, `\label{tpa}` (L243–L250) | `PaperLib.Algebra.TransposedPoisson.Basic` (`LinearMap.IsTransposedPoissonBracket`) |
| Transposed conformal Leibniz, (noncommutative) TPCA, dual form, `n`-th products | Sec. 3.1, Def. 3.1 `\label{rule3}`, Rem. `\label{rule5}`, Eq. `\label{rule4}` (L269–L305) | `Defs.lean`: `IsTransposedConformalLeibniz`, `IsNoncommTPCA`, `IsTPCA`, `isTransposedConformalLeibniz_iff_dual`, `isTransposedConformalLeibniz_iff_divPowProd` |
| Current TPCA and direct sum TPCA | Sec. 3.1, Ex. 3.3–3.4 (L308–L322) | `Examples.lean`: `currentConformalProd`, `isTPCA_current`, `isTPCA_current_polynomial_derivative'`, `prodConformalProd`, `IsNoncommTPCA.prod`, `isTPCA_prod` |
| TPCA identities | Sec. 3.2, Thm. 3.5 `\label{eqh..ss2}` (L334–L518) | `Identities.lean`: `IsTPCA.eqh`, `IsTPCA.eqw`, `IsTPCA.eqs`, `IsTPCA.equ`, `IsTPCA.eql`, `IsTPCA.ss1`, `IsTPCA.ss2` |
| Tensor product of TPCAs | Sec. 3.3, Thm. 3.6 (L522–L654) | `TensorProduct.lean`: `tensorConformalProd`, `tensorConformalBracket`, `isTPCA_tensorProduct` |
| Hom-Lie conformal algebra via `h ∘_{(0)} -` | Sec. 3.4, Prop. 3.7 (L658–L681) | `Identities.lean`: `IsTPCA.isHomLieConformal_leftZerothEnd` |
| Compatibility of PCA and TPCA | Sec. 3.5, Prop. 3.8 (L686–L723) | `Identities.lean`: `isPoissonConformal_and_isTPCA_iff` |
| Zeroth-product rescaled TPCA `[x_λ y]^h` | Sec. 4, Prop. 4.1 (L732–L787) | `Constructions.lean`: `rescaledBracket`, `IsTPCA.isTPCA_rescaledBracket` |
| Novikov--Poisson conformal algebras and commutator TPCA | Sec. 4, Def. 4.2, Rem. 4.3, Thm. 4.4 `\label{The1.2}` (L789–L843) | `Constructions.lean`: `IsNovikovPoissonConformal`, `IsNovikovPoissonConformal.isTPCA_subadjacentBracket` |
| Derivation-twisted Novikov--Poisson and Wronskian TPCA | Sec. 4, Lem. 4.5 `\label{Lem1.1}`, Cor. 4.6 (L845–L911) | `Constructions.lean`: `derivConformalProd`, `isNovikov_derivConformalProd`, `isNovikovPoissonConformal_derivConformalProd`, `wronskianConformalBracket`, `isTPCA_wronskianConformalBracket`, `wronskianConformalBracket_mkRank1_one_partial` |
| Pre-Lie commutative, differential Novikov--Poisson, pre-Lie Poisson conformal algebras, hierarchy, and commutator TPCAs | Sec. 4, Def. 4.7, Ex. 4.8, Def. 4.9, Lem. 4.10 `\label{Lem1.2}`, Prop. 4.11 `\label{Pro2}`, Cor. 4.12 (L913–L991) | `Constructions.lean`: `IsPreLieCommConformal`, `IsDiffNovikovPoissonConformal`, `IsPreLiePoissonConformal`, `IsPreLieCommConformal.isPreLiePoissonConformal`, `IsPreLiePoissonConformal.isTPCA_subadjacentBracket`, `IsDiffNovikovPoissonConformal.isTPCA_subadjacentBracket` |
| Compatible TPCA structures over `Vir` | Sec. 5, Def. 5.1, Prop. 5.2 (L1008–L1042) | `WabEquations.lean`: `IsCompatibleNoncommTPCA`, `IsCompatibleTPCA`, `isCompatibleNoncommTPCA_virasoroBracket_iff`, `isCompatibleTPCA_virasoroBracket_iff` |
| `30`-equation system and `a ≠ 2` / `a = 2` dichotomy on `W(a, b)` | Sec. 5, Eqs. `\label{yyy8}`–`\label{yyy37}`, Lem. 5.3 `\label{lems1}` (L1050–L1264) | `WabEquations.lean`: `IsWabCoeffEqs`, `isCompatibleNoncommTPCA_wabBracket_mkRank2_iff`, `IsWabCoeffEqs.case_a_ne_two`, `IsWabCoeffEqs.case_a_eq_two` |
| Reduced `W(2, b)` functional equations and parametric solutions | Sec. 5, Eqs. `\label{yyy43}`–`\label{yyy48}`, Lem. 5.4 `\label{lems2}`, Thm. 5.5 `\label{theorem1}` (L1266–L1391) | `WabSolutions.lean`: `wabCaseA2Coeffs`, `IsWabReducedSolution`, `wabCoeffs21`–`wabCoeffs24`, `isWabReducedSolution_iff`, `isCompatibleNoncommTPCA_wabBracket_iff` |
| Isomorphism classification of nontrivial noncommutative TPCAs on `W(a, b)` | Sec. 5, basis changes & Thm. 5.6 (L1393–L1443) | `WabClassification.lean`: `wabNormalForm1`–`wabNormalForm5`, `wabPairEquiv22`–`wabPairEquiv24`, `isCompatibleNoncommTPCA_wabBracket_ne_zero_classification`, `wab_nontrivial_noncommTPCA_complex_classification` |
