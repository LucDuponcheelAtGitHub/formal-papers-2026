# Extending the Ginsburg–Spanier Theorem to Functions and Mixed Arithmetic

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alain Finkel and Jérôme Leroux,
*Extending the Ginsburg–Spanier Theorem to Functions and Mixed Arithmetic* (`arXiv:2607.05701`).
All definitions, lemmas, propositions, theorems, corollaries, and key mathematical remarks in the
compiled source (`main.tex`) are formalized unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside namespace
`Papers.arxiv_2607_05701`, reusing Mathlib's first-order model theory
(`Mathlib.ModelTheory.*`) and Presburger semilinear set library
(`Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.*`).

## Source & Attribution

- **Title**: *Extending the Ginsburg-Spanier Theorem to Functions and Mixed Arithmetic*
- **Author(s)**: Alain Finkel, Jérôme Leroux
- **Copyright**: Copyright © 2026 Alain Finkel, Jérôme Leroux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05701 (`arXiv:2607.05701`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2607_05701.Defs` | First-order languages (`addOrderLang`, `pureAddOrderLang`, `mixedLang`, `pureMixedLang`, `mixedRelLang`), graph decomposition (`lem:decomp`), polyhedral convex sets, polinear/semi-polinear sets (`def:polinear`), and piecewise-linear, mixed-linear, and simple functions (`def:simple`). |
| `Papers.arxiv_2607_05701.Polyhedra` | Fourier–Motzkin elimination over linearly ordered fields, Boolean/projection closure of finite polyhedral unions, rationality (`lem:nonempty-rational`), density (`prop:dense`), and `FO(ℝ, +, ≤)` definability (`realAddDefinable_iff_finite_union_polyhedral`). |
| `Papers.arxiv_2607_05701.RealTheory` | Linearity of rational-graph stable functions (`prop:stable`), single-polyhedron graph linearity, and `FO(ℝ, +, ≤)`-definable functions (`thm:real`). |
| `Papers.arxiv_2607_05701.IntegerTheory` | Ginsburg–Spanier theorem on `ℤ^n` (`thm:GS`), constant-free equivalence for `FO(ℤ, +, ≤)`, and `FO(ℤ, +, ≤)`-definable functions (`thm:integer`). |
| `Papers.arxiv_2607_05701.MixedLang` | Definability equivalences between `FO(ℝ, 0, 1, +, ≤, ∈ ℤ)`, `FO(ℝ, +, ≤, ∈ ℤ)`, and `FO(ℝ, ℤ, ℝ_{≥ 0}, G_+)`, plus embeddings of real and integer definable sets. |
| `Papers.arxiv_2607_05701.MixedSets` | Closure of semi-polinear sets (`prop:closure`), equivalence with mixed-linear sets (`thm:mixed-sets`), refutation of the `J + pℤ` description (`rem:wei99`), and `Z + D` decomposition (`rem:wei99-debt`). |
| `Papers.arxiv_2607_05701.MixedFunctions` | Simple vs. mixed-linear functions and non-piecewise-linearity of `⌊·⌋`, `{·}` (`rem:simple`), piecewise-simple characterization (`thm:mixed-functions`), piecewise mixed-linear characterization (`thm:mixed-pw`), and concrete non-degenerate witnesses. |
| `Papers.arxiv_2607_05701` | Root export module importing all seven submodules. |

## Paper-to-Lean Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2607_05701`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma `lem:decomp` (L202–213) | `graph_union_to_dom_union`, `dom_union_to_graph_union`, `graph_decomposition_equiv` | `Defs` |
| Proposition `prop:stable` (L268–305) | `prop_stable` | `RealTheory` |
| Real additive definability (L324–326) | `realAddDefinable_iff_finite_union_polyhedral` | `Polyhedra` |
| Lemma `lem:nonempty-rational` (L328–348) | `lem_nonempty_rational` | `Polyhedra` |
| Proposition `prop:dense` (L350–364) | `prop_dense`, `prop_dense_seq` | `Polyhedra` |
| Theorem `thm:real` (L366–406) | `thm_real` | `RealTheory` |
| Theorem `thm:GS` (L419–422) | `thm_GS`, `intAddDefinable_iff_pureAddOrder` | `IntegerTheory` |
| Theorem `thm:integer` (L429–454) | `thm_integer` | `IntegerTheory` |
| Definition `def:polinear` (L493–502) | `IsPolinear`, `IsSemiPolinear` | `Defs` |
| Proposition `prop:closure` (L522–576) | `prop_closure` (`IsSemiPolinear.{sUnion,sInter,compl,removeCoord}`) | `MixedSets` |
| Relational mixed language equivalence (L580–583) | `mixedDefinable_iff_pureMixed`, `mixedDefinable_iff_mixedRel` | `MixedLang` |
| Theorem `thm:mixed-sets` (L585–622) | `thm_mixed_sets` | `MixedSets` |
| Remark `rem:wei99` (L624–652) | `rem_wei99_nat_mixedDefinable`, `rem_wei99_nat_not_finite_union_interval_add_int_mul` | `MixedSets` |
| Remark `rem:wei99-debt` (L654–665) | `rem_wei99_debt` | `MixedSets` |
| Definition `def:simple` (L673–683) | `IsSimpleScalar`, `IsSimple`, `IsPiecewiseSimple`, `isSimpleScalar_iff_isSimple` | `Defs` |
| Remark `rem:simple` (L685–694) | `IsSimple.isMixedLinear`, `isSimple_iff_isMixedLinear_of_isSemiPolinear`, `floor_isSimpleScalar`, `fract_isSimpleScalar`, `floor_not_isPiecewiseLinear`, `fract_not_isPiecewiseLinear` | `MixedFunctions` |
| Theorem `thm:mixed-functions` (L696–791) | `thm_mixed_functions` | `MixedFunctions` |
| Corollary `thm:mixed-pw` (L793–802) | `thm_mixed_pw` | `MixedFunctions` |

## Upstream Libraries Reused

- `Mathlib.ModelTheory.Arithmetic.Presburger.Basic` (`FirstOrder.presburgerFunc`)
- `Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.{Defs,Basic}` (`IsLinearSet`, `IsSemilinearSet`, `isSemilinearSet_setOfPred_eq`, closure under union/intersection/complement/projection/image/preimage)
- `Mathlib.ModelTheory.{Syntax,Semantics,Definability,Order,LanguageMap}` (`FirstOrder.Language`, `BoundedFormula`, `Set.Definable`, `Language.orderRel`, `LHom`)
- `Mathlib.Data.PFun` (`PFun`, `PFun.graph`, `PFun.restrict`)
- `Mathlib.GroupTheory.Finiteness` (`AddMonoid.FG`, `AddSubmonoid.FG`)
