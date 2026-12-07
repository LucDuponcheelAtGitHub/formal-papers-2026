# Balanced Weightings and Permutation Matchings Applied to the Monoid of Order-Preserving Mappings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Balanced weightings and permutation matchings applied to the monoid of order-preserving mappings*
- **Author(s)**: Peter M. Higgins
- **Source**: https://arxiv.org/abs/2610.01912
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

Formalization of Peter M. Higgins, *Balanced weightings and permutation matchings applied to the
monoid of order-preserving mappings* (`arXiv:2610.01912v1`, `2026-10-01`; staged TeX source at
`main.tex`).

## Formalization Scope

- **Scope**: Complete, unconditional formalization of all sections, definitions, lemmas,
  propositions, corollaries, main theorems (**Theorem A**, **Theorem Criterion**, **Theorem B**),
  remarks, and concrete counterexamples/illustrations (`Example 2.9`, `Example 3.6`) in
  `main.tex`.
- **Strict generalization in Theorem A**: `Semigroup.BalancedMatching.theoremA` (and its
  `[Finite S]` specialization `theoremA_of_finite`) omits the paper's `IsRegularDClass a` hypothesis
  because regularity of `greenDClass a` is unnecessary for the biconditional and follows
  automatically from either side (`isRegularDClass_of_hasPermutationMatchingOn`,
  `isRegularDClass_of_hasBalancedWeighting`). The full combined statement including
  $0$-rectangularity of the principal factor $\mathcal{H}$-quotient is also provided as
  `theoremA_regular_factor`.

## Supporting Infrastructure and Module Layout

General semigroup and bipartite-weighting results are placed in reusable `PaperLib` modules,
while paper-specific constructions and theorems live in `Papers/arxiv_2610_01912/` under
namespace `Semigroup.BalancedMatching`:

| Source Section | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Supporting theory (pre-requisite) | `PaperLib.Combinatorics.Network.BalancedWeighting` | `Relation.crossedSquare`, `Relation.IsBalancedWeighting`, `Relation.HasBalancedWeighting`, Birkhoff support extraction, fiber weights, max-flow min-cut criterion, `Relation.exFailRel` |
| Supporting theory (pre-requisite) | `PaperLib.GroupTheory.Semigroup.OrderTransformation` | `Semigroup.orderPreserving`, `Semigroup.orderPreservingFun`, regularity, Green's relations, range–kernel rigidity, combinatoriality, rank characterization of $\mathcal{D} = \mathcal{J}$ |
| Supporting theory (pre-requisite) | `PaperLib.GroupTheory.Semigroup.PermutationMatching` | `Semigroup.IsPermutationMatching`, `Semigroup.HasPermutationMatching`, Howie's inverse characterization, `Semigroup.dClassIdemRel`, `Semigroup.ZeroRectangularBand`, `Semigroup.PrincipalFactorHQuot` |
| Sections 1–2 | [`Papers/arxiv_2610_01912/General.lean`](Papers/arxiv_2610_01912/General.lean) | Crossed squares, Birkhoff extraction, **Theorem A** (`theoremA`), principal-factor assembly (`cor_assemble`), numerical Hall criterion (`thm_criterion`), $7$-element counterexample (`exFail_*`) |
| Section 3 | [`Papers/arxiv_2610_01912/OrderPreserving.lean`](Papers/arxiv_2610_01912/OrderPreserving.lean) | `OrderPreservingMonoid`, `rankDClass`, `OrderedIntervalPartition`, cut-point bijection, `RSubset`, $D_r \simeq P_r \times Q_r$, `IsTransversal`, structure-matrix correspondence |
| Deletion incidence & Theorem B | [`Papers/arxiv_2610_01912/DeletionIncidence.lean`](Papers/arxiv_2610_01912/DeletionIncidence.lean) | `WeaklyIncTuple`, multiset bijection, shift encodings (`cutPointShiftEquiv`, `subsetShiftEquiv`), `IsInterlacing`, `deletionIncidence`, $n = 3, r = 2$ matrix, `cor_weighting`, **Theorem B** (`theoremB`, `theoremB_fun`, `theoremB_Icc`) |
| Umbrella export | [`Papers/arxiv_2610_01912.lean`](Papers/arxiv_2610_01912/) | Re-exports `General`, `OrderPreserving`, and `DeletionIncidence` |

## Highlighted Theorems

- `Semigroup.BalancedMatching.theoremA`: A combinatorial $\mathcal{D}$-class `greenDClass a` with
  finite $\mathcal{R}$- and $\mathcal{L}$-quotients admits a permutation matching if and only if
  its structure matrix `dClassIdemRel a` admits a balanced weighting.
- `Semigroup.BalancedMatching.cor_assemble`: A finite regular semigroup `S` admits a permutation
  matching if and only if every principal factor $\mathcal{H}$-quotient is a $0$-rectangular band
  whose structure matrix admits a balanced weighting.
- `Semigroup.BalancedMatching.thm_criterion`: For finite nonempty `P, Q` and `R : P → Q → Prop`,
  `R` admits a balanced weighting if and only if `|Q| * |X| ≤ |P| * |R(X)|` for all `X : Finset P`.
- `Semigroup.BalancedMatching.cor_weighting`: For `1 ≤ r ≤ n`, the deletion incidence gives a
  balanced weighting of `IsTransversal` on `OrderedIntervalPartition n r × RSubset n r` with
  row sums `n` and column sums `r`.
- `Semigroup.BalancedMatching.theoremB` / `theoremB_fun` / `theoremB_Icc`: For every `1 ≤ n`,
  the monoid of order-preserving transformations on an `n`-element chain (`Fin n` in diagram or
  composition order, and `Set.Icc 1 n`) admits a permutation matching.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_01912'
lake exe module-system PaperLib Papers
```

## Formalization Notes

See `## Formalization Notes` (`None.`).
