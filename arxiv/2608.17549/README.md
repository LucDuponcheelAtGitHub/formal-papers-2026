# Pointwise Function Spaces over Compacta Are Not Weak Banach Spaces (`arXiv:2608.17549`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Pointwise function spaces over compacta are not weak Banach spaces* by
Tomasz Kania and Jerzy Kąkol (`arXiv:2608.17549`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axioms or conditional hypotheses.

## Formalization Notes

- **Authors**: Tomasz Kania, Jerzy Kąkol
- **Source**: `arXiv:2608.17549v2` (https://arxiv.org/abs/2608.17549)

None.

## Source & Attribution

- **Title**: *Pointwise function spaces over compacta are not weak Banach spaces*
- **Author(s)**: Tomasz Kania, Jerzy Kąkol
- **Copyright**: Copyright © 2026 Tomasz Kania, Jerzy Kąkol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17549 (`arXiv:2608.17549`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

Every definition, construction, lemma, proposition, theorem, and corollary in
`main.tex` is formalized inside `namespace Papers.arxiv_2608_17549`
under standard Lean axioms, together with Mazur's basic-sequence selection theorem in
`PaperLib/Analysis/SpreadingBasis/MazurSelection.lean` (as cited in Section 2 of the paper from
Albiac and Kalton, *Topics in Banach Space Theory*, §1.5). Because `StrongDual ℝ E` is complete
for every real normed space `E`, both the dual arc construction (`lem_arc`) and the uniform
boundedness step in `theoremA` hold at the natural generality of arbitrary infinite-dimensional
real normed spaces `E` (in particular, all infinite-dimensional real Banach spaces), and
`corollaryB` holds for arbitrary compact Hausdorff `K` and infinite compact Hausdorff `L` (with
`corollaryB_self` specializing to `L = K` for infinite compact Hausdorff `K`).

Canonical shared carriers used:

- `PointwiseContinuousMap K ℝ` (`PaperLib.Topology.ContinuousMap.PointwiseConvergence`) for the
  pointwise function space $C_p(K)$.
- `WeakSpace ℝ E` and `toWeakSpace ℝ E` (`Mathlib.Topology.Algebra.Module.Spaces.WeakDual`) for a
  real Banach space $E$ equipped with its weak topology $E_w$, and `WeakSpace ℝ C(L, ℝ)` for
  $C_w(L)$ where `C(L, ℝ)` carries its supremum norm.
- `StrongDual ℝ E` and `WeakDual ℝ E` (`Mathlib.Analysis.Normed.Module.WeakDual`) for the Banach
  dual $E^*$ and its weak-star topology.
- `TopologicalSpace.FiniteSubsets K k` (`PaperLib.Topology.Hyperspace.FiniteSubset`,
  `PaperLib.Topology.Hyperspace.Ganea`) for the Vietoris hyperspace $\mathcal{F}_k(K)$ of
  nonempty subsets of $K$ of cardinality at most $k$ (with $\mathcal{F}_0(K) = \varnothing$).
- `NormedSpace.IsBasicSequence` (`PaperLib.Analysis.SpreadingBasis.Basic`,
  `PaperLib.Analysis.SpreadingBasis.MazurSelection`) for basic sequences in normed spaces.

## Module Map & Source Correspondence

| Module | Source items (`main.tex`) | Key Lean declarations (`Papers.arxiv_2608_17549`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_17549/Arc.lean` | Lemma `lem:arc` (lines 161–206) | `dualBasicSeq`, `arcMap`, `arcSet`, `arcHomeomorph`, `finite_and_ncard_inter_arcSet_le`, `instTopologicalSpace_arcSet_eq_weakStar`, `lem_arc` |
| `Papers/arxiv_2608_17549/DeltaSystem.lean` | Lemma `lem:delta-system` (lines 213–232) | `lem_delta_system` |
| `Papers/arxiv_2608_17549/FiniteSupport.lean` | Section 3 definitions (lines 248–273), Proposition `prop:closed-cover` (lines 278–312), Lemma `lem:fixed-support` (lines 314–350) | `pointwiseCyl`, `dualSlab`, `supportRel`, `supportProj`, `prop_closed_cover`, `exists_dual_span_of_finite_set`, `lem_fixed_support`, `finite_fiber_supportRel` |
| `Papers/arxiv_2608_17549/Cutoff.lean` | Lemma `lem:cutoff` (lines 355–407) | `lem_cutoff` |
| `Papers/arxiv_2608_17549/MainTheorem.lean` | Theorem A (lines 118–126, 237–247, 434–510), Corollary B (lines 131–137, 512–516), concrete specializations | `theoremA`, `not_nonempty_homeomorph_weakSpace`, `not_finiteDimensional_continuousMap_of_infinite`, `corollaryB`, `corollaryB_self`, `not_exists_continuous_bijection_unitInterval_lp_two`, `not_nonempty_homeomorph_unitInterval`, `nonempty_homeomorph_fin` |
| `Papers/arxiv_2608_17549.lean` | Paper umbrella | Exports all modules above |
