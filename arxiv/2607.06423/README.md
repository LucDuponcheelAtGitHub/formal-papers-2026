# Topological Dynamics of Pullback Maps on Full Shifts (`arXiv:2607.06423`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Alonso Castillo-Ramirez and Luguis De Los Santos Baños
- **Source**: `arXiv:2607.06423v1` (`2026-07-07`), formalized from `paper_ver7.tex`
- **Lean entry point**: `Papers/arxiv_2607_06423.lean` (`Papers.arxiv_2607_06423`)

## Source & Attribution

- **Title**: *Topological Dynamics of Pullback Maps on Full Shifts*
- **Author(s)**: Alonso Castillo-Ramirez, Luguis De Los Santos Baños
- **Copyright**: Copyright © 2026 Alonso Castillo-Ramirez, Luguis De Los Santos Baños (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06423 (`arXiv:2607.06423`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in
Sections 2–5 of `paper_ver7.tex` are formalized unconditionally in
Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and no imported external axiom pillars or conjectures. Sections 1 and 6 of `paper_ver7.tex`
consist solely of expository introduction and concluding discussion without formal theorem
statements; Section 2's passing definition of *almost equicontinuous* (residual equicontinuity
locus in Definition 2.3 and the accompanying mention of Kůrka's theorem) is not used in any result
of Sections 3–5 and is not separately packaged.

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers.arxiv_2607_06423.Pullback` | Section 2 & shared foundations: left shift action, generalized `φ`-cellular automata, pullback maps, fixed identity coordinate and non-transitivity, closed invariant identity fibers `idFiber`/`addIdFiber` and `restrictPullback`/`addRestrictPullback`, full-shift symmetries, and eventual periodicity. |
| `Papers.arxiv_2607_06423.IntegerPullback` | Section 3: one-dimensional classification for `pullback (intMulEnd k)` on `ℤ → A` with `stdIntCantorMetricSpace`, reversal isometry, equicontinuity vs. cofinite sensitivity dichotomy, and fiberwise transitivity/mixing. |
| `Papers.arxiv_2607_06423.CountableGroupPullback` | Section 4: exhaustion-contraction lemma, countable-group equicontinuity vs. cofinite sensitivity dichotomy, `GL₂(ℚ)` matrix example, finite-escape lemma, mixing on invariant components, and the `Multiplicative ℤ × Multiplicative (ZMod 2)` separating witness. |
| `Papers.arxiv_2607_06423.BernoulliPullback` | Section 5: Bernoulli product measures `bernoulliMeasure`, real probability distributions `pmfOfPosReal`, Borel compatibility, injectivity characterization of invariance, full-shift non-ergodicity and non-mixing, and strong mixing / ergodicity on `PuncturedGroup G → A`. |
| `PaperLib.Dynamics.Topological.Sensitivity` | General topological-dynamics definitions and lemmas (`equicontinuousPts`, `IsPosTopologicallyTransitive`, `IsOpenSetSensitive`, `smallDiamTimes`, `IsCofinitelySensitive`, isometry equicontinuity, conjugacy and compact-metric invariance). |
| `PaperLib.Dynamics.SymbolicDynamics.CantorMetric` | Finite coordinate exhaustions `Exhaustion` (`intStandard`, `natStandard`), agreement levels, generalized Cantor ultrametric `cantorDist`, `cantorMetricSpace` inducing `Pi.topologicalSpace`, and contraction/isometry bridges. |

## Source Correspondence

All paper-level declarations reside in `namespace Papers.arxiv_2607_06423`.

### Section 2
- **Topological dynamical systems, transitivity, mixing**: `Dynamics.IsPosTopologicallyTransitive`
  (positive-time $n > 0$ matching Definition 2.2), `Dynamics.IsTopologicallyTransitive`,
  `Dynamics.IsTopologicallyMixing`.
- **Equicontinuous points, equicontinuity, sensitivity, cofinite sensitivity**:
  `Dynamics.equicontinuousPts`, `Dynamics.IsOpenSetSensitiveWith`, `Dynamics.IsOpenSetSensitive`,
  `Dynamics.smallDiamTimes`, `Dynamics.IsCofinitelySensitiveWith`, `Dynamics.IsCofinitelySensitive`,
  with compact-metric independence proved in
  `Dynamics.equicontinuous_iff_of_compactSpace_topology_eq` and
  `Dynamics.isCofinitelySensitive_iff_of_compactSpace_topology_eq`.
- **Left shift action and Cantor metric**:
  `leftShift` / `addLeftShift`, `SymbolicDynamics.FullShift.Exhaustion`,
  `SymbolicDynamics.FullShift.Exhaustion.cantorDist`,
  `SymbolicDynamics.FullShift.Exhaustion.cantorMetricSpace`
  (`cantorMetricSpace_toTopologicalSpace`, `CompactSpace`),
  `SymbolicDynamics.FullShift.cylinder`.
- **`φ`-cellular automata and pullbacks**: `IsPhiCellularAutomaton` / `IsAddPhiCellularAutomaton`,
  `pullback`, `continuous_pullback`, `isPhiCellularAutomaton_pullback`.
- **Fixed identity coordinate and global non-transitivity**: `pullback_iterate_apply_one`,
  `not_isTopologicallyTransitive_pullback`, `not_isPosTopologicallyTransitive_pullback`.

### Section 3
- **Standard integer exhaustion**: `SymbolicDynamics.FullShift.Exhaustion.intStandard`
  ($E_0 = \emptyset$, $E_{n+1} = [-n, n]$) and `stdIntCantorMetricSpace`, reconciling
  Definition 2.6 ($E_0 = \emptyset$) with Section 3's $[-m, m]$ notation so that
  `ball_intStandard_eq_cylinder` gives $B_{2^{-\ell}}(x) = C([-\ell, \ell], x)$.
- **`\label{rem:integer-endomorphisms}`**: `intMulEnd`, `exists_unique_intMulEnd`,
  `pullback_intMulEnd_iterate`.
- **Coordinate reversal**: `intRev`, `intRevHomeomorph`, `intRev_eq_pullback_neg_one`,
  `isometry_intRev`.
- **`\label{rem:combinatorial-equicontinuity}`**: `mem_equicontinuousPts_intMulEnd_iff`.
- **`\label{rem:isometry-equicontinuous}` & `\label{prop:trivial-a-equicontinuous}`**:
  `Dynamics.isometry_equicontinuous`, `equicontinuous_pullback_intMulEnd_of_mem`.
- **`\label{prop:phi-a-cofinite-sensitive}` & `\label{cor:no-eq-points-Z}`**:
  `isCofinitelySensitiveWith_half_pullback_intMulEnd_of_not_mem`,
  `isCofinitelySensitive_pullback_intMulEnd_of_not_mem`,
  `equicontinuousPts_pullback_intMulEnd_eq_empty_of_not_mem`.
- **`\label{thm:Z-dichotomy}`**: `equicontinuous_pullback_intMulEnd_iff_not_isCofinitelySensitive`,
  `equicontinuous_pullback_intMulEnd_iff_mem`,
  `isCofinitelySensitive_pullback_intMulEnd_iff_not_mem`.
- **`\label{thm:Z-transitivity}` & `\label{cor:Z-mixing}`**: `addIdFiber`, `addRestrictPullback`,
  `forall_isPosTopologicallyTransitive_addRestrictPullback_intMulEnd_iff`,
  `forall_isTopologicallyTransitive_addRestrictPullback_intMulEnd_iff`,
  `forall_isTopologicallyMixing_addRestrictPullback_intMulEnd_iff` (and per-component variants).

### Section 4
- **`\label{def:eventually-periodic}`**: `IsPeriodicUnder`, `IsEventuallyPeriodicUnder`,
  `isEventuallyPeriodicUnder_iff_finite_orbit`, `isEventuallyPeriodicUnder_dichotomy`.
- **`\label{lem:eventual-periodic-contraction}`**:
  `forall_isEventuallyPeriodicUnder_iff_exists_exhaustion_contraction`.
- **`\label{thm:general-dichotomy}`**:
  `tfae_not_isEventuallyPeriodicUnder_equicontinuousPts_isCofinitelySensitive`,
  `equicontinuous_pullback_iff_forall_isEventuallyPeriodicUnder`,
  `equicontinuous_pullback_iff_not_isCofinitelySensitive`.
- **`\label{ex:matrix}`**: `exampleMatrix`, `exampleMatrix_det`, `isUnit_exampleMatrix_det`,
  `exampleMatrixAddEquiv`, `exampleMatrixMulHom`,
  `not_isEventuallyPeriodicUnder_exampleMatrixMulHom`,
  `isCofinitelySensitive_pullback_exampleMatrixMulHom`,
  `exists_exhaustion_isCofinitelySensitive_pullback_exampleMatrixMulHom`.
- **`\label{lem:finite-escape}`**: `forall_ne_one_not_isEventuallyPeriodicUnder_iff_finiteEscape`.
- **`\label{thm:general-mixing}`**: `idFiber`, `restrictPullback`,
  `isTopologicallyMixing_restrictPullback_iff`, `forall_isTopologicallyMixing_restrictPullback_iff`,
  `forall_isPosTopologicallyTransitive_restrictPullback_of_no_periodic`.
- **`\label{rem:mixing-vs-cofinite}`**: `sepGroup`, `sepEnd`,
  `not_isEventuallyPeriodicUnder_sepEnd`, `isPeriodicUnder_sepEnd_snd`,
  `isCofinitelySensitive_pullback_sepEnd`, `not_isTopologicallyMixing_restrictPullback_sepEnd`,
  `exists_exhaustion_isCofinitelySensitive_and_not_isTopologicallyMixing_sepEnd`.
- **`\label{rem:full-shift-symmetries}`**: `autPullbackHomeomorph` / `addAutPullbackHomeomorph`,
  `permPostHomeomorph`, and conjugacy invariance theorems for equicontinuity, sensitivity, cofinite
  sensitivity, positive topological transitivity, topological transitivity, and topological mixing.

### Section 5
- **Bernoulli measures and Borel $\sigma$-algebra**: `bernoulliMeasure`, `pmfOfPosReal`,
  `bernoulliMeasure_cylinder`, `borelSpace_pi_of_countable`.
- **`\label{thm:bernoulli-invariance}`**: `measurePreserving_pullback_bernoulli_iff`,
  `measurePreserving_pullback_bernoulli_ofReal_iff`.
- **Full-shift obstruction to ergodicity and mixing**: `not_ergodic_pullback_bernoulli`,
  `not_isWeaklyMixing_pullback_bernoulli`, `not_isStronglyMixing_pullback_bernoulli`.
- **`\label{lem:punctured-strong-mixing}`**: `PuncturedGroup`, `puncturedMap`,
  `isStronglyMixing_pullback_punctured_iff` (using `MeasureTheory.IsStronglyMixing`).
- **`\label{cor:punctured-ergodicity}`**: `ergodic_pullback_punctured`.
