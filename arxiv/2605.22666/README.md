# Formalization of `arXiv:2605.22666v1` — *Holographic Functions and Neural Networks*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Balázs Szegedy,
*Holographic functions and neural networks* (`arXiv:2605.22666v1`), proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero imported megatheorems and zero
open-conjecture hypotheses.

## Formalization Notes

All definitions, examples, lemmas, propositions, and theorems of `arXiv:2605.22666v1` are
formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no substantive mathematical divergences from the source preprint.

- **Positive-integer index conventions**: In the preprint, $\mathbb{N} = \{1, 2, \dots\}$ denotes
  positive integers, so ambient dimension $n \ge 1$ and sample count $k \ge 1$ are implicit in
  several statements (such as Theorem 1.8, Lemma 5.2, Proposition 5.3, and Proposition 7.2, where
  $k$ appears in denominators $e^{-r/k}$ and $1/k$). Because Lean's `ℕ` includes `0`, the
  formalized theorems carry explicit `0 < n` or `0 < k` hypotheses where mathematically required,
  while statements that naturally extend to `0` (or to arbitrary real $\varepsilon$, as in
  Proposition 4.2) are proved in that generality alongside specializations matching the paper's
  parameter ranges.

## Source & Attribution

- **Title**: *Holographic functions and neural networks*
- **Author**: Balázs Szegedy (Rényi Institute of Mathematics, Budapest, Hungary)
- **Copyright**: Copyright © 2026 Balázs Szegedy (retained under the Creative Commons license
  below)
- **Source**: [https://arxiv.org/abs/2605.22666](https://arxiv.org/abs/2605.22666)
  (`arXiv:2605.22666v1`, 2026-05-21; compiled LaTeX source in
  `holoarxiv.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed "as-is" without warranties or
  conditions of any kind (see Section 5 of `CC BY 4.0`,
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2605_22666/` and
  `Papers/arxiv_2605_22666.lean`, together with `README.md`, are an AI-generated
  formalization adapted from `arXiv:2605.22666v1`, translating its definitions, examples, lemmas,
  propositions, and theorems into machine-checked Lean 4. No endorsement by or affiliation with the
  original author is implied.

## Scope

- **Coverage**: All seven sections (Definitions 1.1, 1.3, 1.4, 1.5, 1.7, and 7.1, Remarks 1.2,
  1.6, 1.9, and 3.3, Examples 2.1–2.3, Lemmas 3.1, 4.1, 5.1, 5.2, and 6.1, Propositions 3.4, 4.2,
  5.3, and 7.2, and Theorems 1.8 and 3.2) of `arXiv:2605.22666v1`
  (`holoarxiv.tex`).
- **Standing index conventions**: In the preprint, $\mathbb{N} = \{1, 2, \dots\}$ denotes positive
  integers (e.g., positive ambient dimension $n \ge 1$ for $[n] = \{1, \dots, n\}$, noted explicitly
  in Section 5, and $k \ge 1$ in expressions such as $k e^{-r/k}$ and $\frac{1}{k}\sum_{i=1}^k \mu_i$
  in Section 7). Where positive dimension or positive sample count is mathematically used, Lean
  declarations carry explicit `0 < n` or `0 < k` hypotheses; results that extend naturally to `0`
  are proved for all `ℕ`.

## Mathematical Overview

For fuzzy Boolean functions $f : \{0, 1\}^n \to [0, 1]$, the paper introduces and proves the
dimension-independent qualitative equivalence of three notions of bounded complexity:

1. **Holographic recoverability (`Defs.lean`, `IdenticalSampling.lean`)**:
   - `BooleanFunction.IsHolographic k ε f` models $(k, \varepsilon)$-holography via independent
     coordinate samples drawn from product probability measures `MeasureTheory.Measure.pi μ` on
     `Fin k → Fin n` and $[0, 1]$-valued test functions `fs`, accompanied by an equivalence
     theorem (`isHolographic_iff_forall_iIndepFun`) to arbitrary probability spaces carrying
     independent coordinate random variables (`ProbabilityTheory.iIndepFun`, `HasLaw`).
   - Section 7 (`IdenticalSampling.lean`) establishes Proposition 7.2
     (`IsHolographic.isIdSampledHolographic_of_exp_le`,
     `IsHolographic.isIdSampledHolographic_of_log_le`, and
     `qualitativelyEquivalent_isIdSampledHolographic_isHolographic`), showing via a hidden-label
     coupon-collector coupling and Bayes posterior averaging that non-identical coordinate sampling
     and single-measure i.i.d. sampling (`IsIdSampledHolographic`) are qualitatively equivalent.

2. **Simultaneous weak box regularity & polynomial structure (`BoxRegularity.lean`, `HoloToPoly.lean`)**:
   - `BoxRegularity.lean` defines the $k$-fold product box norm `MeasureTheory.boxNormProd` and
     product-partition conditional expectation `MeasureTheory.prodCondExp` on arbitrary finite
     measure spaces, proving the Frieze–Kannan energy-increment refinement Lemma 6.1
     (`exists_finpartition_le_boxNormProd_sub_prodCondExp_le`) with bound
     $M_0 2^{k \lceil t \eta^{-2} \rceil}$ and deducing Theorem 3.2
     (`exists_partition_stepArray_box_approx`).
   - `HoloToPoly.lean` proves Lemma 3.1 (`norm_sub_holographicAvgTest_le_two_mul`, plus the
     coordinate-sensitivity obstruction `exists_coord_maxSensitivity_le_of_isHolographic`) and
     combines test averaging with simultaneous box regularity of the $2^k$ pattern arrays to prove
     Proposition 3.4 (`IsHolographic.hasPolynomialProperty`,
     `exists_hasPolynomialProperty_of_isHolographic`): every $(k, \varepsilon)$-holographic fuzzy
     Boolean function has the $(K_1(k, \varepsilon), 3\varepsilon)$-polynomial property in boundedly
     many $\ell^1$-bounded coordinate linear forms (`HasPolynomialProperty`).

3. **Exact polynomial realization & bounded Lipschitz neural networks (`PolyToNN.lean`)**:
   - `NeuralNetwork.NeuralDAG` models arbitrary finite directed acyclic computational graphs with
     $n$ coordinate inputs, neuron-dependent Lipschitz $[0, 1]$-valued activations, and incoming
     affine $\ell^1$-norm bounds (`HasComplexityLe`).
   - Using 4-neuron polarization multiplication modules (`addMulModule`), monomial chains
     (`monomialDAG`), and parallel monomial assembly (`polyDAG`), `PolyToNN.lean` proves Lemma 4.1
     (`exists_neuralDAG_evalReal_eq_clipIcc_mvPolynomial`) and composes with affine input scaling to
     prove Proposition 4.2 (`exists_hasBoundedNNProperty_of_hasPolynomialProperty`).

4. **Network sampling, cyclic equivalence & examples (`AffineSampling.lean`, `NNToHolo.lean`, `Examples.lean`, `MainTheorem.lean`)**:
   - `AffineSampling.lean` derives two-sided Hoeffding concentration bounds from sub-Gaussian moment
     generating functions and proves Lemma 5.1 (`exists_affine_sampling_estimator`).
   - `NNToHolo.lean` inducts along a topological ordering of `NeuralDAG` to prove Lemma 5.2
     (`exists_network_sampling_reconstruction`) and Proposition 5.3
     (`HasBoundedNNProperty.isHolographic`, `exists_isHolographic_of_hasBoundedNNProperty`).
   - `Examples.lean` formalizes weighted coordinate averages (Example 2.1), small juntas under both
     Dirac and i.i.d. coupon-collector sampling (Example 2.2), and the sharp parity obstruction
     `not_isHolographic_parityFun` for $k < n$ and $\varepsilon < 1 / 2$ (Example 2.3).
   - `MainTheorem.lean` assembles Theorem 1.8 (`holographic_polynomial_neural_main`), all pairwise
     qualitative equivalences, the nonlinear symmetric family `squaredAvgFun`, and end-to-end
     dimension-growing lower bounds against bounded polynomial and neural-network approximations of
     parity (`exists_not_hasBoundedNNProperty_parityFun`,
     `exists_not_hasPolynomialProperty_parityFun`).

## Section-to-Module Mapping

| Source Item (`holoarxiv.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Defs. 1.1, 1.3, 1.4, 1.5, 1.7 & Rems. 1.2, 1.6, 1.9 | `Defs.lean` | `IsFuzzyBoolean`, `IsHolographic`, `isHolographic_iff_forall_iIndepFun`, `QualitativelyImplies`, `QualitativelyEquivalent`, `mvPolyL1Norm`, `HasPolynomialProperty`, `NeuralDAG`, `NeuralDAG.HasComplexityLe`, `HasBoundedNNProperty` |
| Sec. 1, Theorem 1.8 | `MainTheorem.lean` | `qualitativelyEquivalent_isHolographic_hasPolynomialProperty`, `qualitativelyEquivalent_hasPolynomialProperty_hasBoundedNNProperty`, `qualitativelyEquivalent_isHolographic_hasBoundedNNProperty`, `holographic_polynomial_neural_main` |
| Sec. 2, Examples 2.1, 2.2, 2.3 | `Examples.lean`, `HoloToPoly.lean` | `weightedCoordAvg`, `isIdSampledHolographic_weightedCoordAvg`, `DependsOnCoords.isHolographic`, `DependsOnCoords.isIdSampledHolographic`, `parityFun`, `not_isHolographic_parityFun`, `exists_coord_maxSensitivity_le_of_isHolographic` |
| Sec. 3, Lemma 3.1 & Prop. 3.4 | `HoloToPoly.lean` | `holographicAvgTest`, `abs_sub_holographicAvgTest_le_two_mul`, `norm_sub_holographicAvgTest_le_two_mul`, `holoPolyBound`, `IsHolographic.hasPolynomialProperty`, `exists_hasPolynomialProperty_of_isHolographic` |
| Sec. 3, Theorem 3.2 & Remark 3.3 | `BoxRegularity.lean` | `boxRegularityBound`, `exists_partition_stepArray_box_approx` |
| Sec. 4, Lemma 4.1 & Prop. 4.2 | `PolyToNN.lean` | `NeuralDAG.addMulModule`, `monomialDAG`, `polyDAG`, `exists_neuralDAG_evalReal_eq_clipIcc_mvPolynomial`, `NeuralDAG.compFirstLayer`, `rescaleMvPoly`, `exists_hasBoundedNNProperty_of_hasPolynomialProperty` |
| Sec. 5, Lemma 5.1 | `AffineSampling.lean` | `one_sub_le_measureReal_abs_inv_mul_sum_sub_le_of_mem_Icc`, `affineSampleCount`, `exists_affine_sampling_estimator`, `exists_fixed_affine_sampling_estimator` |
| Sec. 5, Lemma 5.2 & Prop. 5.3 | `NNToHolo.lean` | `sampleNetworkBound`, `NeuralDAG.HasComplexityLe.exists_sampling_reconstruction`, `exists_network_sampling_reconstruction`, `HasBoundedNNProperty.isHolographic`, `exists_isHolographic_of_hasBoundedNNProperty` |
| Sec. 6, Lemma 6.1 | `BoxRegularity.lean` | `boxIntegralProd`, `boxNormProd`, `prodCondExp`, `weakBoxBound`, `exists_finpartition_le_boxNormProd_sub_prodCondExp_le` |
| Sec. 7, Def. 7.1 & Prop. 7.2 | `Defs.lean`, `IdenticalSampling.lean` | `IsIdSampledHolographic`, `holographicAvgMeasure`, `holographicPosteriorTest`, `IsHolographic.isIdSampledHolographic_of_exp_le`, `IsHolographic.isIdSampledHolographic_of_log_le`, `qualitativelyEquivalent_isIdSampledHolographic_isHolographic` |

## Module Breakdown

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_22666.lean` | Top-level paper umbrella re-exporting all modules |
| `Papers/arxiv_2605_22666/Defs.lean` | Core carriers, holography, qualitative equivalence, polynomial property, and `NeuralDAG` |
| `Papers/arxiv_2605_22666/AffineSampling.lean` | Sub-Gaussian Hoeffding bounds and Lemma 5.1 |
| `Papers/arxiv_2605_22666/BoxRegularity.lean` | Box norm, partition conditional expectation, Lemma 6.1, and Theorem 3.2 |
| `Papers/arxiv_2605_22666/Examples.lean` | Weighted averages, juntas, and parity non-holography (Section 2) |
| `Papers/arxiv_2605_22666/HoloToPoly.lean` | Test averaging (Lemma 3.1) and holography to polynomials (Proposition 3.4) |
| `Papers/arxiv_2605_22666/PolyToNN.lean` | Exact polynomial realization (Lemma 4.1) and polynomials to neural networks (Proposition 4.2) |
| `Papers/arxiv_2605_22666/NNToHolo.lean` | Network sampling (Lemma 5.2) and neural networks to holography (Proposition 5.3) |
| `Papers/arxiv_2605_22666/IdenticalSampling.lean` | Equivalence of identical and non-identical sampling (Proposition 7.2) |
| `Papers/arxiv_2605_22666/MainTheorem.lean` | Main qualitative equivalence theorem (Theorem 1.8), `squaredAvgFun`, and parity transfer |
