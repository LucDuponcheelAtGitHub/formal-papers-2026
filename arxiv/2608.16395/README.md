# Operator Systems in Duality (`arXiv:2608.16395v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of **Markus Dannemüller** and **Tim Netzer**,
*Operator Systems in Duality* (`arXiv:2608.16395v1`, `math.OA`, 2026).

Every definition, lemma, proposition, theorem, corollary, remark, and counterexample in the paper
is formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms and zero `sorry`s (see
[Formalization Notes](#formalization-notes)).

## Overview

Given real vector spaces $V$ and $W$ forming a dual pair under a non-degenerate bilinear pairing
$\langle \cdot, \cdot \rangle : V \times W \to \mathbb{R}$, Dannemüller and Netzer introduce a
notion of **operator systems in duality**: operator system structures
$\mathcal{C} = (C_n)_{n \ge 1}$ on $V$ and $\mathcal{D} = (D_n)_{n \ge 1}$ on $W$ such that at
every matrix level $n \ge 1$, the cones $C_n \subseteq \mathrm{Her}_n(V)$ and
$D_n \subseteq \mathrm{Her}_n(W)$ form a conic pairing under the induced matrix pairing
$\langle A, B \rangle_n = \sum_{i,j=1}^n \langle A_{ij}, B_{ji} \rangle$ (equivalently, each cone
is closed in the weak topology and equals the dual cone of the other).

This formalization covers all four sections of the paper:

1. **Section 2 — Conic & Operator System Duality**: dual pairs, weak topologies, dual cones, the
   Hahn–Banach bipolar theorem, Archimedean order-unit spaces in conic duality (Lemmas 2.1–2.2),
   conjugation invariance of dual matrix cones (Lemma 2.3), operator systems in duality
   (Definition 2.4), symmetry, and complete positivity of adjoint maps.
2. **Section 3 — Constructions, Examples & Obstructions**:
   - Finite-dimensional dual operator systems on $V'$ (Section 3.1);
   - Self-duality of $\mathcal{B}(\mathcal{H})_{\mathrm{sa}}$ for separable Hilbert spaces
     $\mathcal{H}$ via weighted Hilbert–Schmidt pairings (Theorem 3.1);
   - Self-duality of unital $C^*$-algebras with a faithful tracial state, instantiated to
     $\mathrm{Mat}_d(C(X))$, reduced group $C^*$-algebras $C^*_r(G)$, and irrational rotation
     $C^*$-algebras $\mathcal{A}_\theta$ (Theorem 3.2);
   - Subspace/quotient duality for operator subsystems (Lemma 3.3, Theorem 3.4) and existence of
     duals for operator systems admitting separable or tracial $C^*$-covers/$C^*$-envelopes
     (Remark 3.5, Corollary 3.6);
   - Minimal and maximal operator system tensor products in duality (Lemma 3.7, Proposition 3.8,
     Theorem 3.9);
   - Two infinite-dimensional counterexamples in Section 3.6: $C([0,1])$ is in duality both with
     itself and with $L^\infty([0,1])$ without the two duals being completely order isomorphic, and
     the maximal/minimal operator systems over the square cone in $\mathbb{R}^3$ stand in duality
     even though their $C^*$-envelopes are finite-dimensional ($\mathbb{C}^4$) vs.
     infinite-dimensional and hence cannot form a dual pair;
   - Non-existence of any dual operator system for $\mathcal{B}(\mathcal{H})$ when $\mathcal{H}$ is
     non-separable (Lemma 3.10, Corollary 3.11).
3. **Section 4 — Applications**:
   - Duality between $d$-maximality and $d$-minimality (Remark 4.1, Theorem 4.2, Corollary 4.3);
   - Continuous and ultraweakly closed concrete Hilbert-space realizations (Lemma 4.4,
     Proposition 4.5, Theorem 4.6, Remark 4.7, Proposition 4.8).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_16395.lean` | Root umbrella module re-exporting all 17 submodules |
| `Papers/arxiv_2608_16395/ConicDuality.lean` | Section 2.1 (dual pairs, weak topology, bipolar theorem, conic pairings) & Lemma 3.3 |
| `Papers/arxiv_2608_16395/OrderUnitAndOperatorSystem.lean` | Section 2.2 (Archimedean order-unit spaces, Lemmas 2.1–2.3, Definition 2.4, CP adjoints) |
| `Papers/arxiv_2608_16395/BoundedOperatorSystem.lean` | Concrete operator system $\mathcal{B}(\mathcal{H})_{\mathrm{sa}}$, $\ell^2$-sums of matrix algebras, block embeddings |
| `Papers/arxiv_2608_16395/FiniteDimDuality.lean` | Section 3.1 (finite-dimensional dual operator systems on $V'$) |
| `Papers/arxiv_2608_16395/BoundedOperatorsDuality.lean` | Section 3.2, Theorem 3.1 (self-duality of $\mathcal{B}(\mathcal{H})$ for separable $\mathcal{H}$) |
| `Papers/arxiv_2608_16395/FiniteDimAndCStarDuality.lean` | Section 3.3, Theorem 3.2 (tracial $C^*$-algebra self-duality, $\mathrm{Mat}_d(C(X))$, $C^*_r(G)$, $\mathcal{A}_\theta$) |
| `Papers/arxiv_2608_16395/SubsystemsAndQuotients.lean` | Section 3.4, Theorem 3.4 (subspace/quotient operator system duality) |
| `Papers/arxiv_2608_16395/SeparableEmbeddingDuality.lean` | Section 3.4, Remark 3.5 & Corollary 3.6 ($C^*$-covers, $C^*$-envelopes, separable/tracial embeddings) |
| `Papers/arxiv_2608_16395/TensorProductsAndMaximality.lean` | Section 3.5 (Lemma 3.7, Proposition 3.8, Theorem 3.9) & Section 4.1 (Theorem 4.2, abstract Corollary 4.3) |
| `Papers/arxiv_2608_16395/MaximalityCharacterizations.lean` | Section 4.1, Remark 4.1 (`↔` morphism characterizations) & concrete Corollary 4.3 |
| `Papers/arxiv_2608_16395/HilbertSpaceDuality.lean` | Section 3.6, Example 1 ($C([0,1])$ in duality with itself and with $L^\infty([0,1])$, non-isomorphism) |
| `Papers/arxiv_2608_16395/SquareConeCounterexample.lean` | Section 3.6, Example 2, Part 1 (square cone in $\mathbb{R}^3$, duality, finite-dim $C^*$-envelope $\mathbb{C}^4$) |
| `Papers/arxiv_2608_16395/SquareConeNoFiniteDim.lean` | Section 3.6, Example 2, Part 2 (no finite-dim realization of dual, incompatible $C^*$-envelopes) |
| `Papers/arxiv_2608_16395/NonSeparableNoDual.lean` | Section 3.7, Lemma 3.10 & Corollary 3.11 (non-separable $\mathcal{B}(\mathcal{H})$ has no dual) |
| `Papers/arxiv_2608_16395/Realizations.lean` | Section 4.2, Lemma 4.4 (order-unit norms, completeness, finite-dimensionality of weak-to-norm continuous maps, matrix & $\ell^\infty$ operator systems) |
| `Papers/arxiv_2608_16395/ProductRealizations.lean` | Section 4.2, Proposition 4.5 (weakly continuous realizations into $\prod_i^{\ell^\infty} \mathrm{Her}_{m_i}(\mathbb{C})$) |
| `Papers/arxiv_2608_16395/WeakStarRealizations.lean` | Section 4.2, Theorem 4.6, Remark 4.7 & Proposition 4.8 (ultraweakly closed realizations) |

## TeX-to-Lean Declaration Inventory

All declarations below reside in `namespace Papers.arxiv_2608_16395`.

| Paper Reference (`duality.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| §2.1 Dual pairs & dimension equality | `IsDualPair`, `IsDualPair.symm`, `isDualPair_eval`, `finiteDimensional_right_of_isDualPair`, `finrank_eq_of_isDualPair`, `dualEquiv_of_isDualPair` | `ConicDuality.lean` |
| §2.1 Weak topology & continuous functionals | `toWeakBilin`, `existsUnique_of_continuous_weakBilin`, `weakDualMap`, `continuous_weakDualMap` | `ConicDuality.lean` |
| §2.1 Dual cones, bipolar theorem & conic pairings | `dual_dual_flip_eq_closure`, `IsConicPairing`, `IsConicPairing.symm`, `IsConicPairing.isClosed_left`, `isConicPairing_iff_isClosed`, `map_cone_le_iff_weakDualMap_le` | `ConicDuality.lean` |
| §2.2 Archimedean order-unit spaces | `IsSalientCone`, `IsOrderUnit`, `ArchimedeanOrderUnitSpace`, `orderUnitNorm`, `orderUnitSeminorm` | `OrderUnitAndOperatorSystem.lean` |
| **Lemma 2.1** | `orderUnitNorm_abs_pairing_le`, `exists_lipschitz_pairing_orderUnitNorm`, `continuous_toWeakBilin_withOrderTopology`, `orderTopology_le_weakBilin` | `OrderUnitAndOperatorSystem.lean` |
| **Lemma 2.2** | `salient_of_isConicPairing_of_orderUnit` | `OrderUnitAndOperatorSystem.lean` |
| §2.2 Matrix spaces & abstract operator systems | `HerMat`, `HerSpace`, `herTracePairing`, `matrixDualPairing`, `isDualPair_matrixDualPairing`, `conjHerSpace`, `herUnit`, `ampMap`, `OperatorSystem` | `OrderUnitAndOperatorSystem.lean` |
| **Lemma 2.3** | `dual_cone_conj_closed` | `OrderUnitAndOperatorSystem.lean` |
| **Definition 2.4** & §2.2 symmetry / CP adjoints | `OperatorSystemDuality`, `OperatorSystemDuality.symm`, `OperatorSystem.IsUnital`, `OperatorSystem.IsMPositive`, `OperatorSystem.IsCompletelyPositive` | `OrderUnitAndOperatorSystem.lean` |
| §3.1 Finite-dimensional dual operator systems | `dualOperatorSystemFiniteDim`, `exists_operatorSystemDuality_of_finiteDimensional`, `operatorSystemDuality_herMatOperatorSystem_self` | `FiniteDimDuality.lean`, `MaximalityCharacterizations.lean` |
| **Theorem 3.1** | `boundedOperatorsOpSys`, `boundedOperatorsOpSys_cone_eq_cstarOpSys_cone`, `operatorSystemDuality_boundedOperators_self` | `BoundedOperatorSystem.lean`, `BoundedOperatorsDuality.lean` |
| **Theorem 3.2** & §3.3 examples | `cstarOpSys`, `IsFaithfulTracialState`, `tracialPairing`, `operatorSystemDuality_cstarAlgebra_self`, `operatorSystemDuality_matrixContinuous_self`, `operatorSystemDuality_reducedGroupCStar_self`, `operatorSystemDuality_irrationalRotationCStar_self` | `FiniteDimAndCStarDuality.lean` |
| **Lemma 3.3** | `inducedSubspacePairing`, `isDualPair_inducedSubspacePairing`, `isConicPairing_comap_closure_map`, `inducedQuotientPairing`, `isDualPair_inducedQuotientPairing`, `isInducing_toWeakBilin_inducedSubspacePairing`, `isQuotientMap_toWeakBilin_inducedQuotientPairing` | `ConicDuality.lean` |
| **Theorem 3.4** | `OperatorSystem.comap`, `OperatorSystem.quotientDual`, `OperatorSystem.quotient`, `OperatorSystem.quotient_cone_eq_quotientTopology_closure`, `operatorSystemDuality_comap_quotientDual`, `operatorSystemDuality_quotient`, `operatorSystemDuality_annihilator_quotient` | `SubsystemsAndQuotients.lean` |
| **Remark 3.5** | `exists_operatorSystemDuality_of_embed_matrixContinuous` | `SeparableEmbeddingDuality.lean` |
| **Corollary 3.6** | `OperatorSystem.IsCStarCover`, `OperatorSystem.IsCStarEnvelope`, `exists_faithful_rep_separableSpace_of_separable_cstarAlgebra`, `exists_operatorSystemDuality_of_embed_cstarAlgebra_tracial`, `exists_operatorSystemDuality_of_embed_separable_cstarAlgebra`, `exists_operatorSystemDuality_of_embed_separable_or_tracial`, `exists_operatorSystemDuality_of_cstarCover_separable_or_tracial`, `exists_operatorSystemDuality_of_cstarEnvelope_separable_or_tracial` | `SeparableEmbeddingDuality.lean` |
| **Lemma 3.7** | `kronecker_pairing_posSemidef` | `TensorProductsAndMaximality.lean` |
| **Proposition 3.8** | `minTensorCone_le_maxTensorCone` | `TensorProductsAndMaximality.lean` |
| **Theorem 3.9** | `minTensorOpSys`, `maxTensorOpSys`, `operatorSystemDuality_minTensor_maxTensor` | `TensorProductsAndMaximality.lean` |
| §3.6 Example 1: $C([0,1])$ vs. $L^\infty([0,1])$ | `unitIntervalOpSys`, `linftyUnitIntervalOpSys`, `unitIntervalIntegralPairing`, `operatorSystemDuality_continuousUnitInterval_self`, `operatorSystemDuality_continuousUnitInterval_linftyUnitInterval`, `not_exists_completeOrderIso_continuousUnitInterval_linftyUnitInterval` | `HilbertSpaceDuality.lean` |
| §3.6 Example 2: Square cone in $\mathbb{R}^3$ | `squareCone`, `squareDualCone`, `squareDualToSquareEquiv_mem_iff`, `squareMaxOpSys`, `squareDualMinOpSys`, `squareConeDuality`, `isDMaximal_squareMaxOpSys`, `isDMinimal_squareDualMinOpSys`, `squareMaxOpSys_isCStarEnvelope_fin4`, `finiteDimensional_of_isCStarEnvelope_squareMaxOpSys`, `not_exists_completeOrderEmbedding_squareDualMinOpSys_herMat`, `not_exists_completeOrderEmbedding_squareDualMinOpSys_finiteDim_cstar`, `infiniteDimensional_of_isCStarCover_squareDualMinOpSys`, `infiniteDimensional_of_isCStarEnvelope_squareDualMinOpSys`, `not_isDualPair_cstarEnvelopes_squareCone` | `SquareConeCounterexample.lean`, `SquareConeNoFiniteDim.lean` |
| **Lemma 3.10** | `IsFaithfulState`, `exists_faithful_state_of_isConicPairing` | `NonSeparableNoDual.lean` |
| **Corollary 3.11** | `not_exists_faithful_state_boundedOperators`, `not_exists_operatorSystemDuality_boundedOperators_of_not_separableSpace` | `NonSeparableNoDual.lean` |
| **Remark 4.1** | `IsDMaximal`, `IsDMinimal`, `isDMaximal_iff_forall_herMat_isCompletelyPositive_of_isMPositive`, `isDMaximal_iff_forall_isCompletelyPositive_of_isMPositive`, `isDMinimal_iff_forall_herMat_cp_of_weak_continuous_isMPositive`, `isDMinimal_iff_forall_cp_of_weak_continuous_isMPositive` | `TensorProductsAndMaximality.lean`, `MaximalityCharacterizations.lean` |
| **Theorem 4.2** | `isDMaximal_iff_isDMinimal` | `TensorProductsAndMaximality.lean` |
| **Corollary 4.3** | `isDMaximal_iff_isDMinimal_selfDual`, `exists_selfDual_and_isDMaximal_iff_isDMinimal_boundedOperators`, `exists_selfDual_and_isDMaximal_iff_isDMinimal_cstarAlgebra` | `TensorProductsAndMaximality.lean`, `MaximalityCharacterizations.lean` |
| **Lemma 4.4** | `finiteDimensional_range_of_weak_to_norm_continuous`, `finiteDimensional_of_weak_to_norm_continuous_injective` | `Realizations.lean` |
| **Proposition 4.5** | `ellInftyHerMatOperatorSystem`, `exists_weak_continuous_ellInfty_matrix_realization` | `Realizations.lean`, `ProductRealizations.lean` |
| **Theorem 4.6** | `blockDiagLinear_isCompleteOrderEmbedding`, `exists_ultraweak_closed_realization` | `BoundedOperatorSystem.lean`, `WeakStarRealizations.lean` |
| **Proposition 4.8** | `isCompact_operatorSystemQuotient_orderUnitBall`, `exists_ultraweak_closed_realization_operatorSystemQuotient`, `isCompact_quotient_orderUnitBall`, `exists_ultraweak_closed_realization_quotient` | `WeakStarRealizations.lean` |

## Formalization Notes

All 19 theorems, propositions, lemmas, and corollaries in the paper (along with finite-dimensional
duals, remarks, and both Section 3.6 counterexamples) are formalized faithfully without substantive
modifications. The only implicit convention made explicit in Lean is in **Lemma 3.10**
(`exists_faithful_state_of_isConicPairing`), which includes `[Nontrivial V]` so that $e_V \neq 0$
and a normalized state $\varphi(e_V) = 1$ exists (standard non-degeneracy convention for order-unit
spaces).

## Source & Attribution

- **Title**: *Operator Systems in Duality*
- **Author(s)**: Markus Dannemüller, Tim Netzer
- **Copyright**: Copyright © 2026 Markus Dannemüller, Tim Netzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16395 (`arXiv:2608.16395v1`); arXiv math.OA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
