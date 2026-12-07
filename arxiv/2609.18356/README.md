# Pathology-Free Real-Space Renormalization Group Theory on an Inverse Limit Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2609.18356v1`:

> Fabio Arz, *Pathology-Free Real-Space Renormalization Group Theory on an Inverse Limit Space*, `arXiv:2609.18356v1` (`math-ph`, 2026).

## Formalization Notes

Paper: Fabio Arz, *Pathology-Free Real-Space Renormalization Group Theory on an Inverse Limit Space*, `arXiv:2609.18356v1` (`math-ph`, 2026).

None.

## Source & Attribution

- **Title**: *Pathology-Free Real-Space Renormalization Group Theory on an Inverse Limit Space*
- **Author(s)**: Fabio Arz
- **Copyright**: Copyright © 2026 Fabio Arz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18356 (`arXiv:2609.18356v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration in this directory is scoped inside `namespace Papers.arxiv_2609_18356` and exported via `Papers/arxiv_2609_18356.lean`.
- **Conditional result on the paper's open conjecture**: Conjecture 2.9 in Section 2.1 of `arXiv:2609.18356v1` is an open conjecture proposed by the author. It is formalized as the explicit `Prop` definition `InfiniteLatticeTower.ArzConjecture1` in `InteractionDefectAndConjecture.lean`, and Corollary 2.10 (`InfiniteLatticeTower.corollary_2_10`) takes `(hconj : L.ArzConjecture1)` as an explicit hypothesis. The underlying analytical implication from finite-volume defect decay to inverse-limit RGT evaluation (`InfiniteLatticeTower.corollary_2_10_of_approx`) and all other theorems, propositions, lemmas, corollaries, and examples of `arXiv:2609.18356v1` are proved without open-conjecture hypotheses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `GraphCoverings.lean` | Multigraph homomorphisms (`GraphHom`), graph isomorphisms as bijective homomorphisms (`isoEquivBijectiveGraphHom`), vertex boundaries (`vertexBoundary`), shortest-path and set distances (`graphDist`, `setDist`, `graphDiam`), multigraph coverings (`GraphCovering`), deck transformations (`deckSubgroup`), and projectable automorphisms (`projectableAutQuotientEmbedding`) |
| `FundamentalDomains.lean` | Fundamental domains (`FundamentalDomain`, `FundamentalDomainPartition`), Example 1.4 (`intLineGraph`, `zmod4CycleGraph`, `example_1_4`), and Proposition 1.5 (`proposition_1_5`: partitioning any finite covering of a connected finite base graph into `d` disjoint fundamental domains) |
| `IsingFiniteGraphs.lean` | Ising spin configurations (`SpinConfig`), spatial-spin symmetries (`SpinSymmetry`), `S`-invariant Hamiltonians (`InvariantHamiltonian`) and positive distributions (`PositiveInvariantPMF`), smooth Boltzmann correspondence `𝒱 / ℝ ≃ 𝒫_+` (`boltzmannQuotientEquiv`, `contDiff_boltzmannQuotientEquiv_toReal`, `contDiffOn_negLogQuotient`), normalized `ℤ₂`-covariant block-spin rules (`BlockRule`, `majorityRule`), finite-volume RGT `R_n` (`finiteRGT`), and Lemma 2.3 (`lemma_2_3`) |
| `InverseLimitRGT.lean` | Convergence from summable consecutive differences (`lemma_2_2`, `lemma_2_2_euclidean`), covering RGT towers (`CoveringRGTTower`), inverse-limit Hamiltonian space `𝒱_∞` (`InverseLimitSpace`), RGT domain `𝒟(R)` (`RGTDomain`), defect telescope (`defect`, `lemma_2_4`), physical subspace `𝒱_phys ⊆ 𝒟(R)` (`PhysicalSubspace`, `theorem_2_5`), invariance `R(𝒱_phys) ⊆ 𝒱_phys` (`theorem_2_6`, `limitRGT`), and energy-density norm `b`-Lipschitz continuity (`energyDensityNorm`, `theorem_2_7_lipschitz`, `theorem_2_7`) |
| `SemigroupCompatibility.lean` | Iterated block-spin RGTs (`iteratedLevelRGT`) and `k`-step semigroup compatibility `(R^[k] H)_m = lim_{d → ∞} ω_{m+d, m} (R_{m+d+1} ⋯ R_{m+d+k} H_{m+d+k})` on `𝒱_phys` (`theorem_2_11`) |
| `QuotientAndCumulants.lean` | Quotient space `𝒱̂ = 𝒱_phys / ℝ` (`QuotientVPhys`, `quotientLimitRGT`), unique norm-minimizing canonical representative `H_* ∈ [H]` (`canonicalRep`, `lemma_3_1`), quotient `b`-Lipschitz continuity (`corollary_3_2_lipschitz`, `corollary_3_2`), kernel sum rule (`lemma_3_3`), conditional block-spin measure (`kernelCondPMF`), cumulant-generating decomposition (`normProj_levelRGT_eq_sub_cgf`), and convergent local cumulant Taylor series (`hasSum_normProj_levelRGT_cumulant`, `taylor_normProj_levelRGT_cumulant`) |
| `InfiniteLatticeInteractions.lean` | Infinite-lattice covering towers (`InfiniteLatticeTower`), absolutely summable interactions `Φ ∈ ℬ¹` (`Interaction`, `Interaction.IsAbsSummable`, `Interaction.HasLinearDiamDecay`), deck-transformation orbit projections (`deckSetoidFor`, `InfiniteLatticeTower.interactionLevelHamiltonian`), and inverse-limit embedding `Φ ↦ H^Φ ∈ 𝒱_∞` (`InfiniteLatticeTower.interactionHamiltonian`) |
| `InteractionDefectAndConjecture.lean` | Boundary-localized defect bound and proof of Proposition 2.8 (`InfiniteLatticeTower.proposition_2_8`), DLR Gibbs measures (`InfiniteLatticeTower.IsDLRGibbsMeasure`, `InfiniteLatticeTower.IsDLRRenormalizedInteraction`), open Conjecture 2.9 (`InfiniteLatticeTower.ArzConjecture1`), and conditional Corollary 2.10 (`InfiniteLatticeTower.corollary_2_10_of_approx`, `InfiniteLatticeTower.corollary_2_10`) |
| `SquareLatticeTower.lean` | Explicit 2D square lattice tower `Λ_∞ = ℤ × ℤ` covering `Λ_n = (ZMod (2^(n+1)))²` with `2 × 2` blocks (`b = 4`) and `majorityRule 4` (`squareLatticeCoveringTower`, `squareLatticeInfiniteTower`), verifying Example 2.1 (`example_2_1`, including the `16 → 4` coarse-graining geometry of Figure 1) |
| `SquareLatticeIsing.lean` | Nearest-neighbor 2D Ising interaction `Φ_J` on `ℤ × ℤ` (`ising2DInteraction`), verification of `Φ_J ∈ ℬ¹` and linear diameter decay (`hasLinearDiamDecay_ising2DInteraction`), embedding `H^{Φ_J} ∈ 𝒱_phys` (`ising2DPhysical`), periodic-torus Hamiltonian formula (`ising2DPhysical_level_eq`), and exact norms `‖H^{Φ_J}‖ = ‖[H^{Φ_J}]‖_{𝒱̂} = 2 |J|` (`norm_ising2DPhysical`, `norm_quotient_ising2DPhysical`, `quotient_ising2DPhysical_ne_zero`) |

## Source Correspondence Summary

| Paper Item (`arXiv:2609.18356v1`) | Lean Declaration(s) in `Papers.arxiv_2609_18356` |
|:--- |:--- |
| Section 1.1: Graph homomorphisms, coverings, fundamental domains | `GraphHom`, `GraphCovering`, `deckSubgroup`, `projectableAutQuotientEmbedding`, `FundamentalDomain`, `FundamentalDomainPartition` |
| Example 1.4: Covering `ℤ → C_4` and fundamental domains | `intLineGraph`, `zmod4CycleGraph`, `example_1_4` |
| Proposition 1.5: Partition of finite covering into `d` fundamental domains | `proposition_1_5`, `card_vertexSet_eq_mul_of_covering`, `exists_fundamentalDomainPartition` |
| Section 1.1.1: Ising symmetries & smooth Boltzmann bijection `𝒱 / ℝ ≃ 𝒫_+` | `SpinSymmetry`, `boltzmannQuotientEquiv`, `contDiff_boltzmannQuotientEquiv_toReal`, `contDiffOn_negLogQuotient` |
| Example 2.1 & Figure 1: `2 × 2` majority-rule tower on `ℤ²` and `16 → 4` torus | `squareLatticeCoveringTower`, `squareLatticeInfiniteTower`, `example_2_1`, `ising2DPhysical` |
| Lemma 2.2: Cauchy convergence from summable consecutive differences `∑_n ‖a_{n+1} - a_n‖ < ∞` | `lemma_2_2`, `lemma_2_2_euclidean` |
| Lemma 2.3: `‖R_n G_n - R_n H_n‖_∞ ≤ ‖G_n - H_n‖_∞` | `lemma_2_3` |
| Lemma 2.4: Defect bound `‖ω_{n-1,m} R_n H_n - R_{m+1} H_{m+1}‖_∞` | `CoveringRGTTower.lemma_2_4` |
| Theorem 2.5: `𝒱_phys ⊆ 𝒟(R)` | `CoveringRGTTower.theorem_2_5` |
| Theorem 2.6: Invariance `R(𝒱_phys) ⊆ 𝒱_phys` | `CoveringRGTTower.theorem_2_6_bound`, `CoveringRGTTower.theorem_2_6`, `CoveringRGTTower.limitRGT` |
| Theorem 2.7: `b`-Lipschitz continuity of `R : 𝒱_phys → 𝒱_phys` | `CoveringRGTTower.theorem_2_7_lipschitz`, `CoveringRGTTower.theorem_2_7` |
| Proposition 2.8: Linear diameter decay implies `H^Φ ∈ 𝒱_phys` | `InfiniteLatticeTower.proposition_2_8` |
| Conjecture 2.9: DLR vs. finite-volume RGT compatibility | `InfiniteLatticeTower.ArzConjecture1` |
| Corollary 2.10: Conditional compatibility `R H^Φ = H^{Φ'}` and `R [H^Φ] = [H^{Φ₀}]` | `InfiniteLatticeTower.corollary_2_10_of_approx`, `InfiniteLatticeTower.corollary_2_10` |
| Theorem 2.11: `k`-step semigroup compatibility `(R^[k] H)_m = lim_{d → ∞} ω_{m+d, m} (R_{m+d+1} ⋯ R_{m+d+k} H_{m+d+k})` | `CoveringRGTTower.theorem_2_11` |
| Lemma 3.1: Unique norm-minimizing representative in `[H] ∈ 𝒱̂` | `CoveringRGTTower.lemma_3_1_canonicalRep`, `CoveringRGTTower.lemma_3_1` |
| Corollary 3.2: `b`-Lipschitz continuity of `R : 𝒱̂ → 𝒱̂` | `CoveringRGTTower.corollary_3_2_lipschitz`, `CoveringRGTTower.corollary_3_2` |
| Lemma 3.3 & Cumulant Series: Kernel sum rule `∑_s T_n(σ | s) = 2^{|Λ_n| - |Λ_{n-1}|}` and local Taylor expansion | `CoveringRGTTower.lemma_3_3`, `CoveringRGTTower.normProj_levelRGT_eq_sub_cgf`, `CoveringRGTTower.hasSum_normProj_levelRGT_cumulant`, `CoveringRGTTower.taylor_normProj_levelRGT_cumulant` |
