# The Classical Limit of the Magnus Expansion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every mathematical definition, construction, theorem, worked computation, and proof in Sections 2–5 and Appendices A–G of *The classical limit of the Magnus expansion* (`arXiv:2609.40291v1`), placed inside `namespace Papers.arxiv_2609_40291`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Andreas Brandhuber, Graham R. Brown, Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, and Pablo Vives Matasan, *"The classical limit of the Magnus expansion"* (`arXiv:2609.40291v1`).

### 1. Index restriction `n ≠ 1` in the binomial-Bernoulli identity (Appendix B)

- **Compiled location**: `arXiv:2609.40291v1`, Appendix B (*Murua coefficients for chains*), in the derivation of the closed-form chain Murua formula.
- **Compiled statement**: Asserts the defining Bernoulli identity
  $$\sum_{k=0}^n \binom{n}{k} B_k = B_n$$
  without excluding `n = 1`.
- **Note**: In the immediately preceding Bernoulli generating-function identity in Appendix B, the paper uses the standard ("first") Bernoulli numbers with `B_0 = 1`, `B_1 = -1/2`, `B_2 = 1/6`, `B_3 = 0`, matching `Mathlib`'s `bernoulli`. Under this convention, at `n = 1` the left-hand side evaluates to
  $$\sum_{k=0}^1 \binom{1}{k} B_k = B_0 + B_1 = 1 + \left(-\frac{1}{2}\right) = \frac{1}{2},$$
  whereas the right-hand side is `B_1 = -1/2`. The universal identity valid for every `n : ℕ` is
  $$\sum_{k=0}^n \binom{n}{k} B_k = (-1)^n B_n,$$
  which reduces to `B_n` whenever `n ≠ 1` (since `B_n = 0` for odd `n ≥ 3` and `(-1)^n = 1` for even `n`). Notice that for `n = 1`, the `n`-star reflection identity `\omega(s_1^{(1)}) = \omega(s_1^{(0)}) = 1/2` holds precisely because the `(-1)^n` factor is present at `n = 1`.
- **Machine-checked counterexample and repair** (`Papers/arxiv-2609.40291/MuruaChainAndStar.lean`):
  - Exact evaluation at `n = 1`: `Papers.arxiv_2609_40291.sum_choose_bernoulli_one_eq` (`= 1 / 2`).
  - Refutation of the unrestricted identity at `n = 1`: `Papers.arxiv_2609_40291.sum_choose_bernoulli_one_ne` (`≠ bernoulli 1`).
  - Universal corrected identity for all `n : ℕ`: `Papers.arxiv_2609_40291.sum_choose_bernoulli`.
  - Sharp restricted form matching the paper's equation under `n ≠ 1`: `Papers.arxiv_2609_40291.sum_choose_bernoulli_of_ne_one`.

## Source & Attribution

- **Title**: *The classical limit of the Magnus expansion*
- **Author(s)**: Andreas Brandhuber, Graham R. Brown, Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan
- **Copyright**: Copyright © 2026 Andreas Brandhuber, Graham R. Brown, Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.40291 (`arXiv:2609.40291v1`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations in `Papers.arxiv_2609_40291` are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems, zero custom axioms, and zero unproved hypotheses.

- **Scope**: Formalizes all mathematical constructions, identities, and proofs across Sections 2–5 and Appendices A–G of `arXiv:2609.40291v1`. Physical motivation and outlook prose (Section 1 and Section 6) contain no mathematical claims; schematic Feynman/graph figures (`s_n`, `\ell_n`, 2-/3-/4-vertex trees, banana multigraphs) are modeled directly via `UndirectedMultigraph`, `OrientedMultigraph`, `starGraph`, `directedChain`, and proper-time regions `graphRegion`.
- **Note**: Appendix B (*Murua coefficients for chains*) of `arXiv:2609.40291v1` states `\sum_{k=0}^n \binom{n}{k} B_k = B_n` without excluding `n = 1`. A machine-checked counterexample at `n = 1` and the universal `(-1)^n B_n` repair are documented in `## Formalization Notes`.

## Canonical Upstream Building Blocks

- Free associative / word algebra & Lie subalgebra: `FreeAlgebra` (`Mathlib.Algebra.FreeAlgebra`), `LieSubalgebra` (`Mathlib.Algebra.Lie.Subalgebra`)
- Spanning trees & unimodular reduced incidence determinants: `SimpleGraph.IsTree` (`Mathlib.Combinatorics.SimpleGraph.Acyclic`), `Graph.ofSimpleGraph`, `Graph.Orientation.reducedIncidenceMatrix`, `Graph.Orientation.det_reducedIncidenceMatrix_eq_one_or_neg_one` (`PaperLib.Combinatorics.Graph.TreePacking`)
- Descents & Eulerian numbers: `Equiv.Perm.descentSet`, `Equiv.Perm.descentCount`, `Nat.eulerianNumber` (`PaperLib.Combinatorics.Derangements.Excedance`, `PaperLib.Combinatorics.Derangements.EulerianSeries`)
- Poset linear extensions: `Equiv.IsLinearExtension`, `Order.linearExtensionCount`, `Order.linearExtensionCount_pos` (`PaperLib.Order.Extension.LinearExtension`)
- Bernoulli numbers & Schwartz Fourier inversion: `bernoulli` (`Mathlib.NumberTheory.Bernoulli`), `SchwartzMap`, `SchwartzMap.fourierTransformCLM`, `FourierTransform.fourierInv_fourier_eq` (`Mathlib.Analysis.Distribution.SchwartzSpace.Fourier`, `Mathlib.Analysis.Fourier.Inversion`), Gaussian test functions (`TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian`)

## Module Map

Root module: [`../arxiv-2609.40291.lean`](Papers/arxiv_2609_40291/).

### Section 2 & Appendix A — Low-Point Magnus Amplitudes
- [`KinematicsAndLowPoint.lean`](Papers/arxiv_2609_40291/KinematicsAndLowPoint.lean): HEFT kinematics (`HEFTKinematics`, `minkDot`), propagator denominator identity, Lebesgue Schwinger integrals, and exact finite-`ε` and classical `O(1)` four-point and five-point Magnus Compton amplitudes.

### Section 4.1 & Appendices E–F — Word Bialgebra, Friedrichs, Solomon, Dyson-to-Magnus, Eulerian Identity
- [`WordAlgebra.lean`](Papers/arxiv_2609_40291/WordAlgebra.lean): Word basis/pairing, shuffle product `shuffleProduct`, deshuffle coproduct `shuffleCoprod`, shuffle-deshuffle duality, forward Friedrichs criterion, convolution product, `convLogId`, and `dynkinBracket`.
- [`FriedrichsCriterion.lean`](Papers/arxiv_2609_40291/FriedrichsCriterion.lean): Homogeneous word grading `wordHomog` / `degOp`, linear-map convolution algebra, Dynkin identity `(δ ⋆ id)(P) = D(P)`, and full equivalence in Friedrichs' criterion.
- [`ConvolutionLogarithm.lean`](Papers/arxiv_2609_40291/ConvolutionLogarithm.lean): Primitivity and idempotence of `convLogId`, bialgebra lift naturality (`convLogId_lift_of_isPrimitive`), and truncated group-like power-series logarithm correspondence.
- [`DysonMagnusSeries.lean`](Papers/arxiv_2609_40291/DysonMagnusSeries.lean): Iterated proper-time Dyson series `dysonHomog` / `dysonTrunc`, componentwise FTC ODE, coproduct ODE uniqueness (`isGroupLikeUpTo_dysonTrunc`), Magnus series `magnusTrunc`, and low-order Lie terms.
- [`EulerianProjector.lean`](Papers/arxiv_2609_40291/EulerianProjector.lean): Permutation ascent/descent partition, multilinear subspace and right `S_n`-action, first Eulerian projector `eulerianProj`, adjoint `adjointEulerianProj`, and worked `S_3`/`S_4` examples.
- [`SolomonIdempotent.lean`](Papers/arxiv_2609_40291/SolomonIdempotent.lean): Sorted-subset coproduct factorization, Solomon's theorem (`eulerianProj_eq_convLogId`), idempotence, and binary/iterated shuffle annihilation (`adjointEulerianProj_shuffle_eq_zero`).
- [`EulerianIdentity.lean`](Papers/arxiv_2609_40291/EulerianIdentity.lean): Unit-interval Beta and Feynman parameter integrals, homogenized Eulerian polynomials, derivative recurrence, generating-series proof, and permutation-sum form of the alternating Eulerian identity.

### Appendix D — Generalized Eikonal Identity
- [`EikonalIdentity.lean`](Papers/arxiv_2609_40291/EikonalIdentity.lean): Zero-sum hyperplane parameterization, `CausalChainPoset`, linear extension count and descent-set equivalence, unimodular change of variables, DCT limit, Fourier inversion, and Schwartz-space generalized eikonal identity with Gaussian verification.

### Footnote 8 & Sections 3, 4.0, 4.2, 5.0–5.1 — General Cancellation & Tree Posets
- [`TreeIncidenceUnimodularity.lean`](Papers/arxiv_2609_40291/TreeIncidenceUnimodularity.lean): Difference coordinate Jacobian, tree incidence matrix unimodularity via `Graph.Orientation.det_reducedIncidenceMatrix_eq_one_or_neg_one`, 4-star verification, and worldline energy conservation.
- [`TreePosets.lean`](Papers/arxiv_2609_40291/TreePosets.lean): Undirected/oriented multigraphs, `GraphPoset`, 1-to-1 bridge to `Equiv.IsLinearExtension` / `Order.linearExtensionCount`, proper-time region decompositions, symmetric-group partitions, and star/chain examples.
- [`GeneralMagnusShuffleBase.lean`](Papers/arxiv_2609_40291/GeneralMagnusShuffleBase.lean): General `(n + 2)`-point dressed theta weight `dressedThetaN`, causal-assignment form, soft phase, Schwinger factorization, and parity reversal.
- [`GeneralMagnusShuffle.lean`](Papers/arxiv_2609_40291/GeneralMagnusShuffle.lean): Descent decomposition, proper-time region space `RegionSpace n` isomorphism `regionWordEquiv`, general shuffle annihilation (`sum_shuffle_dressedThetaN_eq_zero`), disconnected and hyperclassical vanishing, and mod-2 edge reduction.

### Appendix C & Sections 5.2–5.3 — Spanning-Tree Survival & Murua Formula
- [`SpanningTreeSurvivalBase.lean`](Papers/arxiv_2609_40291/SpanningTreeSurvivalBase.lean): Sign-weighted word sum `signWordSum`, subset bijection words, finite-tree leaf deletion, and recursive spanning-tree Lie polynomial `treeLiePoly`.
- [`SpanningTreeSurvival.lean`](Papers/arxiv_2609_40291/SpanningTreeSurvival.lean): Inductive evaluation `⟨F_T, L_T⟩ = 2^(n - 1)`, adjoint Eulerian pairing `⟨π₁*(F_T), L_T⟩ = 2^(n - 1)`, and non-vanishing `adjointEulerianProj_signWordSum_ne_zero`.
- [`MuruaTreeCoefficientsBase.lean`](Papers/arxiv_2609_40291/MuruaTreeCoefficientsBase.lean): Linear-extension word polynomials, adjacent swap invariance via `convLogId_lift_of_isPrimitive`, block constancy, and orientation scaling.
- [`MuruaTreeCoefficients.lean`](Papers/arxiv_2609_40291/MuruaTreeCoefficients.lean): Edge-deletion shuffle expansion, spanning-tree Murua coefficients `treeMurua`, linear-extension formula, QFT/WQFT matching, and worked tree examples.

### Sections 5.4–5.7 & Appendices B, G — Loops, Contraction Bootstrap, Chains, Stars & Webs
- [`LoopMuruaAndMagicIdentity.lean`](Papers/arxiv_2609_40291/LoopMuruaAndMagicIdentity.lean): Loop-level Murua coefficients `loopMurua`, QFT/WQFT loop matching, banana factor-of-4 and mod-2 reduction rules, and the linear-extension magic identity.
- [`TreeContraction.lean`](Papers/arxiv_2609_40291/TreeContraction.lean): Single-edge reversal `flipEdge`, edge contraction `contractEdge`, preservation of trees and simple pure orientations, and global reversal `reverseOrientation`.
- [`MuruaBootstrap.lean`](Papers/arxiv_2609_40291/MuruaBootstrap.lean): Binary-cube parametrization of pure orientations, homogeneous 1D contraction kernel, fixed-tree and global recursive uniqueness (`IsTreeMuruaSystem`, `treeMurua_unique`), global reversal invariance, and 2-/3-vertex bootstrap evaluations.
- [`TreeMuruaContractionBridge.lean`](Papers/arxiv_2609_40291/TreeMuruaContractionBridge.lean): Verification of `IsTreeMuruaSystem` for `treeMurua`, edge-contraction rule `treeMurua_contraction_rule`, reversal invariance, and Wilson-web poset functional equality `posetEulerianFunctional_tree_eq_treeMurua`.
- [`MuruaChainAndStarBase.lean`](Papers/arxiv_2609_40291/MuruaChainAndStarBase.lean): Closed chain formula `chainMuruaClosed`, double-induction uniqueness, reflection and sum rules, and oriented `n`-star graphs `starGraph`.
- [`MuruaChainAndStar.lean`](Papers/arxiv_2609_40291/MuruaChainAndStar.lean): Bernoulli `n`-star formula `starMuruaBernoulli`, universal Bernoulli binomial sum `sum_choose_bernoulli`, off-1 equality, `n = 1` source-formalization note refutation, star reflection/sum rules, Wilson-line web mixing matrices `webMixingMatrix`, and idempotence `webMixingMatrix_sq`.
- [`ChainMuruaBridge.lean`](Papers/arxiv_2609_40291/ChainMuruaBridge.lean): Closed binomial chain formula `treeMurua_chain_eq_chainMuruaClosed` and chain orientation sum rule for `treeMurua`.
- [`StarMuruaBridge.lean`](Papers/arxiv_2609_40291/StarMuruaBridge.lean): Exact `n`-star linear-extension count `φ(g) = k! (n - k)!` and Bernoulli evaluation `treeMurua_star_eq_starMuruaBernoulli` / `treeMurua_starGraph_eq_starMuruaBernoulli` for `treeMurua`.

## Build

```bash
lake build
```
