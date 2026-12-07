# On the Dimensions of Correlated Equilibrium Polytopes of Generic Games (`arXiv:2608.04924`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"On the dimensions of correlated equilibrium polytopes of generic games"* by Jan Draisma, Linda Hoyer, and Irem Portakal (`arXiv:2608.04924`).

## Source & Attribution

- **Title**: *On the dimensions of correlated equilibrium polytopes of generic games*
- **Author(s)**: Jan Draisma, Linda Hoyer, Irem Portakal
- **Copyright**: Copyright © 2026 Jan Draisma, Linda Hoyer, Irem Portakal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04924 (`arXiv:2608.04924v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and remarks in `arXiv_version.tex`, together with all explicit equilibrium, balancing, dimension, and minor-count claims in the worked examples, are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Note that `SOURCE_LICENSE.txt` records `arXiv:2608.04924` (`2026-08-05`) without a `vN` version suffix (`arxiv_metadata.json` is absent).

Four minor mathematical discrepancies identified in the source preprint are documented with machine-checked counterexamples and corrected theorems in [Formalization Notes](#formalization-notes) (in particular, `RemarkR`(2) requires `p ∈ P_G`, `RemarkR`(4) requires the identically-zero branch in its sub-block dichotomy, the `2 × 2` sign-pattern strata are convex and connected rather than disconnected, and the numerical `ε = 1/100` matrix in `Example 3.14` flips a `9 × 9` minor sign relative to `ex33Game`). Software-assisted enumerations cited in remarks (`f`-vector `(79, 373, 774, 924, 698, 338, 100, 16)` of `ex33Game`, the cited bipyramid combinatorial classification over the `2 × 2` strata, and exhaustive sign-pattern verification across all `293,930` `9 × 9` minors of `ex33Game`) are noted rather than enumerated by a decision procedure, whereas the full `2 × 2` minor count (`45` of `70`), the two-type `2 × 2` dimension dichotomy, and all explicit equilibrium/balancing/interior claims are machine-checked.

## Canonical Upstream Reuse & Library Extensions

- **Simplex & game-theory carriers**: `Convexity.StdSimplex` (`TauCeti.Analysis.Convex.StdSimplex`), `GameTheory.IsCorrelatedEquilibrium`, `GameTheory.IsMixedNashEquilibrium`, `GameTheory.exists_isMixedNashEquilibrium`, `GameTheory.exists_isCorrelatedEquilibrium`, `GameTheory.prisonersDilemmaPayoff`, `GameTheory.matchingPenniesPayoff`, and `GameTheory.not_isMixedNashEquilibrium_single_matchingPennies` (`PaperLib.Optimization.GameTheory.NashEquilibrium`).
- **Polyhedral geometry & separation**: `Convex.IsPolytope`, `Convex.IsCompactPolyhedron`, `Convex.IsFace`, `Convex.affineDim`, `Convex.CombinatoriallyEquivalent`, and `Matrix.farkas_homogeneous` (`PaperLib.Analysis.PolyhedralBanach.{Polytope,FacePoly}`, `PaperLib.Optimization.IntegerProgramming.Basic`).
- **New `PaperLib` modules added under standard Lean axioms**:
  - `PaperLib.Combinatorics.OrientedMatroid.ConeFacePoset`: chirotope (maximal-minor sign) invariance of strict cone feasibility, polyhedral cone face posets, sliced polyhedron face posets, and polytope `Convex.affineDim`.
  - `PaperLib.Optimization.GameTheory.GenericFiniteness`: Harsanyi's generic finiteness theorem (Haar-null set of games with infinitely many mixed Nash equilibria, and topological density of finite-Nash-equilibrium games) proved via equal-dimensional Sard's lemma (`TauCeti.Analysis.Calculus.Sard.EqualDimension`).

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2608_04924` and are exported through [`Papers/arxiv_2608_04924.lean`](Papers/arxiv_2608_04924/):

| Module | Contents | Source Section(s) |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2608_04924/Basic.lean) | Simplices, slices $p_{-i,k}$, conditional projections $\pi_{-i,k}$, incentive forms $H^{X^{(i)}}_{k,\ell}$, $P_G$, Nash characterization, `re:IncConsEq` | Sections 2–3 (`de:CorrEq`, `re:IncConsEq`) |
| [`Subgames.lean`](Papers/arxiv_2608_04924/Subgames.lean) | Full-dimensionality, affine isomorphism, subgames $\tilde{G}$, zero-extension embeddings | Sections 2–3 |
| [`Genericity.lean`](Papers/arxiv_2608_04924/Genericity.lean) | Constraint matrix $A_G$, `IsGeneric`, `SameSignPattern`, openness/density, `RemarkGenericness` (1)–(3), strict-interior points | Section 2 (`de:Generic`, `RemarkGenericness`) |
| [`Balancing.lean`](Papers/arxiv_2608_04924/Balancing.lean) | Best-response regions $\mathcal{C}^{X^{(i)}}_k$, `IsBalanced`, totally mixed Nash balancing, `PropositionBalancing` | Section 3 (`PropositionBalancing`) |
| [`SliceRank.lean`](Papers/arxiv_2608_04924/SliceRank.lean) | Equivalence partitions $M^{(i)}_w$, slice rank $r(p)$, `RemarkR` (1)–(3) | Section 3 (`de:Partition`, `eq:rp`, `RemarkR`) |
| [`SubgameAdd.lean`](Papers/arxiv_2608_04924/SubgameAdd.lean) | Corrected `RemarkR` (4) dichotomy, `LemmaSubgameAdd`, `CorollaryNonZero` | Section 3 (`RemarkR`, `LemmaSubgameAdd`, `CorollaryNonZero`) |
| [`NotAllNash.lean`](Papers/arxiv_2608_04924/NotAllNash.lean) | Non-Nash correlated equilibria in non-singleton generic polytopes (`prop:NotAllNash`) | Section 3 (`prop:NotAllNash`) |
| [`FullOrSingleton.lean`](Papers/arxiv_2608_04924/FullOrSingleton.lean) | Full-dimensional or singleton dichotomy under all slices nonzero | Sections 1 & 3 (`TheoremFullOrSingleton`) |
| [`MainTheorem.lean`](Papers/arxiv_2608_04924/MainTheorem.lean) | Active-strategy reduction (`activeStrategies`, `thm_MainTheorem2`) and `mainTheorem` | Sections 1, 2, 3 (`MainTheorem`, `thm:MainTheorem2`) |
| [`TwoByTwoClassification.lean`](Papers/arxiv_2608_04924/TwoByTwoClassification.lean) | `2 × 2` genericity/sign-pattern characterization, `45` nonzero minors out of `70`, convexity/connectedness of sign-pattern strata | Section 2 (`Example 2.5`: Generic `2 × 2` games) |
| [`TwoByTwoExamples.lean`](Papers/arxiv_2608_04924/TwoByTwoExamples.lean) | Bach or Stravinsky, Hawk or Dove, Prisoner's Dilemma, Matching Pennies, generic `2 × 2` dichotomy, `Example 3.6` | Sections 2–3 |
| [`ThreeByThreeExamples.lean`](Papers/arxiv_2608_04924/ThreeByThreeExamples.lean) | `3 × 3` game (`Example 3.4`) and balancing/strict-interior witness (`Example 3.14`) | Section 3 (`ex: 3x3 game balanced point`, `Example 3.14`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2608_04924/ErrataCounterexamples.lean) | Machine-checked counterexamples for `Example 3.14`, `RemarkR`(2), `RemarkR`(4), and `2 × 2` connectedness | Sections 2–3 |

## Formalization Notes

Formalization of Jan Draisma, Linda Hoyer, and Irem Portakal, *"On the dimensions of correlated equilibrium polytopes of generic games"* (`arXiv:2608.04924`, source file `arXiv_version.tex`).

### 1. Sign-Pattern Flip in `Example 3.14` (`arXiv_version.tex`, Section 3, line 859)

- **Source statement**: After perturbing the $3 \times 3$ game `ex33Game` ($G$) by $\varepsilon = 1/100$ to `ex314PerturbedGame` ($G'$), the text asserts: *"Then $G \sim G'$ and $q \in P_{G'}$ is balanced."*
- **Discrepancy**: Under Definition `de:Generic` (`SameSignPattern`), $G \sim G'$ requires every $9 \times 9$ maximal minor of the constraint matrix $A_G$ to have the same sign ($0$, $+$, or $-$) as the corresponding minor of $A_{G'}$. However, for the `9 × 9` row selection `ex314FlipMinorI` (incentive rows `(0,(0,1))`, `(0,(1,0))`, `(0,(1,2))`, `(0,(2,0))`, `(1,(0,2))`, `(1,(1,0))`, `(1,(2,1))` together with nonnegativity rows `(0,0)` and `(2,1)` in 0-indexed coordinates), the minor equals $+320$ for `ex33Game` and $-7312437/62500$ for `ex314PerturbedGame`.
- **Machine-checked counterexample**: `Papers.arxiv_2608_04924.minor_ex314_flip_ex33`, `Papers.arxiv_2608_04924.minor_ex314_flip_perturbed`, and `Papers.arxiv_2608_04924.not_sameSignPattern_ex33Game_ex314PerturbedGame` (`Papers/arxiv_2608_04924/ErrataCounterexamples.lean`).
- **Resolution**: Choosing sufficiently small perturbation parameters preserves $G \sim G'$ by local stability of oriented-matroid sign patterns (`eventually_sameSignPattern_of_isGeneric` in `Genericity.lean`). Meanwhile, full-dimensionality of `correlatedPolytope ex33Game` holds directly (`isFullDimCorrelatedPolytope_ex33Game` in `ThreeByThreeExamples.lean`), and the perturbed game `ex314PerturbedGame` still makes `ex314_q` balanced and admits the strict-interior point `ex314_p_prime` (`isBalanced_ex314Perturbed_q`, `isFullDimCorrelatedPolytope_ex314Perturbed`).

### 2. Missing Hypothesis $p \in P_G$ in `RemarkR` item (2) (`arXiv_version.tex`, Section 3, lines 466–468)

- **Source statement**: For an arbitrary tensor $p \in \Delta_{D-1}$, item (2) states: *"$r(p) = n$ if and only if $p = (x^{(1)} \otimes \dots \otimes x^{(n)})$, where $(x^{(1)}, \dots, x^{(n)})$ is a Nash equilibrium of $G$."*
- **Discrepancy**: As noted in the proof immediately following, $r(p) = n$ characterizes rank-one product tensors $x^{(1)} \otimes \dots \otimes x^{(n)} \in \Delta_{D-1}$, which need not satisfy the incentive constraints of $G$. Every pure strategy profile $p \in \Delta_{D-1}$ outside $P_G$ satisfies $r(p) = n$ without being a Nash equilibrium.
- **Machine-checked counterexample**: `Papers.arxiv_2608_04924.remarkR_two_counterexample` (`Papers/arxiv_2608_04924/ErrataCounterexamples.lean`), where the pure point mass at `![0, 0]` lies in `simplexWeights (Fin 2 → Fin 2)` and satisfies `sliceRank p = 2`, yet does not belong to `correlatedPolytope GameTheory.matchingPenniesPayoff` and is not a mixed Nash equilibrium.
- **Resolution**: We formalize the unconditional rank-one product equivalence on `simplexWeights` (`remarkR_two_rank_one_iff`) and the Nash equilibrium equivalence under the hypothesis `p ∈ correlatedPolytope X` (`remarkR_two_nash_iff`) in `Papers/arxiv_2608_04924/SliceRank.lean`.

### 3. Vanishing Nonzero-Slice Sub-Blocks in `RemarkR` item (4) (`arXiv_version.tex`, Section 3, lines 483–490)

- **Source statement**: For indices $a_1 \in [m_1], \dots, a_n \in [m_n]$ and the sub-block $\tilde{p} := (p_{j_1,\dots,j_n})_{j_i \in M^{(i)}_{a_i}}$, item (4) states that $\tilde{p} = 0$ if $\pi_{-i,k}(p) = 0$ on $M^{(i)}_{a_i}$ for some $i$, and: *"If that is not the case, then in each direction all slices of $\tilde{p}$ are positive scalar multiples of each other. This implies that $\tilde{p} = y^{(1)} \otimes \dots \otimes y^{(n)}$ for certain vectors $y^{(i)} \in \mathbb{R}^{M^{(i)}_{a_i}}$ with positive entries."*
- **Discrepancy**: Even when every slice $p_{-i,k}$ for $k \in M^{(i)}_{a_i}$ is nonzero, the restricted sub-block $\tilde{p}$ can still be identically zero (because the nonzero entries of those slices can lie outside $\prod_i M^{(i)}_{a_i}$). In fact, for the paper's own $3 \times 3$ point `ex33BalancedPoint` (`Example 3.4`, line 324), every slice in both directions is nonzero, yet the block $\{0, 1\} \times \{0\}$ (`M^{(1)}_1 \times M^{(2)}_1`) is identically zero.
- **Machine-checked counterexample**: `Papers.arxiv_2608_04924.remarkR_four_counterexample` (`Papers/arxiv_2608_04924/ErrataCounterexamples.lean`).
- **Resolution**: We prove the corrected dichotomy `remarkR_four_cases` and `subtensor_eq_zero_of_exists_zero` in `Papers/arxiv_2608_04924/SubgameAdd.lean`: whenever all slices in a block are nonzero, either $\tilde{p} = 0$ identically or every entry of $\tilde{p}$ is strictly positive and $\tilde{p}$ factors as a positive rank-one product. This corrected dichotomy suffices for `corollaryNonZero`.

### 4. Connectedness of Sign-Pattern Strata in `Example 2.5` (`arXiv_version.tex`, Section 2, line 225)

- **Source statement**: In `Example: Generic 2 × 2 games` (`Example 2.5`), the closing remark states: *"In this smallest example, one can also see that the open regions of same sign pattern of the oriented matroid need not be connected."*
- **Discrepancy**: By `sameSignPattern_fin_two_iff` (`TwoByTwoClassification.lean`), two `2 × 2` games satisfy $X \sim Y$ if and only if the four linear payoff differences `twoByTwoDiff₁`–`twoByTwoDiff₄` have matching signs. Thus each fixed sign-pattern fiber `{Y | SameSignPattern X Y}` is an intersection of open/closed half-spaces (an orthant cone in those four coordinates), hence convex, path-connected, and connected (disconnectedness holds instead for the complement of the algebraic boundary or for symmetry-grouped combinatorial-type unions).
- **Machine-checked witness**: `Papers.arxiv_2608_04924.convex_setOf_sameSignPattern_fin_two`, `Papers.arxiv_2608_04924.isPathConnected_setOf_sameSignPattern_fin_two` (`Papers/arxiv_2608_04924/TwoByTwoClassification.lean`), and `Papers.arxiv_2608_04924.example25_sameSignPattern_isConnected` (`Papers/arxiv_2608_04924/ErrataCounterexamples.lean`).
