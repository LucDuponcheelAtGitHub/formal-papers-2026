# Total Path Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2610.00614v1` (`arXiv:2610.00614`) by Marek Gałązka and Hanna
Wdowicka under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
custom axioms, zero `megatheorem` dependencies, and zero open-conjecture assumptions. Every
probabilistic, martingale, asymptotic, binary search tree, and randomized word-RAM complexity
theorem across Sections 2–9 is proved on canonical measure-theoretic, inductive, and bounded-word
RAM carriers.

## Source & Attribution

- **Title**: *Total Path Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations*
- **Author(s)**: Marek Gałązka and Hanna Wdowicka
- **Copyright**: Copyright © 2026 Marek Gałązka and Hanna Wdowicka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.00614 (`arXiv:2610.00614v1`, `arXiv:2610.00614`); arXiv math.PR (September 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The definitions, constructions, and theorems of `arXiv:2610.00614v1` (Sections 2–9) are organized
in `namespace Papers.arxiv_2610_00614` under standard Lean axioms:

- **Coupled recursive-tree probability model & insertion-depth representation** (`Model.lean`):
  the infinite product probability space `TreeSampleSpace` (`Measure.infinitePi` of independent
  weight-proportional parent laws), vertex depths `vertexDepth`, online pointer traversal
  `traceToRoot`, total path length `totalPathLength`, finite parent-choice prefixes `treePrefix`,
  Proposition 2.1 (Bernoulli sum law, probability generating function, expectation, and variance),
  and Lemma 2.3 (asymptotics and summability of `p_n = n^α / W_n` across `α > -1`, `α = -1`, and
  `α < -1`).
- **Young-age exact generator & bounded-word RAM complexity** (`WordRAM.lean`, `WordRAMSim.lean`,
  `WordRAMArrayAddrs.lean`, `WordRAMStreamSim.lean`, `Sampler.lean`):
  Proposition 3.1 (two-sample ordered-distinct-pair parent rule for `α = 1`), the rejection-free
  parent-array and streaming generators (`rejectionFreePairEquiv`, `generateYoungAgeParents`,
  `youngAgeStreamStep`, `runYoungAgeStream`), and the unit-cost bounded-word RAM realization
  (`WordRAMRandProgram`, `youngAgeWordBits`, `youngAgeArrayProg`, `youngAgeStreamProg`,
  `youngAge_wordRAM_generation_complexity`) extending `PaperLib.Computability.WordRAM` with
  constant-time uniform integer sampling and write-only edge streaming, proving `O(log n)`-bit
  word width, `Θ(n)` time and `Θ(n)` space for generating `(K_2, ..., K_n)`, `Θ(n)` time and
  `O(1)` extra working space for streaming `((2, K_2), ..., (n, K_n))`, and exact joint
  output-law equivalence with `powerTreeMeasure 1` (Corollary 3.2).
- **Expected total path length & first-order / second-order phase transitions** (`Expectation.lean`):
  the quenched conditional root-traversal query cost identity conditioned on the finite `n`-vertex
  tree `treeQuerySigma n`, Theorem 4.1 (exact expectation and asymptotic expansions across `α > -1`,
  `α = -1`, and `α < -1`), Corollary 4.2 (average root-traversal complexity equivalences),
  Proposition 4.3 (second-order expectation asymptotics inside `α < -1` across `-2 < α < -1`,
  `α = -2`, and `α < -2`), and Corollary 4.4 (exact young-age mean `2(n + 1)H_n - 4n`).
- **Weighted-depth martingale & innovation identities** (`Martingale.lean`):
  natural parent-choice filtration `treeFiltration`, Proposition 5.1 (square-integrable martingale
  `M_n = (A_n - 𝔼[A_n]) / W_n = ∑_{j=2}^n p_j ξ_j`), Theorem 5.2 (exact innovation representation
  of `T_n - 𝔼[T_n]` and `Var(T_n)`), and Proposition 5.3 (universal recurrence for `v_n = 𝔼[ξ_n²]`).
- **Linear-scale martingale limit theorem & benchmarks** (`LimitTheorem.lean`):
  Lemma 6.1 (`v_n = O(log n)` and square-summability under `p_n = O(n⁻¹)`), Theorem 6.2 (almost-sure
  and `L²` convergence of `(T_n - 𝔼[T_n]) / n` to a centered nondegenerate limit `Z` with
  `Var(T_n) ~ σ² n²`), Corollary 6.3 (all real power exponents `α ∈ ℝ`), Remark 6.4 (oscillating
  weights `w_n = 1 + (1/2) sin(log n)` with no power-law cumulative-weight asymptotic), and
  Corollary 6.5 (uniform recursive tree `α = 0` with exact variance and asymptotic constant
  `2 - π² / 6`).
- **Pathwise phase transition, summable old-age limit & query costs** (`OldAge.lean`):
  Corollary 6.6 (pathwise and `L²` phase transitions and strong laws), Theorem 7.1 (almost-sure
  finiteness and `L²` integrability of `A_∞ = ∑_{i ≥ 1} i^α D_i` for `α < -1` and convergence
  `T_n / n → 1 + A_∞ / ζ(-α)` almost surely and in `L²`), and Corollary 9.1 (pathwise conditional
  average `TRACE-TO-ROOT` query cost across all three regimes).
- **Young-age exact variance & random binary search tree separation** (`BinarySearchTree.lean`,
  `YoungAge.lean`):
  inductive `BinarySearchTree` built from uniformly random permutations on `Fin n` with proofs in
  standard Lean axioms of its insertion-depth generating function, exact path-length
  expectation `2(n + 1)H_n - 4n`, exact path-length variance, and asymptotic variance
  `(7 - 2π² / 3)n²`; Proposition 8.1 (closed-form young-age innovation variance `v_n` and
  `2H_n - 6 + o(1)` expansion), Theorem 8.2 (exact young-age path-length variance and limiting
  coefficient `8 - 2π² / 3`), and Corollary 8.3 (identical insertion-depth marginals and expected
  total path length alongside unit separation `(Var(T_n) - Var(P_n^BST)) / n² → 1`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Results |
|:--- |:--- |:--- |
| §2 Weighted recursive trees and power weights | `Papers/arxiv_2610_00614/Model.lean` | Coupled tree space, Proposition 2.1, Lemma 2.3 |
| §3 Linear-time generator for the young-age tree | `Papers/arxiv_2610_00614/Model.lean`, `Papers/arxiv_2610_00614/WordRAM.lean`, `Papers/arxiv_2610_00614/WordRAMSim.lean`, `Papers/arxiv_2610_00614/WordRAMArrayAddrs.lean`, `Papers/arxiv_2610_00614/WordRAMStreamSim.lean`, `Papers/arxiv_2610_00614/Sampler.lean` | Proposition 3.1, rejection-free & streaming generators, unit-cost bounded-word RAM complexity (Corollary 3.2) |
| §4 Expected total path length & phase transition | `Papers/arxiv_2610_00614/Expectation.lean` | Conditional query average, Theorem 4.1, Corollary 4.2, Proposition 4.3, Corollary 4.4 |
| §5 Weighted-depth martingales & innovations | `Papers/arxiv_2610_00614/Martingale.lean` | Proposition 5.1, Theorem 5.2, Proposition 5.3 |
| §6 Linear-scale limit theorem & uniform tree | `Papers/arxiv_2610_00614/LimitTheorem.lean`, `Papers/arxiv_2610_00614/OldAge.lean` | Lemma 6.1, Theorem 6.2, Corollary 6.3, Remark 6.4, Corollary 6.5, Corollary 6.6 |
| §7 The summable old-age phase | `Papers/arxiv_2610_00614/OldAge.lean` | Theorem 7.1 |
| §8 Young-age second-order analysis & BST comparison | `Papers/arxiv_2610_00614/BinarySearchTree.lean`, `Papers/arxiv_2610_00614/YoungAge.lean` | Random BST moments & marginals, Proposition 8.1, Theorem 8.2, Corollary 8.3 |
| §9 Root-traversal costs | `Papers/arxiv_2610_00614/Model.lean`, `Papers/arxiv_2610_00614/OldAge.lean` | `traceToRoot`, Corollary 9.1 |

## Formalization Notes

- **Unit-cost bounded-word RAM model for Corollary 3.2 (`WordRAM.lean`, `WordRAMSim.lean`, `WordRAMArrayAddrs.lean`, `WordRAMStreamSim.lean`, `Sampler.lean`)**: Extending `PaperLib.Computability.WordRAM` (`WordRAMRandProgram`, `WordRAMRandInstr`, `randStepPMF`, `runStepsPMF`), the formalization models unit-cost uniform integer sampling (`sampleUnif`) and write-only edge streaming (`emitPair`) under $O(\log n)$-bit words (`youngAgeWordBits n = max 5 (Nat.clog 2 (n + 1))`, proved $\Theta(\log n)$ in `youngAgeWordBits_isTheta_log` and $O(\log n)$ in `youngAgeWordBits_isBigO_log`). `youngAgeArrayProg` generates `(K_2, ..., K_n)` in memory cells `0..n - 2` in $\Theta(n)$ steps and $\Theta(n)$ accessed words (`youngAgeArrayProg_time_isTheta`, `youngAgeArrayProg_space_isTheta`, `youngAgeArrayProg_space_spec`), while `youngAgeStreamProg` emits `((2, K_2), ..., (n, K_n))` in $\Theta(n)$ steps with zero memory writes and $O(1)$ extra working space (`youngAgeStreamProg_time_isTheta`, `youngAgeStreamProg_extraSpace_bound`, `youngAgeStreamProg_extraSpace_isBigO_one`), both matching `powerTreeMeasure 1` exactly (`youngAge_wordRAM_generation_complexity`).
