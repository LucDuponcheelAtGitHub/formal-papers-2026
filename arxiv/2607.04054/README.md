# Frozen-Tree Sampling Refutes Quantum Advantage of Random Circuit Sampling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Sangchul Oh**, *"Frozen-Tree Sampling Refutes Quantum
Advantage of Random Circuit Sampling"* (`arXiv:2607.04054`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Frozen-Tree Sampling Refutes Quantum Advantage of Random Circuit Sampling*
- **Author(s)**: Sangchul Oh
- **Copyright**: Copyright © 2026 Sangchul Oh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04054 (`arXiv:2607.04054v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All mathematical definitions, intermediate derivations, **Theorem 1**,
algorithmic sampler specifications, sample-only indistinguishability claims, cross-entropy
benchmark identities, and physical noise channel formulas in `Frozen_Tree.tex` (`arXiv:2607.04054`)
are formalized under standard Lean axioms. Hardware wall-clock timing curves on Intel CPU i7-3770 /
NVIDIA GPU T400 (`Fig. 3`), empirical Dryad Sycamore dataset histograms (`Fig. 4`), and numerical
Monte-Carlo histograms (`Figs. 5, S1`) are empirical illustrations; their underlying analytical
formulas ($O(n)$ per-sample and $O(Mn)$ multi-sample node-lookup bounds, $\sigma_d =
1/(2\sqrt{2K+1})$, $F_\sigma = 1$, noisy channel laws, and the large-$n$ Porter–Thomas limit
$\Pr(2^n p(x) > t) \to e^{-t}$ with $\mathbb{E}[2^n p(x)] = 1$) are proved formally. Following the
paper's distinction between circuit-oblivious sample statistics and circuit-specific amplitude
identification (`Frozen_Tree.tex:50-54, 330-337, 455-456`), indistinguishability is proved for all
sample-only tests on drawn bitstring samples $(x^{(1)}, \dots, x^{(M)})$, while linear XEB separates
$\mathbb{E}[\mathcal{F}_{\mathrm{XEB}}(p_C, p_C)] = (2^n - 1)/(2^n + 1)$ from
$\mathbb{E}[\mathcal{F}_{\mathrm{XEB}}(p_C, p_F)] = 0$ when conditioned on a fixed target $p_C$.

General reusable probability theory extracted during this formalization—Dirichlet block bipartition
neutrality on `ι ⊕ κ` and the flat Dirichlet Born-probability law on complex Euclidean unit spheres
and proper complex Gaussian vectors—is placed in
`PaperLib/Probability/Distributions/DirichletBipartition.lean` (`namespace PaperLib.Probability`).

## Module Structure & Main Results

- `Papers/arxiv_2607_04054/BinaryTree.lean`:
  - `Bitstring`, `InternalNode`, `TreeNode`, `subtreeSize`, `branchParam`, `prefixAt`,
    `branchFactor`, `treeProb`, `treeProbVec` (`Frozen_Tree.tex:135-151`, Eqs. 4–5).
  - `sum_treeProb_eq_one`, `treeProb_nonneg`, `treeProb_pos`: exact probability normalization and
    positivity.
  - `subtreeMass`, `subtreeMass_left_add_right`, `empiricalBranchRatios`,
    `treeProb_empiricalBranchRatios`, `empiricalBranchRatios_treeProbVec`: exact chain-rule
    reconstruction and inverse recovery (`Frozen_Tree.tex:159-196`, Eq. 7).
  - `fig2_walk_example`: verified $n = 4$ path calculation $p(0100) = 0.19739214 \approx 0.1974$
    from Fig. 2 (`Frozen_Tree.tex:248-250`).
- `Papers/arxiv_2607_04054/TreeRepresentation.lean`:
  - `map_bornProbVec_haarState`, `map_gaussianBornProbVec`, `circuitBornProbVec_eq_measure_toReal`:
    Born probabilities of Haar-random $n$-qubit pure states and normalized standard complex
    Gaussian amplitudes follow `flatDirichlet n` ($\mathrm{Dir}(1, \dots, 1)_{2^n}$,
    `Frozen_Tree.tex:99-120`, Eqs. 1–2).
  - `map_eval_flatDirichlet`, `integral_rescaled_leafProb`, `measureReal_rescaled_leafProb_gt`,
    `tendsto_measureReal_rescaled_leafProb_gt`: $\mathrm{Beta}(1, 2^n - 1)$ marginal leaf law,
    $\mathbb{E}[2^n p(x)] = 1$, exact finite-$n$ survival function $(1 - t/2^n)^{2^n - 1}$, and
    exponential limit $e^{-t}$ (`Frozen_Tree.tex:113-115, 216-217, 477-495`).
  - `map_treeProbVec_dirichletTreeBetaLaw`, `map_treeProbVec_frozenTreeBetaLaw`,
    `map_empiricalBranchRatios_flatDirichlet`, **`tree_representation`**: **Theorem 1**
    (`\label{Frozen_tree}`, `Frozen_Tree.tex:135-151`), proving almost-sure recursive tree
    factorization, mutual independence of $\{R_u\}$, and symmetric $\mathrm{Beta}(K_u, K_u)$
    marginals with $K_u = 2^{n - |u| - 1}$, together with generative equivalence.
  - `conditional_scale_invariance`, `map_subtreeMass_flatDirichlet`,
    `map_normalizedChildPair_flatDirichlet`: exact conditional scale invariance
    $(p(z \mid u))_z \sim \mathrm{Dir}(1, \dots, 1)_{2^{n - |u|}}$ independent of
    $P_u \sim \mathrm{Beta}(S_d, 2^n - S_d)$, and normalized child split
    $(P_{u0}/P_u, P_{u1}/P_u) \sim \mathrm{Dir}(K_u, K_u)$ (`Frozen_Tree.tex:183-224`).
  - `beta_branchRatio_mean_and_spread`, `tendsto_branchSpread_atTop`, `branchSpread_lt_fp64_eps`,
    `betaMeasure_branchParam_leafParent`, `branchRatioFidelity_self`: $\mathbb{E}[R_u] = 1/2$,
    $\sigma_K = 1/(2\sqrt{2K + 1})$ (`\label{Variance}`, `Frozen_Tree.tex:227-229`), root
    concentration $\sigma_K < 2^{-52}$ for $K > 2^{102}$ (`Frozen_Tree.tex:297-299`), and
    $\mathrm{Beta}(1, 1) = \mathrm{Unif}(0, 1)$ at depth $n - 1$.
- `Papers/arxiv_2607_04054/FrozenTreeSampler.lean`:
  - `frozenTreeWalkPMF`, `frozenTreeWalkPMF_apply`, `length_visitedPrefixes`,
    `card_lazyCacheNodes_le`, `statelessBranchRatios_revisit_eq`,
    `gaussianRegime_mean_and_variance`, `gammaRatioRegime_hasLaw_beta`: $O(n)$-step recursive
    frozen-tree random walk sampler, $\min(M n, 2^n - 1)$ lazy-cache node bound, and stateless PRF
    three-regime properties (`Frozen_Tree.tex:255-304`).
  - `identDistrib_frozenTree_haarState`, `ae_frozenTree_ne_haarState`,
    `identDistrib_verificationFunctional`, `ensembleMultiSamplePMF_frozenTree_eq_haarState`,
    `sampleOnlyTest_zero_distinguishing_advantage`: statistical identity $p_F \stackrel{d}{=} p_C$,
    almost-sure distinctness $p_F \ne p_C$ of independent realizations ($n \ge 1$), identical
    $M$-sample marginal laws, and zero distinguishing advantage for every sample-only test in
    `Cslib.Probability.DistinguishingProblem` (`Frozen_Tree.tex:48-54, 320-337, 445-462`).
  - `integral_self_linearXEB_flatDirichlet`, `integral_cross_linearXEB_indep`: ideal self-XEB
    expectation $(2^n - 1)/(2^n + 1)$ versus circuit-specific cross-XEB expectation `0` against an
    independent realization (`Frozen_Tree.tex:52-54, 448-456`).
  - `depolarizedProb`, `depolarizedDensityMatrix_diag_re`, `integral_linearXEB_depolarizedProb`,
    `QubitConfusionChannel`, `readoutConfusion`, `amplitudeDampingConfusion`, `noisyTreeProb`,
    `noisyFrozenTreeWalkPMF_apply`, `identDistrib_noisy_frozenTree_haarState`,
    `nonvacuity_frozenTree_rcs`: noisy frozen-tree channels (`Frozen_Tree.tex:360-401`, Eqs. 15–18)
    and $n = 4$ joint non-vacuity witness.

## Formalization Notes

1. **Normalized vs. unnormalized child-subtree mass pair at depth $d \ge 1$
   (`Frozen_Tree.tex:221-222`, `arXiv:2607.04054`)**:
   Inside the proof of Theorem 1 (`Frozen_Tree.tex:202`), the conditional child pair is stated in
   normalized form $(\sum_w p(0w \mid u), \sum_w p(1w \mid u)) \sim \mathrm{Dir}(K, K)$ with
   $K = 2^{n - d - 1}$, which holds at every internal depth $0 \le d < n$. In the post-proof
   summary (`Frozen_Tree.tex:221-222`), the shorthand $(P_{u0}, P_{u1}) \sim \mathrm{Dir}(K, K)$
   (with `S_2/2` written for $S_d / 2 = 2^{n - d - 1}$) holds verbatim at the root $d = 0$
   (`Papers.arxiv_2607_04054.map_rootChildPair_flatDirichlet`, where $P_\varnothing = 1$ almost
   surely), whereas for $d \ge 1$ the unnormalized sum $P_{u0} + P_{u1} = P_u \sim
   \mathrm{Beta}(2^{n-d}, 2^n - 2^{n-d})$ is strictly less than `1` almost surely
   (`Papers.arxiv_2607_04054.map_unnormalizedChildPair_ne_dirichlet_of_pos_depth`); the general
   all-depth statement is formalized in normalized form $(P_{u0}/P_u, P_{u1}/P_u) \sim
   \mathrm{Dir}(K_u, K_u)$ (`Papers.arxiv_2607_04054.map_normalizedChildPair_flatDirichlet`), with
   non-degenerate standing-hypothesis witness `Papers.arxiv_2607_04054.nonvacuity_frozenTree_rcs`.
