# Lean 4 Formalization: *How far from the edge need a population be to survive? A probability model* (`arXiv:2602.08712`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Rinaldo B. Schinazi's paper *"How far from the edge need a population be to survive? A probability model"* (`arXiv:2602.08712`, `math.PR`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `main_15.tex` (`arXiv:2602.08712`, submitted 2026-02-09) during Lean 4 formalization, together with the formal counterexamples and amended statements proved in `Papers/arxiv-2602.08712/`.

### 1. Constant Factor in the $d = 1$ Critical-Rate Asymptotic Formula (Section 4.3, lines 141–143)

- **Compiled location**: Section 4.3 (*Tom Liggett's result*), `main_15.tex`, lines 141–143.
- **Original statement**: The paper quotes Tom Liggett's critical-rate scaling limit on finite homogeneous trees $T_{d, N}$ (where each site in the infinite tree has $d + 1$ neighbors and $T_{d, N}$ consists of sites at graph distance $\le N$ from the origin):
  $$\lim_{N \to \infty} N^2 \bigl(2 \sqrt{d}\, \lambda_c(N) - 1\bigr) = \frac{\pi^2}{2},$$
  and immediately specializes to $d = 1$ (where $T_{1, N} = I_N = \{-N, \dots, N\}$) to deduce $\lambda_c(N) \to 1/2$.
- **Note**:
  - For branching factor $d \ge 2$, the radial generator on $T_{d, N}$ satisfies the secular equation $d \sin((N + 2)\theta) = \sin(N \theta)$ with principal root $\theta_N \sim \pi / N$, giving $\lambda_c(d, N) = (2 \sqrt{d} \cos \theta_N)^{-1}$ and hence
    $$\lim_{N \to \infty} N^2 \bigl(2 \sqrt{d}\, \lambda_c(d, N) - 1\bigr) = \frac{\pi^2}{2}.$$
  - At $d = 1$, however, the $(N + 1) \times (N + 1)$ generator $A_N(\lambda)$ on $I_N = \{-N, \dots, N\}$ has characteristic polynomial recurrence $f_N(x) = (x + 1) f_{N-1}(x) - \lambda^2 f_{N-2}(x)$ with $f_0(x) = x + 1$ and $f_1(x) = (x + 1)^2 - 2\lambda^2$ (lines 132–133), whose exact principal eigenvalue is $-1 + 2\lambda \cos(\pi / (2(N + 1)))$ and whose exact critical birth rate is
    $$\lambda_c(N) = \frac{1}{2 \cos\!\left(\frac{\pi}{2(N + 1)}\right)} \qquad (N \ge 1).$$
    Because the angle is $\theta_N = \pi / (2(N + 1)) \sim \pi / (2N)$ rather than $\pi / N$, Taylor expansion yields
    $$\lim_{N \to \infty} N^2 \bigl(2 \lambda_c(N) - 1\bigr) = \frac{\pi^2}{8} \ne \frac{\pi^2}{2},$$
    while the limit $\pi^2 / 2$ holds in diameter units $(2N)^2$:
    $$\lim_{N \to \infty} (2N)^2 \bigl(2 \lambda_c(N) - 1\bigr) = \frac{\pi^2}{2}.$$
  - This constant factor does not affect any downstream claim in the paper: both $\lambda_c(N) > 1/2$ for all $N \ge 1$ and $\lim_{N \to \infty} \lambda_c(N) = 1/2$, as well as Theorem 1, remain completely valid.
- **Formalization & Counterexamples**:
  - Homogeneous tree scaling for all $d \ge 2$: `Papers.arxiv_2602_08712.tendsto_liggettTreeCriticalRate_scaling` in `Papers/arxiv-2602.08712/LiggettMatrix.lean`.
  - Sharp $d = 1$ scaling limits: `Papers.arxiv_2602_08712.tendsto_sq_mul_two_liggettCriticalRateAlg_sub_one` ($\pi^2 / 8$ in $N^2$), `Papers.arxiv_2602_08712.tendsto_two_mul_sq_mul_two_liggettCriticalRateAlg_sub_one` ($\pi^2 / 2$ in $(2N)^2$), and `Papers.arxiv_2602_08712.tendsto_sq_mul_two_boxCriticalRate_sub_one_of_ne_zero` in `Papers/arxiv-2602.08712/LiggettMatrix.lean` and `Papers/arxiv-2602.08712/EdgeSurvival.lean`.
  - Formal disproofs of the $\pi^2 / 2$ limit at $d = 1$: `Papers.arxiv_2602_08712.not_tendsto_sq_mul_two_liggettCriticalRateAlg_sub_one_pi_sq_div_two` (`Papers/arxiv-2602.08712/LiggettMatrix.lean`) and `Papers.arxiv_2602_08712.not_tendsto_sq_mul_two_boxCriticalRate_sub_one_pi_sq_div_two` (`Papers/arxiv-2602.08712/EdgeSurvival.lean`).

## Source & Attribution

- **Title**: *How far from the edge need a population be to survive? A probability model*
- **Author(s)**: Rinaldo B. Schinazi
- **Copyright**: Copyright © 2026 Rinaldo B. Schinazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.08712 (`arXiv:2602.08712v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Formalization Scope

Consider a continuous-time branching random walk (BRW) on $\mathbb{Z}$ in which each individual independently dies at rate $1$ and gives birth onto each nearest-neighbor site $y$ with $|x - y| = 1$ at rate $\lambda > 0$, with no restriction on the number of individuals per site. Restricting the process to the finite interval $I_N = \{-N, -N + 1, \dots, N - 1, N\}$ suppresses all births across the boundary $\{-N, N\}$.

Every construction, intermediate argument, spectral calculation, and main theorem in `main_15.tex` is formalized from first principles under standard Lean axioms:

1. **Simultaneous Graphical Construction & Monotone Couplings (`Construction.lean`)**: Constructs the continuous-time branching random walk simultaneously on $\mathbb{Z}$ and on all spatial domains $S \subseteq \mathbb{Z}$ (including $I_N$) on a single canonical Ulam–Harris product probability space `brwMeasure`, proving pathwise and distributional monotonicity in $N$ (`survivesOn_mono_domain`, `measure_survivesOn_boxSet_mono`) as well as monotonicity in $\lambda$ via independent $\lambda_1 / \lambda_2$ Bernoulli coin-flip thinning of rate-$\lambda_2$ Poisson arrival streams (`coinFilteredAliveParticles_subset_aliveParticles`, `hasLaw_thinnedStreamCount_poissonMeasure`).
2. **Multi-Type Generator, Chebyshev Spectrum & Tree Asymptotics (`LiggettMatrix.lean`)**: Formalizes the folded distance-type adjacency matrix $C_N$ and generator $A_N(\lambda) = -I + \lambda C_N$ on $\{0, 1, \dots, N\}$, the characteristic polynomial recurrence $f_N(x) = (x + 1) f_{N-1}(x) - \lambda^2 f_{N-2}(x)$ with $f_0(x) = x + 1$ and $f_1(x) = (x + 1)^2 - 2\lambda^2$, the complete Chebyshev eigenvalue spectrum $-1 + 2\lambda \cos((2k + 1)\pi / (2(N + 1)))$, the principal positive eigenvector $v_N(j) = \cos(j\pi / (2(N + 1)))$, the critical rate $\lambda_c(N) = (2\cos(\pi / (2(N + 1))))^{-1}$ (with $\lambda_c(1) = \sqrt{2}/2$, $\lambda_c(2) = \sqrt{3}/3$, $\lambda_c(N) > 1/2$, strict decrease in $N \ge 1$, and $\lambda_c(N) \to 1/2$), and Liggett's critical-rate scaling on homogeneous trees $T_{d, N}$ for $d \ge 2$ versus $d = 1$.
3. **Multi-Type Mean Semigroup (`RenewalSimplex.lean`, `MeanSemigroup.lean`)**: Decomposes alive lineages on $I_N$ by distance $|x| \in \{0, \dots, N\}$ from the origin, evaluates renewal-simplex expectations $e^{-t} (\lambda t)^n / n!$, proves almost-sure finiteness and integrability of population counts, and proves from first principles that $\mathbb{E}[X_t] = \eta_0 \exp(t A_N(\lambda))$ (`integral_typePopCount_eq_vecMul_liggettMeanMatrix`, `integral_typePopCount_single_eq_liggettMeanMatrix`).
4. **Non-Explosion, Extinction & Supercritical Survival Criteria (`GenealogicalCriterion.lean`, `BranchingSurvival.lean`, `SupercriticalSurvival.lean`)**: Proves almost-sure non-explosion (`ae_finite_totalAliveParticles`), almost-sure equivalence between continuous-time survival and genealogical survival (`survivesOn_ae_eq_genSurvivesOn`), monotonicity of survival probability in $\lambda$ (`measure_survivesOn_mono_rate`), unified subharmonic/critical extinction (`diesOutOn_of_subharmonic`, covering $\lambda \le \lambda_c(N)$ including criticality), second-moment supercritical survival (`survivesOn_pos_of_eigenfunction`), the whole-line threshold $\lambda = 1/2$ (`survives_univ_pos_iff`), the finite-box threshold $\lambda_c(N)$ (`survives_boxSet_pos_iff_criticalRateAlg_lt`), and the Athreya–Ney positive-eigenvalue criterion (`survives_boxSet_pos_iff_exists_pos_eigenvalue`).
5. **Critical Box Radius & Theorem 1 (`EdgeSurvival.lean`)**: Defines the probabilistic critical rate `boxCriticalRate` and critical box half-width $N_c = \min\{N \ge 1 : \lambda > \lambda_c(N)\} \ge 2$, establishes the global regimes $\lambda \le 1/2$ (`diesOut_boxSet_of_le_half`) and $\lambda > \sqrt{2}/2$ (`survives_boxSet_pos_of_sqrt_two_div_two_lt`), proves **Theorem 1** (`theorem_1_single_origin` and `theorem_1_of_ne_zero`), and exhibits concrete threshold evaluations at $\lambda = 3/5$, $\sqrt{2}/2$, and $11/20$.

## Module Map

- [`Papers/arxiv-2602.08712.lean`](Papers/arxiv_2602_08712/): Root umbrella re-exporting all modules in `namespace Papers.arxiv_2602_08712`.
- [`Papers/arxiv-2602.08712/Construction.lean`](Papers/arxiv_2602_08712/Construction.lean): Lattice intervals $I_N$, Ulam–Harris sample space `brwMeasure`, survival/extinction events, and monotone couplings in $N$ and $\lambda$.
- [`Papers/arxiv-2602.08712/LiggettMatrix.lean`](Papers/arxiv_2602_08712/LiggettMatrix.lean): Folded generator $A_N(\lambda)$, characteristic polynomial recurrence, Chebyshev spectrum, $\lambda_c(N)$, and $T_{d, N}$ scaling limits.
- [`Papers/arxiv-2602.08712/RenewalSimplex.lean`](Papers/arxiv_2602_08712/RenewalSimplex.lean): Distance-type slices and renewal-simplex expectations on single-ancestor trees.
- [`Papers/arxiv-2602.08712/MeanSemigroup.lean`](Papers/arxiv_2602_08712/MeanSemigroup.lean): Proof of the mean matrix exponential semigroup $M_N(t) = \exp(t A_N(\lambda))$.
- [`Papers/arxiv-2602.08712/GenealogicalCriterion.lean`](Papers/arxiv_2602_08712/GenealogicalCriterion.lean): Non-explosion, genealogical survival equivalence, and rate monotonicity.
- [`Papers/arxiv-2602.08712/BranchingSurvival.lean`](Papers/arxiv_2602_08712/BranchingSurvival.lean): Weighted generation functional and unified subharmonic/critical extinction ($\rho \le 1$).
- [`Papers/arxiv-2602.08712/SupercriticalSurvival.lean`](Papers/arxiv_2602_08712/SupercriticalSurvival.lean): Second-moment supercritical survival ($\rho > 1$), $\mathbb{Z}$ and $I_N$ survival dichotomies, and Athreya–Ney spectral criterion.
- [`Papers/arxiv-2602.08712/EdgeSurvival.lean`](Papers/arxiv_2602_08712/EdgeSurvival.lean): Probabilistic critical rate $\lambda_c(N)$, critical box radius $N_c$, global regimes, and Theorem 1.
- `## Formalization Notes`: Mathematical note on the $d = 1$ asymptotic constant in Section 4.3.

## Correspondence with `main_15.tex`

| Paper Reference (`main_15.tex`) | Mathematical Content | Lean Declaration (`Papers.arxiv_2602_08712`) |
|:--- |:--- |:--- |
| Section 1 (lines 58–66), Section 3 (line 86) | BRW on $\mathbb{Z}$ and restricted to $I_N = \{-N, \dots, N\}$; boundary degrees $1$ vs interior degrees $2$ | `boxSet`, `boxFinset`, `card_neighbors_boxFinset_left`, `card_neighbors_boxFinset_right`, `card_neighbors_boxFinset_interior`, `isBornTree`, `survivesOn`, `diesOutOn` (`Construction.lean`) |
| Section 2 (line 69), Section 4.3 (lines 107–109) | Extinction for $\lambda \le 1/2$ for all $N$; survival for $\lambda > \sqrt{2}/2$ for all $N \ge 1$ | `diesOut_boxSet_of_le_half`, `measure_diesOutOn_boxSet_eq_one_of_le_half`, `survives_boxSet_pos_of_sqrt_two_div_two_lt` (`EdgeSurvival.lean`) |
| Section 2, **Theorem 1** (line 76) & Section 4.3 (lines 145–151) | For $1/2 < \lambda \le \sqrt{2}/2$, existence of $N_c \ge 2$ with a.s. extinction on $I_N$ for $N < N_c$ and positive survival probability for $N \ge N_c$ | `criticalBoxRadiusAlg`, `criticalBoxRadius`, `two_le_criticalBoxRadiusAlg`, `theorem_1_single_origin`, `theorem_1_of_ne_zero` (`EdgeSurvival.lean`) |
| Section 4.1 (lines 91–98) | Simultaneous graphical construction on $\mathbb{Z}$ and $I_N$ for all $N \ge 1$ | `brwMeasure`, `nodeLocalMeasure`, `singleTreeMeasure`, `aliveParticles`, `totalAliveParticles` (`Construction.lean`) |
| Section 4.2 (lines 99–104) | Monotonicity in $\lambda$ via $\lambda_1 / \lambda_2$ coin-flip birth filtering; monotonicity in $N$ | `coinFilteredAliveParticles_subset_aliveParticles`, `hasLaw_thinnedStreamCount_poissonMeasure`, `measure_survivesOn_boxSet_mono` (`Construction.lean`), `measure_survivesOn_mono_rate` (`GenealogicalCriterion.lean`) |
| Section 4.3 (lines 108–110) | Whole-line BRW on $\mathbb{Z}$ survives iff $\lambda > 1/2$ | `diesOut_univ_of_le_half`, `survives_univ_pos_of_half_lt`, `survives_univ_pos_iff` (`SupercriticalSurvival.lean`), `criticalRate_univ_eq_half` (`EdgeSurvival.lean`) |
| Section 4.3 (lines 111–116, 138) | Probabilistic critical rate $\lambda_c(N) = \inf\{\lambda > 0 : P_\lambda(A_t(N) \ge 1\ \forall t) > 0\}$, dichotomy at $\lambda_c(N)$, and extinction at $\lambda = \lambda_c(N)$ | `boxCriticalRate`, `boxCriticalRate_eq_liggettCriticalRateAlg`, `diesOut_boxSet_at_boxCriticalRate`, `survives_boxSet_pos_iff_boxCriticalRate_lt` (`EdgeSurvival.lean`) |
| Section 4.3 (lines 117–129) | Multi-type distance representation on $\{0, \dots, N\}$, generator $A_N$, and $M_N(t) = \exp(A_N t)$ | `liggettAdjMatrix`, `liggettGenerator`, `liggettMeanMatrix` (`LiggettMatrix.lean`), `integral_typePopCount_single_eq_liggettMeanMatrix` (`MeanSemigroup.lean`) |
| Section 4.3 (lines 130–139) | Characteristic polynomial recurrence $f_N(x) = (x + 1) f_{N-1}(x) - \lambda^2 f_{N-2}(x)$, $A_N = -I + \lambda C_N$, Athreya–Ney positive eigenvalue criterion, $\lambda_c(1) = \sqrt{2}/2$, $\lambda_c(2) = \sqrt{3}/3$ | `liggettCharpoly_succ_succ`, `liggettCharpoly_zero`, `liggettCharpoly_one`, `hasEigenvalue_liggettGenerator_iff_adjMatrix`, `isLeast_liggettCriticalRateAlg`, `liggettCriticalRateAlg_one`, `liggettCriticalRateAlg_two` (`LiggettMatrix.lean`), `survives_boxSet_pos_iff_exists_pos_eigenvalue` (`SupercriticalSurvival.lean`) |
| Section 4.3 (lines 141–143) | Convergence $\lambda_c(N) \to 1/2$, $\lambda_c(N) > 1/2$, and asymptotic scaling on $T_{d, N}$ ($d \ge 2$) vs $I_N$ ($d = 1$) | `half_lt_liggettCriticalRateAlg`, `tendsto_liggettCriticalRateAlg`, `tendsto_liggettTreeCriticalRate_scaling`, `tendsto_sq_mul_two_liggettCriticalRateAlg_sub_one`, `tendsto_two_mul_sq_mul_two_liggettCriticalRateAlg_sub_one` (`LiggettMatrix.lean`), `tendsto_boxCriticalRate_of_ne_zero` (`EdgeSurvival.lean`) |
