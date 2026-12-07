# Estimates of $mm$-entropy of a stable Lévy process (`arXiv:2605.28204v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Viktor Khamzin and Mikhail Lifshits, *Estimates of $mm$-entropy of a
stable Lévy process* (`arXiv:2605.28204v1`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The following mathematical boundary conditions are omitted in the compiled statements of
`mm_stable_J0C_260626.tex` (`arXiv:2605.28204v1`) and are
explicitly included in the formalized theorems.

### 1. Non-degeneracy and mass range in Theorem 1.1 (Section 1.3, Eq. (2); `mm_stable_J0C_260626.tex:197-202`)

- **Source statement**: *"For every $\delta > 0$ there exist positive constants $B_-, B_+$ such
  that for all sufficiently small $\varepsilon > 0$ it is true that
  $B_- \varepsilon^{-\alpha} |\ln \varepsilon| \le H^{mm}(\varepsilon, \delta) \le
  B_+ \varepsilon^{-\alpha} |\ln \varepsilon|$."*
- **Issue**:
  1. In Section 1.2 (Eq. (1), `mm_stable_J0C_260626.tex:126-128`), the Lévy measure parameters
     satisfy $d_1, d_2 \ge 0$. When $d_1 = d_2 = 0$, the Lévy measure $\nu = 0$, so $X(t) = at$ is
     deterministic and $\mathcal{P}$ is a Dirac mass on $\mathbb{D}[0, 1]$; consequently
     $N^{mm}(\varepsilon, \delta) = 1$ and $H^{mm}(\varepsilon, \delta) = 0$ for all
     $\varepsilon > 0$ and $0 < \delta < 1$, violating $B_- \varepsilon^{-\alpha} |\ln \varepsilon|
     \le H^{mm}(\varepsilon, \delta)$ for any $B_- > 0$. Verified in
     `counterexample_theorem11_degenerate` (`Papers/arxiv_2605_28204/Main.lean`).
  2. When $\delta \ge 1$, the empty cover covers all of $\mathbb{D}[0, 1]$ up to uncovered mass
     $\mathcal{P}(\mathbb{D}[0, 1]) = 1 \le \delta$, so $N^{mm}(\varepsilon, \delta) = 0$ and
     $H^{mm}(\varepsilon, \delta) = 0$, again violating the positive lower bound for any $B_- > 0$.
     Verified in `counterexample_theorem11_delta_ge_one` (`Papers/arxiv_2605_28204/Main.lean`).
- **Formalization**: Restrict the lower bound (`lower_bound_mmEntropy` in `LowerBound.lean` and
  `theorem_mmEntropy_stable_levy` in `Main.lean`) to $0 < d_1 + d_2$ and $0 < \delta < 1$ (notice
  that in Section 2, `mm_stable_J0C_260626.tex:342-343`, the proof itself requires
  $1 - \frac{3\delta}{2} > 0$, i.e., $\delta < \frac{2}{3} < 1$, while the upper bound
  `upper_bound_mmEntropy` holds for all $\delta > 0$ and $d_1, d_2 \ge 0$).

### 2. Boundary jump times, coincident jump times, and zero-slope denominator in Lemma 4.1 (Section 4.2; `mm_stable_J0C_260626.tex:630-634`)

- **Source statement**: For two step trajectories $f(x) = ax + \sum_{k=1}^n v_k \mathbf{1}_{x \ge t_k}$
  and $g(x) = ax + \sum_{k=1}^n u_k \mathbf{1}_{x \ge s_k}$ on $[0, 1]$ with
  $0 \le t_1 \le \dots \le t_n \le 1$ and $0 \le s_1 \le \dots \le s_n \le 1$, if $(u, s)$ lies in
  the cube centered at $(v, t)$ of edge length $\frac{r}{4(n + |a|)}$ (i.e., half-width
  $|v_k - u_k|, |t_k - s_k| \le h \le \frac{r}{8(n + |a|)}$; the proof at line 641 writes
  half-width $\frac{r}{4(n + |a|)}$), then $\rho(f, g) \le r$.
- **Issue**:
  1. **Zero denominator when $n = 0$ and $a = 0$**: The expression $\frac{r}{4(n + |a|)}$ divides
     by $0$ when $n = 0$ and $a = 0$ (`dist_stepTraj_zero_eq_zero` covers the $n = 0$ case
     unconditionally).
  2. **Boundary jumps at $t_k \in \{0, 1\}$ or $s_k \in \{0, 1\}$**: Every increasing
     homeomorphism $\theta : [0, 1] \to [0, 1]$ fixes $\theta(0) = 0$ and $\theta(1) = 1$, so it
     cannot align a jump of $f$ at $t_1 = 0$ (or $t_n = 1$) with a jump of $g$ at $s_1 \in (0, 1)$
     (or $s_n \in (0, 1)$). Specifically, for $a = 0$, $n = 1$, $r = 1/2$, $h = 1/16$,
     $v_1 = u_1 = 1$, $t_1 = 0$ (respectively $t_1 = 1$), and $s_1 = 1/16$ (respectively
     $s_1 = 15/16$), all stated inequalities hold, yet $\rho(f, g) \ge 1 > r$. Verified in
     `counterexample_lemma41_at_zero` and `counterexample_lemma41_at_one`
     (`Papers/arxiv_2605_28204/LargeJumps.lean`), and symmetrically for $s_k \in \{0, 1\}$.
  3. **Coincident jump times ($t_k = t_{k+1}$ or $s_k = s_{k+1}$)**: No homeomorphism $\theta$ can
     map two distinct times $s_1 < s_2$ to a single jump time $t_1 = t_2$. For $a = 0$, $n = 2$,
     $r = 1/2$, $h = 1/32$, $v = u = (1, 1)$, $t = (1/2, 1/2)$, and $s = (15/32, 17/32)$, all
     stated inequalities hold, yet $\rho(f, g) \ge 1 > r$. Verified in
     `counterexample_lemma41_coincident` (`Papers/arxiv_2605_28204/LargeJumps.lean`), and
     symmetrically for $s_k = s_{k+1}$.
- **Formalization**: Require $0 < n + |a|$, strictly increasing interior jump times
  $0 < t_1 < \dots < t_n < 1$ and $0 < s_1 < \dots < s_n < 1$ (which hold almost surely for the
  Poisson jump times in Lemma 3.2), and construct a piecewise-linear homeomorphism $\theta$
  mapping each $t_k$ to $s_k$ (`lemma_stepTraj_dist_le` in `Papers/arxiv_2605_28204/LargeJumps.lean`,
  which holds even at half-width $h \le \frac{r}{4(n + |a|)}$).

## Source & Attribution

- **Title**: *Estimates of $mm$-entropy of a stable Lévy process*
- **Author(s)**: Viktor Khamzin, Mikhail Lifshits
- **Copyright**: Copyright © 2026 Viktor Khamzin, Mikhail Lifshits (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.28204 (`arXiv:2605.28204v1`); arXiv math.PR (2026-05-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All results in `mm_stable_J0C_260626.tex` (Sections 1–4) are
formalized in `Papers/arxiv_2605_28204/` inside `namespace Papers.arxiv_2605_28204` on top of
canonical shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Skorokhod $J_1$ path space**: `ProbabilityTheory.SkorokhodD01`
  (`PaperLib.Probability.SkorokhodSpace.UnitInterval`,
  `PaperLib.Probability.SkorokhodSpace.Oscillation`), carrying Billingsley's separable $J_1$
  metric `dist` (`skorokhodJ1Dist`, inducing the Polish $J_1$ topology), oscillation modulus
  `oscillation`, and jump-count functional `jumpCountGt`.
- **Measure-metric ($mm$) entropy**: `InformationTheory.mmCoveringNumber` and
  `InformationTheory.mmEntropy` (`PaperLib.InformationTheory.Entropy.MmEntropy`).
- **Finite-variation $\alpha$-stable Lévy processes ($0 < \alpha < 1$)**: Poisson random measure
  construction `ProbabilityTheory.fvPrmProcess`, `ProbabilityTheory.fvPrmD01`,
  `ProbabilityTheory.fvStableLaw`, and $1/\alpha$-self-similarity `ProbabilityTheory.fvPrmRescaledD01`
  (`PaperLib.Probability.LevyProcess.FiniteVariationJumps`,
  `PaperLib.Probability.LevyProcess.FiniteVariationProcess`,
  `PaperLib.Probability.LevyProcess.FiniteVariationStable`).
- **Etemadi maximal inequality**: `ProbabilityTheory.measureReal_sSup_Icc_gt_three_mul_le_of_isCadlag`
  (`PaperLib.Probability.FunctionalLimit.EtemadiMaximal`).

Every theorem and helper lemma is verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Section 5 of the
preprint contains only informal remarks on open directions ($\alpha \ge 1$ in Section 5.1 and
the two-parametric setting $\varepsilon, \delta \to 0$ in Section 5.2) without numbered
definitions, lemmas, or theorems.

## Module Map

- `Papers/arxiv_2605_28204/Defs.lean`: Tail intensity $G(r) = \frac{d_1 + d_2}{\alpha} r^{-\alpha}$,
  $\alpha$-stable Lévy process `stableLevyD01`, Borel law `stableLevyLaw`, jump-band split
  $X = X^\varepsilon + X_\varepsilon$ (`largeJumpD01`, `smallJumpD01`), independence of jump bands,
  small-jump $1/\alpha$-self-similarity, and Borel measurability of uniform distance `unifDistD01`.
- `Papers/arxiv_2605_28204/LowerBound.lean`: Jump-count sandwich (Remark 2.1, Eq. (3)), $J_1$-ball
  intersection probability bound via Poisson order statistics (Lemma 2.2), typical trajectory
  concentration via Chebyshev bounds, and the asymptotic lower bound `lower_bound_mmEntropy`
  (Theorem 1.1 lower bound).
- `Papers/arxiv_2605_28204/LargeJumps.lean`: Additive $J_1$ perturbation inequality (Lemma 3.1),
  step-trajectory $J_1$ approximation (Lemma 4.1), boundary/coincident-jump counterexamples for
  Lemma 4.1, and the large-jump finite net `lemma_largeJump_net` (Lemma 3.2).
- `Papers/arxiv_2605_28204/SmallJumps.lean`: Half-integer rounding `roundHalf`, unit-crossing exit
  times `nextExit` and `tau`, and deterministic pathwise discretization `lemma_smallJump_discrete_net`
  (Lemma 4.2).
- `Papers/arxiv_2605_28204/SmallJumpsMeas.lean`: Unit-truncated stable process `unitTruncProcess`,
  single-jump magnitude bound, past-restriction invariance (`tau_eq_restrict_Ioc_of_lt`), and Borel
  measurability of stopped exit times (`measurable_min_tau`, `measurableSet_validLt`).
- `Papers/arxiv_2605_28204/SmallJumpsTail.lean`: Etemadi maximal inequality bound at $t = 0$ and
  strong-Markov dyadic-grid exit-time tail estimates (`prob_tau_le_bound`, `prob_tau_sub_le_bound`).
- `Papers/arxiv_2605_28204/SmallJumpsNet.lean`: Rescaled small-jump net `lemma_smallJump_net`
  (Lemma 3.3).
- `Papers/arxiv_2605_28204/Main.lean`: Sum-net assembly `upper_bound_mmEntropy` (Section 3), the
  full two-sided asymptotic theorem `theorem_mmEntropy_stable_levy` (Theorem 1.1), and the
  verified boundary counterexamples `counterexample_theorem11_degenerate` and
  `counterexample_theorem11_delta_ge_one`.

## Source Correspondence

| Source Item (`mm_stable_J0C_260626.tex`) | Lean Declaration (`Papers.arxiv_2605_28204`) | Module |
|---|---|---|
| Eq. (1) (Section 1.2) | `stableLevyD01`, `stableLevyLaw` | `Defs.lean` |
| Theorem 1.1 (Eq. (2)) | `theorem_mmEntropy_stable_levy` | `Main.lean` |
| Remark 2.1, Eq. (3) | `remark_jumpCount_sandwich` | `LowerBound.lean` |
| Lemma 2.2 | `lemma_ball_inter_jumpCount_le` | `LowerBound.lean` |
| Eq. (4) ($G(\varepsilon)$ & Poisson jump counts) | `tailIntensity`, `hasLaw_jumpCountGt_stableLevyLaw` | `Defs.lean` |
| Section 2 lower bound proof | `lower_bound_mmEntropy` | `LowerBound.lean` |
| Split $X = X^\varepsilon + X_\varepsilon$ (Eq. (12)) | `largeJumpD01`, `smallJumpD01`, `stableLevyD01_eq_add_split`, `indepFun_largeJumpD01_smallJumpD01` | `Defs.lean` |
| Lemma 3.1 | `lemma_skorokhod_add_le` | `LargeJumps.lean` |
| Lemma 3.2 | `lemma_largeJump_net` | `LargeJumps.lean` |
| Lemma 3.3 | `lemma_smallJump_net` | `SmallJumpsNet.lean` |
| Section 3 upper bound assembly | `upper_bound_mmEntropy` | `Main.lean` |
| Lemma 4.1 | `lemma_stepTraj_dist_le` | `LargeJumps.lean` |
| Lemma 4.2 | `lemma_smallJump_discrete_net` | `SmallJumps.lean` |
| Section 4.3 measurability & stopping-time tail bounds | `validLt_iff_tau_lt`, `measurableSet_validLt`, `prob_tau_le_bound`, `prob_tau_sub_le_bound` | `SmallJumpsMeas.lean`, `SmallJumpsTail.lean` |

See `## Formalization Notes` for boundary assumptions required in Lemma 4.1 and
Theorem 1.1.
