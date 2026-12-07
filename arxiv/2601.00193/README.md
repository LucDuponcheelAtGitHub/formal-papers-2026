# Formalization of `arXiv:2601.00193v1` (Ding–Peng–Wang)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Lisen Ding, Xiangyi Peng, and Dongling Wang,
*Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation*
(`V2.tex`, `arXiv:2601.00193v1`), inside
`namespace Papers.arxiv_2601_00193` and organized under [Papers/arxiv_2601_00193/](Papers/arxiv_2601_00193/).

All formalized definitions, theorems, and counterexamples use **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and zero external
megatheorems.

## Source & Attribution

- **Title**: *Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation*
- **Author(s)**: Lisen Ding, Xiangyi Peng, Dongling Wang
- **Copyright**: Copyright © 2026 Lisen Ding, Xiangyi Peng, Dongling Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00193 (`arXiv:2601.00193v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- Every mathematical section, lemma, theorem, corollary, conservative energy invariant, solvability
  proof, error estimate, perturbation stability bound, and exact/initial benchmark problem in
  `V2.tex` is formalized on canonical shared carriers (`ZMod M → ℝ`
  with `[NeZero M]` bridged to $M$-periodic `ℤ → ℝ` sequences, `Matrix.periodicLaplacian M`,
  `EuclideanSpace ℝ (ZMod M)`, `exists_zero_of_quadratic_inner_lower_bound`, Crank-Nicolson
  differentiation bounds from `PaperLib`, and `discrete_gronwall_prod_general` from `Mathlib`).
- Four mathematical discrepancies discovered during formalization are documented with explicit,
  standard-Lean-axioms counterexamples in [Formalization Notes](#formalization-notes),
  [ErrataCounterexamples.lean](Papers/arxiv_2601_00193/ErrataCounterexamples.lean), and
  [Step1L2Counterexample.lean](Papers/arxiv_2601_00193/Step1L2Counterexample.lean):
  1. Unpinned periodic Poincaré-Sobolev bounds (Lemma 2.1, Corollaries 5.1–5.2), resolved
     via both zero-mean/zero-node sharp bounds and the unconditional inhomogeneous energy
     `fullErrorEnergy`;
  2. $C^6$ vs. $C^5$ regularity in compact Padé second-derivative truncation (Lemma 2.3(3));
  3. Summation index typo `|u^{k-1/2}|_1^2` in Corollary 4.1, Eq. (4.4) (formalized faithfully as
     `fineEnergy` vs. `fineEnergyLiteral`);
  4. Step I unconditional uniqueness (Theorem 4.2) and literal-$L^2$ perturbation stability
     (Theorem 5.4), resolved under the coarse time-step conditions
     `2 * step1StabilityRate μ L E₀ * coarseTimeStep T N_c < 1` (`step1Solution_unique`) and
     `2 * step1StabilityRate μ L E₀ * coarseTimeStep T N_c < 1 / 3` (`step1_perturbation_stability`,
     bounding `stepSliceEnergy` and `‖ε_c q‖²` by initial `stepSliceEnergy μ h ζ (σ_c 0)` per
     `V2.tex:1162`, whereas `step3_perturbation_l2_stability` achieves literal `‖ζ‖²`), backed by
     both a pure-rational $M = 4$ pitchfork counterexample (`counterexample_step1_nonunique_and_instability`)
     when the coarse time-step condition is dropped and a mesh-refinement family
     (`counterexample_step1_l2_rhs_instability`) refuting a mesh-independent literal `‖ζ‖²` RHS
     in Theorem 5.4 even when `2 * step1StabilityRate μ L E₀ * coarseTimeStep T N_c < 1 / 3`.
- Section 6 (`V2.tex:1180-1480`) introduces the benchmark manufactured/initial problems (Examples 6.1–6.2),
  exact and unknown-solution empirical refinement metrics (`maxSpaceTimeError`,
  `empiricalConvRate`, `maxTimeRefinementError`, `maxSpaceRefinementError`), and fixed-point
  iteration step (`IsNCDFixedPointStep` and `isNCDFixedPointStep_self_iff`), all formalized;
  empirical MATLAB R2023a error/CPU tables and the six convergence/CPU `.eps` plots (Figures 1–4)
  are outside the mathematical claims.

## Module Map

- [Defs.lean](Papers/arxiv_2601_00193/Defs.lean) — Periodic grid spaces `ZMod M → ℝ` and `IsPeriodicGridSeq`, finite
  difference operators, discrete inner products and norms, BBMB continuous problems and `continuousEnergy`,
  NCD/TTCD scheme predicates (`IsNCDSolution`, `IsStep1Solution`, `IsStep2Solution`,
  `IsStep3Solution`), discrete invariants (`coarseEnergy`, `fineEnergy`, `fineEnergyLiteral`),
  perturbation systems, and Section 6 benchmark definitions.
- [GridLemmas.lean](Papers/arxiv_2601_00193/GridLemmas.lean) — Lemmas 2.1, 2.2, 2.4, 2.5, 2.6, periodic Poincaré-Sobolev
  bounds (zero-node, zero-mean, and inhomogeneous $L^\infty \le L^{-1/2}\|w\| + \frac{\sqrt{L}}{2}|w|_1$),
  coercive compact slice energy bounds, and invertibility of `I + (h^2/12) δ_{xx}` (`padeLinearEquiv`).
- [TruncationError.lean](Papers/arxiv_2601_00193/TruncationError.lean) — Lemma 2.3 (`ContDiff ℝ 6` Padé and `ContDiff ℝ 5`
  first-derivative/advection fourth-order estimates), Section 3.1 discrete truncation equations, and
  uniform $\mathcal{O}(\tau_\eta^2 + h^4)$ / $\mathcal{O}(h^4)$ truncation error bounds.
- [ConservationSolvability.lean](Papers/arxiv_2601_00193/ConservationSolvability.lean) — Theorem 4.1 (`coarseEnergy_eq_initial`),
  Corollary 4.1 (`fineEnergy_eq_initial`), Remark 4.1 (`step1_apriori_bounds`, `step3_apriori_bounds`),
  Theorem 4.2 (`exists_step1Solution`, `step1Solution_unique`, `existsUnique_step1Solution`), and
  Theorem 4.3 (`existsUnique_step3Solution`).
- [CoarseConvergence.lean](Papers/arxiv_2601_00193/CoarseConvergence.lean) — Crank-Nicolson Gronwall lemma, NCD and Step I
  $\mathcal{O}(\tau_c^2 + h^4)$ convergence in `fullErrorEnergy` (`step1_full_convergence`),
  Theorem 5.1 (`step1_h1_convergence`), unconditional $L^2$/$L^\infty$ bounds (`step1_l2_max_convergence`),
  and Corollary 5.1 (`step1_l2_max_of_sum_eq_zero`).
- [Step2Convergence.lean](Papers/arxiv_2601_00193/Step2Convergence.lean) — Theorem 5.2: Step II linear interpolation $\mathcal{O}(\tau_c^2 + h^4)$
  $L^2$ convergence, unconditional $L^\infty$ bound (`step2_rough_max_unconditional`), and $h^2$-weighted
  auxiliary $L^2$/$L^\infty$ estimates for $w_f$.
- [FineConvergence.lean](Papers/arxiv_2601_00193/FineConvergence.lean) — Step III error system (`step3Error_step_eq`,
  `step3Error_aux_eq`, `fineErrorW_zero_l2_sq_le`), Theorem 5.3 (`step3_h1_convergence`,
  `step3_full_convergence`), Corollary 5.2 (`step3_l2_max_convergence`,
  `step3_l2_max_of_sum_eq_zero`), and Section 6 unknown-solution refinement metrics and fixed-point
  iteration characterization (`isNCDFixedPointStep_self_iff`).
- [Stability.lean](Papers/arxiv_2601_00193/Stability.lean) — Theorem 5.4: Step I perturbation stability under the coarse
  time-step condition (`step1_perturbation_stability`), unconditional Step III energy perturbation
  stability (`step3_perturbation_energy_stability`), and conditional Step III $L^2$ stability via
  `helmholtzCompactEquiv` (`step3_perturbation_l2_stability`).
- [BBMBExistence.lean](Papers/arxiv_2601_00193/BBMBExistence.lean) — Continuous energy conservation
  (`continuousEnergy_eq_zero_time`), verification of Examples 6.1 and 6.2 (`isBBMBSolutionWithSource_exm1`,
  `isBBMBSystemWithSource_exm1`, `exm2Initial_*`), and existence of non-constant $C^7$ periodic solutions
  of the homogeneous BBMB problem via Fourier $L^2$/$\ell^1$ ODE existence
  (`exists_nonconstant_periodic_bbmbSolution`).
- [ErrataCounterexamples.lean](Papers/arxiv_2601_00193/ErrataCounterexamples.lean) — Self-contained counterexamples for the
  unpinned periodic Poincaré-Sobolev inequality, $C^5$ Padé error, fine-energy summation typo,
  and Step I large-$\tau_c$ bifurcation documented in [Formalization Notes](#formalization-notes).
- [Step1L2Stencil.lean](Papers/arxiv_2601_00193/Step1L2Stencil.lean) — Uniform inverse-Helmholtz `(I - K)⁻¹` smoothing bounds,
  midpoint-perturbation construction `step1_perturbation_from_midpoint`, and five-point stencil
  identities and left-patch bounds supporting the Step I $L^2$-RHS counterexample.
- [Step1L2Counterexample.lean](Papers/arxiv_2601_00193/Step1L2Counterexample.lean) — Midpoint-patch bounds and
  `counterexample_step1_l2_rhs_instability`, refuting a mesh-independent literal `‖ζ‖²` RHS in
  Theorem 5.4 even under the coarse time-step condition.

## Formalization Notes

Verified mathematical discrepancies in `V2.tex` (`arXiv:2601.00193v1`,
*Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation* by Lisen
Ding, Xiangyi Peng, and Dongling Wang), all formalized with standard-Lean-axioms counterexamples
in [ErrataCounterexamples.lean](Papers/arxiv_2601_00193/ErrataCounterexamples.lean) and
[Step1L2Counterexample.lean](Papers/arxiv_2601_00193/Step1L2Counterexample.lean) (using the inverse Helmholtz stencil
estimates in [Step1L2Stencil.lean](Papers/arxiv_2601_00193/Step1L2Stencil.lean)).

1. **Periodic discrete Poincaré-Sobolev inequalities missing zero-mean / zero-node condition**
   - **Location**: Section 2, Lemma 2.1 (`V2.tex:220-225`), and downstream
     applications in Section 5: Eq. (5.5) (`V2.tex:673-675`),
     Corollary 5.1 (Eqs. (5.15)–(5.16), `V2.tex:828-836`),
     Step II estimate Eq. (5.20) (`V2.tex:883`), and
     Corollary 5.2 (Eqs. (5.34)–(5.35), `V2.tex:1107-1114`).
   - **Discrepancy**: The lemma states $\|w\|_\infty \le \frac{\sqrt{L}}{2}|w|_1$ and
     $\|w\| \le \frac{L}{\sqrt{6}}|w|_1$ for every periodic grid function $w \in \mathcal{W}_h$.
     Because constants are periodic and have $|w|_1 = 0$, the inequalities fail without a
     zero-mean ($\sum_{p=1}^M w_p = 0$) or zero-node ($\exists p,\, w_p = 0$) assumption, and
     numerical solution errors at $t_k > 0$ need not preserve zero spatial mean.
   - **Counterexamples**:
     - `Papers.arxiv_2601_00193.counterexample_grid_poincare_sobolev`: $w \equiv 1$ on any
       `ZMod M` (`[NeZero M]`) has $|w|_1 = 0$, $\|w\|_\infty = 1$, and $\|w\| = \sqrt{L}$.
     - `Papers.arxiv_2601_00193.counterexample_bbmb_error_poincare_sobolev`: for the smooth
       ($C^7$), periodic, spatially non-constant BBMB solution with $\mu = \lambda = 1$, $L = 2$,
       $\phi(x) = \cos(2\pi x)$ on $M = 2$, $N_c = 1$, $\beta_\tau = 1$, and arbitrarily small
       $0 < T < \tau_{\max}$, the constant state $(u_{\mathrm{num}}, w_{\mathrm{num}}) = (1, 0)$
       solves Steps I–III, yet $e^1 = U^1 - 1$ is nonzero and spatially constant on `ZMod 2`, so
       $|e^1|_1 = 0 < \|e^1\|$ and $|e^1|_1 = 0 < \|e^1\|_\infty$.
   - **Resolution**: [GridLemmas.lean](Papers/arxiv_2601_00193/GridLemmas.lean) proves the sharp periodic Poincaré-Sobolev
     inequalities under `sum = 0` or `∃ p, w p = 0`, together with the unconditional inhomogeneous
     Sobolev bound `gridMaxNorm_le_l2_add_h1` ($\|w\|_\infty \le \frac{1}{\sqrt{L}}\|w\| +
     \frac{\sqrt{L}}{2}|w|_1$). Replacing $|e|_1^2$ by the coercive full energy
     $\widetilde{G}(e, \rho) = \|e\|^2 + |e|_1^2 + \frac{h^2}{12}\|\rho\|^2 -
     \frac{h^4}{144}|\rho|_1^2$ establishes the claimed $\mathcal{O}(\tau_c^2 + h^4)$ and
     $\mathcal{O}(\tau_c^2 + \tau_f^2 + h^4)$ $H^1$, $L^2$, and $L^\infty$ estimates
     unconditionally (`step1_full_convergence`, `step1_l2_max_convergence`,
     `step2_rough_max_unconditional`, `step3_full_convergence`, `step3_l2_max_convergence`).
     Note also that `step1_full_convergence` and `step1_h1_convergence` absorb Theorem 5.1's
     explicit $2 C_1 \tau_c < 1/3$ condition (`V2.tex:656`) into the threshold
     $\tau_c^2 + h^4 \le 1 / C$.

2. **Compact Padé second-derivative approximation requires $C^6$ rather than $C^5$ regularity (and $C^7$ for $\delta_t Q$)**
   - **Location**: Section 2, Lemma 2.3(3) (`V2.tex:242-252`), Section 3.1 Eq. (3.4) (`V2.tex:358-364`),
     and Section 5 Theorems 5.1–5.3 (`V2.tex:654-660, 845-852, 944-950`).
   - **Discrepancy**: Lemma 2.3(3) assumes $f \in C^5[x_{p-1}, x_{p+1}]$ for
     $f''(x_p) = \delta_{xx} F_p - \frac{h^2}{12}\delta_{xx}\widehat{F}_p + \mathcal{O}(h^4)$,
     whereas the sixth derivative enters at leading order $\mathcal{O}(h^4)$, so $C^5$ regularity
     is insufficient. Consequently, the temporal difference bound
     $|\delta_t^\eta (Q_\eta)_p^{l-1/2}| \le C h^4$ in Eq. (3.4) applies the $C^6$ Padé bound to
     $u_t$, requiring $C^7$ space-time regularity (`ContDiff ℝ 7 u`). In particular, Theorem 5.2's
     printed assumption $u \in C^{4,2}(\bar{\Omega}\times [0,T])$ (`V2.tex:847`) is insufficient
     because Theorem 5.2 relies on Theorem 5.1 (`V2.tex:880-884`) and Eq. (3.4).
   - **Counterexample**:
     - `Papers.arxiv_2601_00193.c5PadeCounterexample`,
       `Papers.arxiv_2601_00193.counterexample_secondDerivPade_not_isBigO`, and
       `Papers.arxiv_2601_00193.counterexample_secondDerivPade_grid`: $f(x) = |x|^{11/2} \in
       C^5(\mathbb{R})$ (and a $2$-periodic $C^5$ extension) yields Padé truncation error
       $\frac{17}{8} h^{7/2} \notin \mathcal{O}(h^4)$ at $x_p = 0$.
   - **Resolution**: [TruncationError.lean](Papers/arxiv_2601_00193/TruncationError.lean) proves the $\mathcal{O}(h^4)$
     Padé second-derivative bound cleanly under `ContDiff ℝ 6` (`abs_secondDerivPade_le` and
     `secondDerivPade_isBigO`), and `exists_truncation_bounds` as well as Theorems 5.1–5.3
     ([CoarseConvergence.lean](Papers/arxiv_2601_00193/CoarseConvergence.lean),
     [Step2Convergence.lean](Papers/arxiv_2601_00193/Step2Convergence.lean),
     [FineConvergence.lean](Papers/arxiv_2601_00193/FineConvergence.lean)) explicitly assume
     `ContDiff ℝ 7 u`.

3. **Fine-grid discrete energy summation index typo**
   - **Location**: Section 4.1, Corollary 4.1 (Eq. (4.4), `V2.tex:511-520`).
   - **Discrepancy**: Eq. (4.4) prints $|u^{k-1/2}|_1^2$ (constant in the
     summation index $n$) inside $\sum_{n=1}^k$, and cites Step I Eqs. (3.6a)–(3.6d)
     instead of Step III Eqs. (3.9a)–(3.9d).
   - **Counterexample**:
     - `Papers.arxiv_2601_00193.counterexample_fineEnergyLiteral_not_conserved`: an explicit
       smooth periodic TTCD solution on $M = 4$, $L = 4$, $T = 1$, $\mu = \lambda = 1$, $N_c = 1$,
       $\beta_\tau = 2$ satisfies `fineEnergy k = fineEnergy 0` while the literal printed expression
       `fineEnergyLiteral` satisfies `fineEnergyLiteral 2 ≠ fineEnergyLiteral 0`.
   - **Resolution**: [ConservationSolvability.lean](Papers/arxiv_2601_00193/ConservationSolvability.lean) proves
     conservation `fineEnergy_eq_initial` for the intended $n$-indexed invariant `fineEnergy`.

4. **Step I (NCD) unconditional uniqueness and literal-$L^2$ perturbation stability**
   - **Location**: Section 4.2, Theorem 4.2 (`V2.tex:540-542`), and Section 5.4, Theorem 5.4
     (`V2.tex:1165-1175`).
   - **Discrepancy**: First, although Step I admits a solution unconditionally (`exists_step1Solution`),
     without a coarse time-step smallness condition the nonlinear cubic-quadratic system on a
     coarse step can undergo a pitchfork bifurcation and admit distinct solutions from the same
     initial profile $\phi$ and zero perturbation $(\zeta, r) = (0, 0)$. Second, even when the
     coarse time-step condition holds (e.g., $\mu = \lambda = L = 1$, $T = 1/10$, $N_c = 1$,
     $\phi = 0$, $E_0 = 0$, $r = 0$, where $2 R_1 \tau_c = 1/4 < 1/3$), the Step I perturbation
     stability inequality in Theorem 5.4 states
     $\|(\tilde{\varepsilon}_c)^q\|^2 \le C(\sum_{n=1}^q \|r^{n-1/2}\|^2 + \|\zeta\|^2)$
     with only the $L^2$ norm $\|\zeta\|^2$ on the right-hand side and a mesh-independent constant
     $C$; for unconstrained initial grid perturbations $\zeta$, nonlinear mode transfer amplifies
     the solution in $L^2$ relative to $\|\zeta\|$ as $M \to \infty$ ($\|\varepsilon_c^1\| \gtrsim M$
     while $\|\zeta\| = \mathcal{O}(\sqrt{M})$), so no mesh-independent $C$ exists for literal
     $\|\zeta\|^2$.
   - **Counterexamples**:
     - `Papers.arxiv_2601_00193.counterexample_step1_nonunique_and_instability`
       ([ErrataCounterexamples.lean](Papers/arxiv_2601_00193/ErrataCounterexamples.lean)): an explicit pure-rational
       pitchfork counterexample on $M = 4$, $L = 4$, $T = 1$, $\mu = 1/3$, $\lambda = 1/2$, $N_c = 1$
       with smooth $4$-periodic initial datum $\phi(x) = -\frac{3095}{66}\cos(\pi x)$ admitting
       two distinct Step I solutions, refuting both unconditional Step I uniqueness (`V2.tex:541`)
       and unconditional Step I perturbation stability (Theorem 5.4).
     - `Papers.arxiv_2601_00193.counterexample_step1_l2_rhs_instability`
       ([Step1L2Counterexample.lean](Papers/arxiv_2601_00193/Step1L2Counterexample.lean), supported by
       [Step1L2Stencil.lean](Papers/arxiv_2601_00193/Step1L2Stencil.lean)): an explicit pure-rational family on $M = 2k$
       ($k \ge 500$), $L = 1$, $\mu = \lambda = 1$, $T = 1/10$, $N_c = 1$, $\phi = 0$, $E_0 = 0$,
       $r = 0$ satisfying `2 * step1StabilityRate 1 1 0 * coarseTimeStep (1 / 10) 1 < 1 / 3`
       and `IsStep1PerturbationDiff` with $0 < \|\zeta\|^2$ and $\|\varepsilon_c^1\|^2 / \|\zeta\|^2 \to \infty$
       as $M \to \infty$, refuting any mesh-independent constant $C$ for literal $\|\zeta\|^2$ in
       Theorem 5.4 even under the coarse time-step condition.
   - **Resolution**: [ConservationSolvability.lean](Papers/arxiv_2601_00193/ConservationSolvability.lean) (`step1Solution_unique`,
     `existsUnique_step1Solution`) proves uniqueness under the explicit coarse time-step condition
     `2 * step1StabilityRate μ L E₀ * coarseTimeStep T N_c < 1`, and [Stability.lean](Papers/arxiv_2601_00193/Stability.lean)
     (`step1_perturbation_stability`) proves energy and $L^2$ perturbation stability under
     `2 * step1StabilityRate μ L E₀ * coarseTimeStep T N_c < 1 / 3`, bounding both
     `stepSliceEnergy μ h (ε_c q) (σ_c q)` and `‖ε_c q‖²` by `∑ ‖r n‖² + stepSliceEnergy μ h ζ (σ_c 0)`
     (matching the slice-energy inner product on `V2.tex:1162`), while Step III's linear scheme
     (`step3_perturbation_l2_stability`) achieves literal `‖ζ‖²` unconditionally in space via
     `(I - μ K)⁻¹`.

5. **Minor typographical notes in proofs**
   - `V2.tex:706-708, 771-775, 801`: several intermediate display lines drop a square on
     $\|\delta_t^c (Q_c)^{q-1/2}\|$ or omit a $\lambda$ factor, and `V2.tex:936` writes $0 \le k \le N_f$
     for the step equation (valid on $1 \le k \le N_f$), while `V2.tex:1004` prints $U^{k-1}$ for
     $U^{k-1/2}$, `V2.tex:1052, 1063` omit the square on $\|\rho^{k-1/2}\|$, and `V2.tex:1070`
     drops $\frac{h^2}{12}$/other norm terms adjusted in our coercive energy `fullErrorEnergy`.
     All resulting discrete convergence and stability theorems hold cleanly and are formalized
     in [CoarseConvergence.lean](Papers/arxiv_2601_00193/CoarseConvergence.lean), [Step2Convergence.lean](Papers/arxiv_2601_00193/Step2Convergence.lean),
     [FineConvergence.lean](Papers/arxiv_2601_00193/FineConvergence.lean), and [Stability.lean](Papers/arxiv_2601_00193/Stability.lean).
