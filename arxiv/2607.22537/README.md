# A Uniqueness Result for Finite-State Mean Field Games with Non-Separable Hamiltonian

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alekos Cecchin, Luca Di Persio, and Nicola Fraccarolo,
*A uniqueness result for finite-state mean field games with non-separable Hamiltonian*
(`arXiv:2607.22537v1`, `Submission_arXiv.tex`, dated April 18, 2026).

## Formalization Notes

Notes recorded against `Submission_arXiv.tex` (`arXiv:2607.22537v1`, dated April 18, 2026) for
Alekos Cecchin, Luca Di Persio, and Nicola Fraccarolo, *A uniqueness result for finite-state mean
field games with non-separable Hamiltonian*.

### 1. Intermediate Display Signs and Threshold Constants in Section 2.3 (Theorem 1)

1. **Line 498 (inline inequality direction)**:
   In the proof of Step 1 of Theorem 1 (`Submission_arXiv.tex`, line 498), the
   second quadratic inequality for $p_- = \max\{-p, 0\}$ is printed as
   \[
     \frac{1}{2} A_-^2 - \frac{1}{2} B_-^2 + B_-(A - B) \le \frac{1}{2}(A_- - B_-)^2,
   \]
   whereas the estimate on line 496 uses the reverse inequality
   \[
     \frac{1}{2}(A_- - B_-)^2 \le \frac{1}{2} A_-^2 - \frac{1}{2} B_-^2 + B_-(A - B).
   \]
   Indeed, the identity
   \[
     \frac{1}{2} A_-^2 - \frac{1}{2} B_-^2 + B_-(A - B) - \frac{1}{2}(A_- - B_-)^2 = B_- A_+
     \ge 0
   \]
   shows that the reverse inequality holds universally (for example, at $A = 1, B = -1$, the
   left-hand side of line 498 equals $\frac{3}{2}$ while $\frac{1}{2}(A_- - B_-)^2 = \frac{1}{2}$).
   The valid inequality is formalized as
   `Papers.arxiv_2607_22537.le_half_negPart_sq_sub_add_negPart_mul` in
   `Papers/arxiv_2607_22537/MFGSystem.lean`.
2. **Lines 359 and 382 (typographical symbols in intermediate expansions)**:
   Line 359 omits the superscript $y$ on $\Delta \tilde{u}(x)$ (restored on line 367), and line 382
   prints $+$ instead of $-$ before
   $\tilde{\mu}(x)([\Delta^y \tilde{u}(x)]_- + b(x, \tilde{\mu}))$ (restored on line 388). Both
   steps are formalized in their mathematically intended form in
   `Papers.arxiv_2607_22537.hasDerivAt_dualityGap` (`Papers/arxiv_2607_22537/Uniqueness.lean`).
3. **Lines 305 vs. 579 and 592 (uniqueness threshold constant)**:
   Assumption `(A4)` (line 305) states $C_f > d(d - 1)[9 L_b^2 + 2 \|\Delta u\|_\infty L_b]$,
   whereas lines 579 and 592 use the slightly sharper threshold
   $K = (d - 1)[9 d L_b^2 + 2 \|\Delta u\|_\infty L_b]$
   (`Papers.arxiv_2607_22537.uniquenessThresholdSharp`). Since $K \le d(d - 1)[9 L_b^2 + 2
   \|\Delta u\|_\infty L_b]$ for all $L_b, \|\Delta u\|_\infty \ge 0$, both versions hold and are
   proved (`Papers.arxiv_2607_22537.mfg_uniqueness_sharp` and
   `Papers.arxiv_2607_22537.mfg_uniqueness`).

### 2. Omitted Pre-Coupling Control-Cost Difference in Section 2.4 (Corollary 1, Line 760)

In the proof of Corollary 1 (`Submission_arXiv.tex`, line 760), the
difference of expected costs under a state-feedback control $\alpha^*(s, z)$ is expanded as
\[
  J(t, x, \alpha^*) - J(t, y, \alpha^*)
  = \mathbb{E}\bigg[\int_t^T [f(X_s, \mu_s) - f(Y_s, \mu_s)]\,ds
    + g(X_T, \mu_T) - g(Y_T, \mu_T)\bigg],
\]
omitting the running control-cost difference
$\int_t^T [L(X_s, \alpha^*(s, X_s)) - L(Y_s, \alpha^*(s, Y_s))]\,ds$, which need not vanish prior
to the coupling time when $\alpha^*(s, X_s) \neq \alpha^*(s, Y_s)$ (for instance, on $\Sigma =
\{0, 1\}$ with $t = 0, T = 1$, $f = 0, g = 0, b = 0$, and $\alpha^*(s, 0) = (0, 1)$,
$\alpha^*(s, 1) = (0, 0)$, the displayed right-hand side is $0$ whereas
$J(0, 0, \alpha^*) - J(0, 1, \alpha^*) = \frac{1 - e^{-1}}{2} > 0$; formalized in
`Papers.arxiv_2607_22537.erratum_line760_control_cost_omission_fin_two`).

The statement of Corollary 1 itself,
\[
  |u(t, x) - u(t, y)| \le \max\Big\{L_f \frac{1}{\kappa d}, L_g\Big\}\rho(x, y),
\]
is completely valid and is proved in `Papers.arxiv_2607_22537.abs_valueFun_sub_le_of_lip` and
`Papers.arxiv_2607_22537.gradSupNorm_valueFun_le_of_lip`
(`Papers/arxiv_2607_22537/UniformLipschitz.lean`) via comparison on the backward HJB equation.

## Source & Attribution

- **Title**: *A uniqueness result for finite-state mean field games with non-separable Hamiltonian*
- **Author(s)**: Alekos Cecchin, Luca Di Persio, Nicola Fraccarolo
- **Copyright**: Copyright © 2026 Alekos Cecchin, Luca Di Persio, Nicola Fraccarolo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22537 (`arXiv:2607.22537v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the model setup, variational Hamiltonian characterization, coupled
Hamilton–Jacobi–Bellman (HJB) and Kolmogorov forward system, Lasry–Lions duality-gap uniqueness
theorem, synchronous coupling contraction lemma, and both time-dependent and uniform-in-time
discrete gradient estimates for the value function on a finite state space `S` (`[Fintype S]
[DecidableEq S]`):

- **Model Setup & Hamiltonian (`MFGSystem.lean`)**: discrete metric `discreteRho`, simplex $L^1$
  distance `l1Dist` on `Convex.probSimplex S`, finite differences `finDiff` and `finDiffVec`,
  quadratic running control cost `controlCost`, variational Hamiltonian attainment
  (`isGreatest_hamiltonian`, `hamiltonianVariational_eq_hamiltonian_iff`), classical MFG system
  `IsMFGSolution`, uniqueness assumptions `(A1)`–`(A4)` (`IsStrongL1Monotone`,
  `IsMonotoneTerminalCost`, `IsInteractionLip`, `IsUniquenessParamBound`), and Remark 1's
  product-square interaction rate `prodSqInteraction`.
- **Controlled CTMC & Lemma 1 (`ControlledCTMC.lean`)**: controlled generator `controlledGenerator`,
  path-space law `controlledProcessLaw`, expected cost functional `expectedCostEReal` /
  `expectedCost` (with path-space integral equivalence `expectedCost_eq_pathIntegral`), value
  function `valueFun`, and Lemma 1's horizon-dependent discrete gradient bound
  `gradSupNorm_valueFun_le`.
- **Carathéodory HJB & Dynkin Verification (`HJBVerification.lean`)**: existence and regularity
  of the backward Carathéodory HJB solution `hjbSol`, optimal feedback control `optFeedback`, and
  the Dynkin verification theorem `valueFun_eq_hjbSol`.
- **Uniqueness Theorem (`Uniqueness.lean`)**: duality-gap derivative decomposition
  `hasDerivAt_dualityGap`, termwise bounds (`termA_le_sq`, `termB_le`, `abs_termC_le`), sharper
  threshold `uniquenessThresholdSharp`, and uniqueness of MFG solutions (`mfg_uniqueness`,
  `mfg_uniqueness_sharp`, `mfg_uniqueness_of_grad_bound`).
- **Synchronous Coupling (`CouplingEstimate.lean`)**: synchronous coupling generator
  `syncCouplingGenerator` and path law `syncCouplingLaw`, and Lemma 2's exponential contraction
  (`exists_synchronous_coupling`, `prob_ne_syncCouplingLaw_le`,
  `integral_discreteRho_syncCouplingLaw_le`).
- **Uniform Lipschitz Estimate & Combined Uniqueness (`UniformLipschitz.lean`)**: Corollary 1's
  uniform-in-time discrete Lipschitz bound (`abs_valueFun_sub_le_of_lip`,
  `gradSupNorm_valueFun_le_of_lip`), the combined uniqueness theorem for Lipschitz costs
  (`mfg_uniqueness_of_lip_costs`), and non-vacuity/sharpness witnesses on `Fin 2`.

## Module Map

- `Papers/arxiv_2607_22537.lean` — root module re-exporting all paper modules.
- `Papers/arxiv_2607_22537/MFGSystem.lean` — finite-state simplex geometry, Hamiltonian, MFG
  system, assumptions `(A1)`–`(A4)`, and Remark 1.
- `Papers/arxiv_2607_22537/ControlledCTMC.lean` — controlled CTMC generators, path-space law,
  expected cost, value function, and Lemma 1.
- `Papers/arxiv_2607_22537/HJBVerification.lean` — backward Carathéodory HJB solution, optimal
  feedback control, and Dynkin verification theorem.
- `Papers/arxiv_2607_22537/Uniqueness.lean` — duality-gap analysis and uniqueness theorems.
- `Papers/arxiv_2607_22537/CouplingEstimate.lean` — synchronous coupling generator, marginal path
  laws, and exponential contraction (Lemma 2).
- `Papers/arxiv_2607_22537/UniformLipschitz.lean` — uniform Lipschitz value estimate (Corollary 1),
  combined uniqueness theorem for Lipschitz costs, and `Fin 2` witnesses.
- `## Formalization Notes` — formalization notes and statement discrepancies against
  `Submission_arXiv.tex`.
