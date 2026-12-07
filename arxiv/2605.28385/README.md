# Formalization of `arXiv:2605.28385`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Status**: Complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), isolated in `namespace Papers.arxiv_2605_28385`.

## Formalization Notes

The items below record five mathematical discrepancies identified while formalizing the compiled source `main.tex` (`arXiv:2605.28385`, single available version). Each entry cites the exact compiled location, summarizes the discrepancy, gives a Lean counterexample on genuine carriers satisfying the paper's standing assumptions, and points to the sharp amended theorem.

---

### Note 1: Localized Cohomology Identities and Rigidity Statement (`def:cochain`, `rem:cohom_hyp`, `rem:d2zero`, `thm:rigidity`, `rem:Cnc_decomposition`, Section 2.3)

#### Compiled Source Locations
- `def:cochain` (Section 2.3, lines 514–524) and `rem:d2zero` (lines 572–580; see also `def:cmc`, lines 2201–2202): define the Chevalley–Eilenberg coboundary (`eq:coboundary_alt`, lines 518–521) on localized cochains and state that $d^2 = 0$ holds unconditionally in the homogeneous case without any commutativity restriction.
- `rem:cohom_hyp` (Section 2.3, lines 554–570): defines the finite-dimensional conic subspace
  $$F := \{\Phi \in C^3_\varepsilon : \Phi(x, y, z) = \Phi(x, y, x + y)\ \forall x, y, z \in B(0, \varepsilon)\}$$
  (line 558) as the cohomological obstruction space.
- `thm:rigidity` (Section 2.3, lines 587–647, `eq:Omega_norm` at lines 623–627): states that for every $\mathbb{R}$-bilinear, exactly antisymmetric homogeneous quasi-Lie bracket $\mathcal{L}$ satisfying the quantitative bounds with constants $A, C_1, C_2$ on $B(0, \varepsilon_0)$, and every $0 < \varepsilon < \varepsilon^*$, there exists a bilinear correction $\Omega \in C^2_\varepsilon$ such that $\mathrm{Jac}_{\mathcal{L} - \Omega} \equiv 0$ on $B(0, \varepsilon^*)$ together with both $\|\Omega\|_\varepsilon \le 4 C_2 \varepsilon$ and $\|\Omega(x, y)\| \le 2 C_2 \|x\|\|y\|(\|x\| + \|y\|)$.
- `rem:Cnc_decomposition` (Section 2.3, lines 649–684) and `prop:residual_bound` (Section 3.4, lines 1641–1657): retain the symbolic bookkeeping inequality $\|d\omega_0\|_\varepsilon \le 3\|\omega_0\|_\varepsilon$ (hence $C_{\mathrm{nc}} = 3\|\omega_0\|_\varepsilon + 6 C_2$), while noting at lines 671–673 that the triangle-only bound from the six-term Chevalley–Eilenberg coboundary formula is $\|d\omega_0\|_\varepsilon \le 6 A \|\omega_0\|_\varepsilon$.

#### Discrepancy and Lean Counterexamples
1. For a general $\mathbb{R}$-bilinear, exactly antisymmetric homogeneous quasi-Lie bracket $\mathcal{L}$ satisfying `def:quasi_lie`, the Chevalley–Eilenberg differential $d$ defined via `eq:coboundary_alt` satisfies $d^2 \omega = 0$ for all $\omega \in C^1_\varepsilon$ if and only if $\mathcal{J} = 0$ (`ceDiff₂_ceDiff₁_eq_zero_iff` in [`QuasiLieCohomology.lean`](Papers/arxiv_2605_28385/QuasiLieCohomology.lean)); on the paper's worked test bracket $\mathcal{L}(x, y) = \frac{1}{10}(\bar{x} y - \bar{y} x)$, $d^2(\mathrm{id}) = 2\mathcal{J} \neq 0$ (`exists_quasiLieBracket_ceDiff₂_ceDiff₁_ne_zero`).
2. Because every $\Phi \in C^3_\varepsilon$ is trilinear, evaluating $\Phi(x, y, z) = \Phi(x, y, x + y)$ at $z = 0$ forces $\Phi(x, y, x + y) = 0$ and hence $\Phi \equiv 0$ on $B(0, \varepsilon)$ (`conicSubspace_eq_zero`, `conicSubspace_eq_zero_on_ball` in [`QuasiLieCohomology.lean`](Papers/arxiv_2605_28385/QuasiLieCohomology.lean)).
3. Both norm bounds of `eq:Omega_norm` in `thm:rigidity` fail on the worked test bracket (`C_2 = 1/150`, $\varepsilon_0 = 1/2$, $\varepsilon^* = 5/16$): scaling $x, y \mapsto \lambda x, \lambda y$ as $\lambda \to 0^+$ forces any bilinear $\Omega$ with $\|\Omega(x, y)\| \le 2 C_2 \|x\|\|y\|(\|x\| + \|y\|)$ to vanish identically, contradicting $\mathrm{Jac}_{\mathcal{L}} \neq 0$ (`not_exists_bilinear_rigidity_pointwise`); and the operator-norm bound $\|\Omega\|_\varepsilon \le 4 C_2 \varepsilon$ is incompatible with $\mathrm{Jac}_{\mathcal{L} - \Omega} \equiv 0$ for all $0 < \varepsilon \le 1/2$ (`not_exists_bilinear_rigidity_operatorNorm`).
4. The symbolic bookkeeping inequality $\|d\omega_0\|_\varepsilon \le 3\|\omega_0\|_\varepsilon$ fails in general (witnessed by `not_forall_localizedCochainNorm_ceDiff₂_le_three_mul` in [`QuasiLieCohomology.lean`](Papers/arxiv_2605_28385/QuasiLieCohomology.lean), where $\|d\omega_0\|_1 \ge 8 > 6 = 3\|\omega_0\|_1$); the sharp triangle-inequality bound from the six terms of `eq:coboundary_alt` is $\|d\omega_0\|_\varepsilon \le 6 A M$ (`ceDiff₂_norm_le`, `localizedCochainNorm_ceDiff₂_le`).

#### Adjusted formulation
`noncommResidual_bound_of_coneProj` and `noncommResidual_bound_of_coneProj_fun` establish the structural cone-contraction bound $C_{\mathrm{nc}} = 12 C_2$, `noncommResidual_bound_triangle` establishes the exact triangle-inequality residual bound $\|R_0(x, y, z)\| \le (6 A M + 6 C_2)\|x\|\|y\|\|z\|$, and `rigidity_near_lie_bracket` proves exact bilinear rigidity for any quasi-Lie bracket that is $\delta$-close to a Lie bracket $L_0$ ([`QuasiLieCohomology.lean`](Papers/arxiv_2605_28385/QuasiLieCohomology.lean)).

---

### Note 2: Back-Projected Reduced Disturbance Bound and Young Parameter Separation (`eq:reduced_dyn`, `prop:beta_stability`, Sections 6.1–6.2)

#### Compiled Source Locations
- `eq:reduced_dyn` (Section 6.1, lines 2593–2596), `rem:decomp_reduced` (lines 2602–2610), `prop:beta_stability` (lines 2805–2822), and `rem:app_reduced` (Appendix A, line 3333): write $\|w_r(t)\| \le c_C c_B c_{B^+} R_{\max}$, omitting the back-projection factor $c_B c_G$ present in $w_r(t) = B G^{-1} \tilde{w}(t)$ (which is recorded earlier in `def:reduced_state`, Section 3.5, lines 1957–1970).
- `ass:lmi_feasibility` & `prop:beta_stability` (Section 6.2, lines 2630–2637 and 2805–2822): conflates the LMI scaling constant $\mu_{\mathrm{LMI}} = \lambda_{\max}(P^*) \ge 1$ with the Young parameter $\mu \in (0, \rho_\delta^{\mathrm{eff}})$ in $C_\infty(\mu)$.

#### Discrepancy and Lean Counterexamples
1. On $\mathbb{H}^1$ with $B = (2)$, $C = (1/2)$, $G = C B = (1)$, $c_B = 2$, $c_C = 1/2$, $c_G = 1$, $c_{B^+} = 1/2$, $R_{\max} = 2$, and $\tilde{w} = (1)$, all standing assumptions hold with $\|\tilde{w}\| = 1 = c_C c_B c_{B^+} R_{\max}$, yet $\|w_r\| = \|B G^{-1} \tilde{w}\| = 2 > 1$ (`not_forall_backProj_residual_bound` in [`StabilityAndErrata.lean`](Papers/arxiv_2605_28385/StabilityAndErrata.lean)).
2. The condition $\mu_{\mathrm{LMI}} \in [1, \rho_\delta^{\mathrm{eff}})$ cannot hold on the paper's worked test system, where $\rho_\delta^{\mathrm{eff}} = \tfrac{1617}{80000} < 1 \le \lambda_{\max}(P^*)$ (`not_exists_muLMI_lt_rhoEff_testSystem` in [`StabilityAndErrata.lean`](Papers/arxiv_2605_28385/StabilityAndErrata.lean)).

#### Adjusted formulation
- `norm_reducedDisturbance_le` and `norm_reducedDisturbance_RncB_le` ([`StabilityAndErrata.lean`](Papers/arxiv_2605_28385/StabilityAndErrata.lean)) establish the sharp bound $\|w_r\| \le c_B^2 c_G c_C c_{B^+} R_{\max}$.
- `reduced_beta_stability` ([`StabilityAndErrata.lean`](Papers/arxiv_2605_28385/StabilityAndErrata.lean)) separates the LMI scaling bound $\mu_* = \lambda_{\max}(P^*) \ge 1$ from the independent Young parameter $\mu_Y \in (0, \rho_\delta^{\mathrm{eff}})$ (matching Algorithm 2 and `rem:Cinfty_Gamma`).

---

### Note 3: Leading Minus Sign and $\tau$-Scaling in Normal-$A_s$ Decay Formula (`lem:normal_As_monotonicity`, Section 6.2)

#### Compiled Source Location
- `lem:normal_As_monotonicity` (Section 6.2, lines 2645–2658): writes
  $$\beta^*(\mu) = -\frac{2\alpha_s - \rho_\delta^{\mathrm{eff}}\mu}{\tau(\mu)}$$
  where the proof (lines 2678–2680) derives $\beta + \rho_\delta^{\mathrm{eff}}\mu / \tau < 2\alpha_s$, i.e. $\beta < 2\alpha_s - \rho_\delta^{\mathrm{eff}}\mu / \tau$ (which equals $(2\alpha_s - \rho_\delta^{\mathrm{eff}}\mu)/\tau$ only at $\tau = 1$).

#### Discrepancy and Lean Counterexample
Because $\alpha_s > 0$ and the feasibility regime satisfies $2\alpha_s - \rho_\delta^{\mathrm{eff}}\mu > 0$, the printed leading minus sign yields a negative decay rate $\beta^* < 0$ (on the worked test system data, $-158383/80000 < 0$; see `normal_As_betaStar_neg_witness` in [`StabilityAndErrata.lean`](Papers/arxiv_2605_28385/StabilityAndErrata.lean)).

#### Adjusted formulation
`symm_add_transpose_le_of_normal_spectralAbscissa` and `normal_As_closed_form_rigorous` ([`StabilityAndErrata.lean`](Papers/arxiv_2605_28385/StabilityAndErrata.lean)) prove the rigorous normal-$A_s$ KYB LMI certificate for $P^*(\mu) = \tau I$ whenever $\tau \beta \le 2\tau\alpha_s - \Theta(\mu, \mu_Y)$, i.e. $\beta \le 2\alpha_s - \Theta(\mu, \mu_Y)/\tau$.

---

### Note 4: Direction of Conservatism Between Simplified and Rigorous LMI (`rem:lmi_simplified`, `rem:lmi_feasibility_corrected`, `rem:app_reduced`, Section 6.2 & Appendix A)

#### Compiled Source Locations
- `rem:lmi_simplified` (Section 6.2, lines 2783–2796), `rem:lmi_feasibility_corrected` (lines 2904–2910), and `rem:app_reduced` (Appendix A, lines 3340–3346): describe the simplified LMI $\Phi(A_s)^{\mathsf{T}} P + P \Phi(A_s) + \rho_\delta^{\mathrm{eff}} \mu_k I \prec -\beta P$ as a *"conservative approximation"* of the rigorous KYB LMI $\Phi(A_s)^{\mathsf{T}} P + P \Phi(A_s) + [\mu_*(2\rho_\delta^{\mathrm{eff}} + \mu_Y) + (\rho_\delta^{\mathrm{eff}} - \mu_Y)] I \preceq -\beta P$.

#### Discrepancy and Lean Counterexample
Since $\mu_* \ge 1$ and $\mu_Y \in (0, \rho_\delta^{\mathrm{eff}})$, the scalar weight satisfies
$$\rho_\delta^{\mathrm{eff}} \mu_* < \mu_*(2\rho_\delta^{\mathrm{eff}} + \mu_Y) + (\rho_\delta^{\mathrm{eff}} - \mu_Y),$$
so the simplified LMI is strictly *weaker* (less conservative), not more conservative, than the rigorous KYB LMI. In particular, the check $\beta + \rho_\delta^{\mathrm{eff}} \mu_k < 2\alpha_s$ at $P = I$ does not suffice for feasibility of the rigorous KYB LMI: on $\mathbb{H}^1$ with $A_s = -I$, $\rho_\delta^{\mathrm{eff}} = \tfrac{3}{4}$, $P = I$ ($\mu = 1$), $\mu_Y = \tfrac{3}{8}$, and $\beta = 1$, the simplified condition holds strictly ($\tfrac{7}{4} < 2$), whereas the rigorous KYB LMI requires $\tfrac{13}{4} \le 2$ and fails (`simplified_lmi_not_sufficient_for_kyb` in [`StabilityAndErrata.lean`](Papers/arxiv_2605_28385/StabilityAndErrata.lean)).

#### Adjusted formulation
`lmi_rigorous_feasible_at_one` ([`ControlAndStability.lean`](Papers/arxiv_2605_28385/ControlAndStability.lean)) and `normal_As_closed_form_rigorous` ([`StabilityAndErrata.lean`](Papers/arxiv_2605_28385/StabilityAndErrata.lean)) establish feasibility directly against the full KYB weight $\Theta(\mu, \mu_Y) = \mu(2\rho_\delta^{\mathrm{eff}} + \mu_Y) + (\rho_\delta^{\mathrm{eff}} - \mu_Y)$.

---

### Note 5: Switching-Instant Reduced-State Bound When $C x(0) \neq 0$ (`lem:xr_at_Tstar`, Section 3.5)

#### Compiled Source Location
- `lem:xr_at_Tstar` (Section 3.5, lines 1973–2049): claims that if $s(0) = 0$ (which holds automatically by subtracting $\sigma(x(0)) = C x(0)$ in `eq:sliding_var` regardless of $x(0)$) and $s(T^*) = 0$, then $\|x_r(T^*)\| \le M_0$, equating *"initialized so that $s(0) = 0$"* with *"$\sigma(x(0)) = 0$"*.

#### Discrepancy and Lean Counterexample
From `eq:sliding_var`, $s(t) = \sigma(x(t)) - \sigma(x(0)) - I(t)$ always satisfies $s(0) = 0$ at $t = 0$, so $s(T^*) = 0$ implies $\sigma(x(T^*)) = C x(0) + I(T^*)$ rather than $I(T^*)$. When $C x(0) \neq 0$, the uncancelled offset $B G^{-1} C x(0)$ can violate $\|x_r(T^*)\| \le M_0$ even at $T^* = 0$ with $\mathcal{L} \equiv 0$, $D = 0$: on $\mathbb{H}^2$ with $B = \begin{pmatrix} 1 \\ 2 \end{pmatrix}$, $C = \begin{pmatrix} 1 & 0 \end{pmatrix}$ ($G = 1$), $x(0) = (1, 0)$, $\epsilon_0 = \tfrac{1}{2}$, and $M_0 = \tfrac{3}{2}$, we have $\|x(0)\| + \epsilon_0 = M_0$, yet $\|x_r(0)\| = \|(0, -2)\| = 2 > \tfrac{3}{2} = M_0$ (`not_forall_xr_at_Tstar_le_M0` in [`ForwardInvariance.lean`](Papers/arxiv_2605_28385/ForwardInvariance.lean)).

#### Adjusted formulation
`xr_at_Tstar_sharp_bound` and `norm_xr_at_Tstar_le_of_kerC` ([`ForwardInvariance.lean`](Papers/arxiv_2605_28385/ForwardInvariance.lean)) establish the general bound $\|x_r(T^*)\| \le \|x(T^*)\| + c_B c_G \|C x(0) + I(T^*)\|$ and recover $\|x_r(T^*)\| \le M_0$ under the required condition $C x(0) = 0$ (or by accounting for $\|B G^{-1} C x(0)\|$ in the peaking margin).

## Source & Attribution

- **Title**: *Operator-Norm Transfer and Cohomological Rigidity for Quaternionic Quasi-Lie Structures with Application to Sliding Mode $\beta$-Exponential Stability*
- **Author(s)**: Nassim Athmouni, Nejib Brahmia, Tarek Fajraoui, Fehmi Mabrouk
- **Copyright**: Copyright © 2026 Nassim Athmouni, Nejib Brahmia, Tarek Fajraoui, Fehmi Mabrouk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.28385 (`arXiv:2605.28385v1`, single available version); arXiv math.OC (2026)main.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Modifications: mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical Upstream Carriers Reused**:
  - `ℍ` (`Quaternion ℝ`) and `QuatVec ι := PiLp 2 (fun _ : ι ↦ ℍ)` (`Mathlib.Analysis.Normed.Lp.PiLp`).
  - `PaperLib.LinearAlgebra.Quaternion.RealEmbedding` (`Quaternion.vecToReal`, `Matrix.quatToReal`, `Matrix.isSymm_quatToReal_iff`, `Matrix.isUnit_quatToReal_iff`).
  - `PaperLib.LinearAlgebra.Quaternion.SkewHermitian`, `PaperLib.LinearAlgebra.Quaternion.MatrixNorms`.
  - `PaperLib.MeasureTheory.Constructions.CaratheodorySelection` (`MeasureTheory.exists_measurable_mem_argmaxOn_of_caratheodory`), newly extracted onto `PaperLib` to discharge the paper's Carathéodory measurable-selection hypothesis for maximizing Jacobi defects over compact balls.
- **Disclosed Scope and Source Repairs**:
  - The formalization faithfully reproduces Sections 2–7 and Appendices A–B of `arXiv:2605.28385`, including full trajectory-level Phase 1 reaching invariance (`phase1_reaching_invariance`) and Phase 2 ODE forward invariance (`phase2_ode_forward_inv_general`, `phase2_ode_forward_inv_identity`) via first-exit-time contradiction arguments, together with the worked quaternionic quasi-Lie test bracket $\mathcal{L}(x, y) = \frac{1}{10}(\bar{x} y - \bar{y} x)$ and non-circular end-to-end admissibility-ball verification (`testSystem_sliding_reaching`, `testSystem_end_to_end_stability`, and nonzero trajectory witness `testSystem_end_to_end_stability_witness` on $\overline{B}_{5/16}(0)$ with $\rho_\delta^{\mathrm{eff}} = \tfrac{1}{16}$, $\beta^* = \tfrac{9}{5}$, $C_\infty = \tfrac{125}{8192}$).
  - As explicitly noted in Section 3.5 of the paper (`rem:termination_status`, `alg:init`), convergence of the outer $M_0$-halving loop in Algorithm 1 for arbitrary non-normal matrices is contingent on local Lipschitz continuity of the SDP solution map and limit LMI strict feasibility; the analytical scaling laws ($R_{\max}, \bar\delta_{\max} = O(M_0)$, $C_\infty(\mu, M_0) = M_0^2 \kappa_{\mathrm{exact}}(M_0)$, $\kappa_{\mathrm{exact}}(M_0) \to \kappa_\infty$ as $M_0 \to 0$) and the normal-$A_s$ closed-form LMI solution are proved unconditionally.
  - Five statement discrepancies identified in `main.tex` are documented with Lean counterexamples on genuine carriers and sharp amended theorems; see `## Formalization Notes`.

## Section-to-Module Map

| Paper Section / Topic | Lean Module | Key Declarations |
|---|---|---|
| Carathéodory measurable argmax selection (`ass:continuity`, `rem:measurable_selection`) | [`PaperLib.MeasureTheory.Constructions.CaratheodorySelection`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Constructions/CaratheodorySelection.lean) | `caratheodorySup`, `caratheodoryArgmaxCorrespondence`, `exists_measurable_mem_argmaxOn_of_caratheodory` |
| Sec 2.1–2.2: Conjugation & operator-norm / homotopy transfer | [`OperatorTransfer.lean`](Papers/arxiv_2605_28385/OperatorTransfer.lean) | `QuatVec`, `phiConj`, `conjRightToLeft`, `conjCochain`, `localizedOpNorm`, `localizedOpNorm_conj`, `homotopy_transfer_bilinear`, `homotopy_transfer_homotopy`, `homotopy_transfer_opNorm` |
| Sec 2.3: Quasi-Lie brackets, localized CE cohomology, rigidity & Note 1 | [`QuasiLieCohomology.lean`](Papers/arxiv_2605_28385/QuasiLieCohomology.lean) | `IsQuasiLieBracket`, `ceDiff₁`, `ceDiff₂`, `noncommResidual`, `rigidity_near_lie_bracket`, `exists_quasiLieBracket_ceDiff₂_ceDiff₁_ne_zero`, `not_exists_bilinear_rigidity_operatorNorm`, `not_forall_localizedCochainNorm_ceDiff₂_le_three_mul` |
| Sec 2.4–2.6: Real embedding $\Phi$, Hermitian spectrum, Jacobi defect, GOSL & Filippov $\mathrm{sgn}_{\mathbb{H}}$ | [`RealRepAndGOSL.lean`](Papers/arxiv_2605_28385/RealRepAndGOSL.lean) | `quatInner`, `QuatPosDef`, `phiVec`, `phiMat`, `quatProj`, `quatLambdaMax`, `quatLambdaMin`, `deltaProj`, `IsGOSL`, `isGOSL_deltaProj`, `quatSgn`, `convexHull_closure_filippov_sgn_eq_closedBall` |
| Sec 3.1–3.4, 4, 5, 6.1: Standing assumptions, CMC, sliding variable & reaching control | [`ControlAndStability.lean`](Papers/arxiv_2605_28385/ControlAndStability.lean) | `HasFullColumnRank`, `IsAlignedGain`, `IsPosDefGain`, `opNormPhi_eq_quatSpectralNorm`, `cBplus_eq_one_div_minSingularValuePhi`, `RncB`, `Rmax`, `norm_G_mulVec_RncB_le`, `IsCohomMatched`, `deltaProj_eq_proj_domega_add_proj_R0`, `slidingControlLaw`, `closedLoop_sliding_rhs`, `sliding_mode_control_reaching`, `sliding_surface_filippov_invariance` |
| Sec 5.3, 6.2–6.3, App A & Formalization notes 2–4: KYB $\beta$-stability, $C_\infty$ scaling, $\mu_{\mathrm{opt}}$, normal-$A_s$ | [`StabilityAndErrata.lean`](Papers/arxiv_2605_28385/StabilityAndErrata.lean) | `GammaVal`, `lyapunov_deriv_le_neg_beta_add_gamma`, `beta_exponential_stability_dissipative`, `CinftyVal`, `kappaExact`, `kappaInf`, `Cinfty_eq_M0_sq_mul_kappaExact`, `muOpt`, `GammaVal_muOpt_le`, `beta_kyb_trajectory_bound`, `reduced_beta_stability`, `not_forall_backProj_residual_bound`, `normal_As_betaStar_neg_witness`, `simplified_lmi_not_sufficient_for_kyb`, `normal_As_closed_form_rigorous` |
| Sec 3.5, Sec 7 & Note 5: Reduced state, forward invariance & end-to-end test witness | [`ForwardInvariance.lean`](Papers/arxiv_2605_28385/ForwardInvariance.lean) | `reducedState`, `C_mulVec_reducedState`, `not_forall_xr_at_Tstar_le_M0`, `xr_at_Tstar_sharp_bound`, `phase1_reaching_invariance`, `phase2_forward_inv_general`, `phase2_forward_inv_identity`, `phase2_ode_forward_inv_general`, `phase2_ode_forward_inv_identity`, `forwardInvRadius_le_M0_iff`, `testSystem_end_to_end_stability`, `testSystem_end_to_end_stability_witness` |
| Sec 7 & App B: Worked test bracket on $\mathbb{H}$ & exact constants | [`TestBracketWitness.lean`](Papers/arxiv_2605_28385/TestBracketWitness.lean) | `testBracket`, `testBracket_bilinear_sup_eq`, `testBracket_jacobiator_sup_eq`, `testEpsStar_eq`, `testBracket_cmc_and_projector`, `testBracket_isGOSL_deltaProj`, `testSystem_lmi_strict_feasibility` |
| Umbrella Export | [`Papers/arxiv_2605_28385.lean`](Papers/arxiv_2605_28385/) | Imports and exports all paper modules |
