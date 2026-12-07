# Secure Estimator Design for Lur'e-Type Systems with Nonuniformly and Synchronously Sampled Measurements under Attacks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Julian Gootzen and Michelle S. Chong, *"Secure estimator design for Lur'e-type systems with nonuniformly and synchronously sampled measurements under attacks [extended version]"*, `arXiv:2604.23217v1` (`main-v1.tex`).

## Formalization Notes

The following discrepancies were identified while formalizing `main-v1.tex` (`arXiv:2604.23217v1`). Each entry cites the exact compiled location in `arXiv:2604.23217v1`, documents a Lean counterexample on the paper's actual carriers, and identifies the amended definition or theorem used in the formalization.

1. **Strict inclusion in consistency measure (`Section 4.2, Eq. (6)`, `main-v1.tex` line 247)**
   - **Note**: Eq. `(6)` writes strict inclusion $\underline{\mathcal{O}}_j \subset \bar{\mathcal{O}}_i$ in the maximum index set, whereas the preceding sentence on line 245 defines a sub-observer of $\bar{\mathcal{O}}_i$ via $\underline{\mathcal{O}}_j \subseteq \bar{\mathcal{O}}_i$. When $N_a = 0$ (which satisfies $2 N_a < N_c$ for $N_c \ge 1$), every super-observer and sub-observer monitors all $N_c$ sensors, leaving the strict-subset index set empty.
   - **Lean witness**: `Papers.arxiv_2604_23217.strict_subObserver_empty_when_zero_attacks` proves `¬ (j.1 ⊂ i.1)` for all `i : SuperObserver Nc 0` and `j : SubObserver Nc 0`.
   - **Amended formalization**: `Papers.arxiv_2604_23217.subObserversOf` uses `j.1 ⊆ i.1`, with `subObserversOf_nonempty`, `consistencyMeasure`, `selectedEstimate_err_le`, and `thm_multi_observer`.

2. **Sign of `(7, 7)` block in first LMI (`Section 4.3, Theorem 1, Eq. (10)`, `main-v1.tex` line 376)**
   - **Note**: The `(7, 7)` diagonal block of Eq. `(10)` is printed as $+U\bar{\mathbf{E}}^{-1}$ rather than $-U\bar{\mathbf{E}}^{-1}$. For any nonempty index type with $u_i > 0$ and $\zeta_i > 0$, testing the quadratic form on the 7th block yields $+u_i \zeta_i^{-1} > 0$, so the matrix is never negative semidefinite.
   - **Lean witness**: `Papers.arxiv_2604_23217.not_posSemidef_neg_lmiCond1Raw` proves `¬ (-lmiCond1Raw ...).PosSemidef` whenever `[Nonempty ι]`, `∀ i, 0 < u i`, and `∀ i, 0 < ζ i`.
   - **Amended formalization**: `Papers.arxiv_2604_23217.lmiCond1` uses `-(U * EBar⁻¹)` in block `(6, 6)` (0-indexed), and `q1_sub_q2_negSemidef` proves its Schur complement equivalence to `(-(q1Mat - q2Mat)).PosSemidef`.

3. **Row/column transposition, zero `(5, 5)` block, and separated Schur conditions in LMIs (`Section 4.3, Eqs. (11)–(12)` and `Appendix A, Eq. (38)`, `main-v1.tex` lines 380–409 and 872)**
   - **Note**:
     - In Eq. `(11)` (lines 388–389), row 7 prints $\mathbf{A}^T P_2$, ${\mathbf{C}^*}^T \mathbf{L}^T P_2$, $\mathbf{B}^T P_2$, $\mathbf{B}^T P_2$, $P_2$, $P_2$ with $\star$ in column 7 (`lmiCond2Raw`), transposing row 7 and column 7 relative to $M(\mathbf{L})^T P_2 M(\mathbf{L})$ (similarly in Eq. `(12)` line 400, alongside typographical symbol slips $\delta_{22}$ vs $\alpha_{22}$, $P_1$ arguments in $\alpha_{11}, \alpha_{21}$, and $P$ vs $P_3$ in $\alpha_{21}$ on lines 394–407).
     - Even after correcting row/column transposition (`lmiCond2`, `lmiCond3`), Eqs. `(11)`–`(12)` have a zero `(5, 5)` diagonal block (corresponding to $d$) and a nonzero `(5, 7)` off-diagonal block $P_2$ above $-\bar{T}^{-1} P_2$, making both matrices infeasible whenever $0 < \bar{T}$, $P_2 > 0$, and the state dimension is positive. Equivalently, the separated conditions $R_1 + \bar{T} R_2 < 0$ and $R_1 + \bar{T} R_3 < 0$ in Eq. `(38)` have positive `(5, 5)` block $\bar{T}(P_2 + N_5 P_2^{-1} N_5^T) > 0$ and $\bar{T} P_2 > 0$, respectively.
   - **Lean witnesses**: `Papers.arxiv_2604_23217.not_eq_lmiCond2Raw_schur_example` exhibits a $2 \times 2$ counterexample $P_2 A P_2^{-1} A^T P_2 \neq A^T P_2 A$; `not_posSemidef_neg_lmiCond2`, `not_posSemidef_neg_lmiCond3`, `not_posSemidef_neg_r1_add_r2`, and `not_posSemidef_neg_r1_add_r3` prove non-PSD infeasibility for every `Nonempty ι`, `0 < Tmax`, and `P2.PosDef`.
   - **Amended formalization**: `Papers.arxiv_2604_23217.lmiCombined1` and `lmiCombined2` combine $Q_1 - Q_2$ with $R_1 + \bar{T} R_2$ and $R_1 + \bar{T} R_3$ (so $-\mu_d I$ from $Q_2$ dominates $\bar{T} P_2$), with Schur complements `q1_sub_q2_add_r1_add_r2_negDef` and `q1_sub_q2_add_r1_add_r3_negDef`, convex interpolation `exists_eps_kappa_convex_neg_combined`, Theorems 1–2 (`thm_coupled_system`, `thm_multi_observer`), and joint feasibility witness `joint_lmiCombined_posDef` / `distFlow_witness_voltage_iss`.

4. **Regularity and initial-state hypotheses in Theorems 1–2 (`Section 4.3, Theorems 1–2`, `main-v1.tex` lines 337–359, 416–422)**
   - **Note**: Classical ODE flow integration in $V_2$ (`lyapV2Epoch`) via the Fundamental Theorem of Calculus and finiteness of the interval sup-norm `‖(δ, d, w')‖_{[0, t]}` (`Real.sSup` in Lean, which returns `0` on unbounded sets) require `u` and `d` to be continuous on `[0, ∞)`. In addition, Eq. `(13)` writes the initial error in terms of `|x̃(0)| ∈ ℝ^{N_c}` (`main-v1.tex` line 421: *"all initial conditions $\tilde{x}(0) \in \mathbb{R}^{N_c}$"*), corresponding to a common observer initialization $\hat{x}^S(0) = \hat{x}_0$ across all $S \in \{\bar{\mathcal{O}}, \underline{\mathcal{O}}\}$; without equal initialization, `|x(0) - \hat{x}(0)| = 0` at the initially selected observer can mask an arbitrarily large initial error on the unique attack-free super-observer.
   - **Formalization**: `thm_coupled_system`, `thm_multi_observer_general`, `thm_multi_observer`, and `distFlowVoltageSq_estimate_iss` include explicit `ContinuousOn u_in (Ici 0)` and `ContinuousOn d (Ici 0)` hypotheses (with `bddAbove_tripleVecNorm_of_sampled` proving boundedness without continuity of `a` or `η`). `thm_coupled_system` matches Theorem 1 without assuming `2 * Na < Nc`. `thm_multi_observer` matches Eq. `(13)` under `∀ o, xhat o 0 = xhat₀`, while `thm_multi_observer_general` removes that restriction using `‖\tilde{z}(0)‖`.

5. **DistFlow indexing and boundary guard (`Section 5.1, Eq. (16)`, `main-v1.tex` lines 472–507)**
   - **Note**: Eq. `(16)` (`main-v1.tex` line 504) prints `\operatorname{diag}(X'_0, X'_1, \dots, X'_N)` whereas Table 1 (`main-v1.tex` line 536) indexes the $N_c$ customers as $1, \dots, N_c$ (with no $X'_0$). Similarly, line 479 writes $\beta'_j(\rho_{j+1}, q_{c,j+1})$ (where $j + 1$ exceeds $N_c$ at $j = N_c$, and line 485 writes $R'_i, X'_i$ instead of the branch index).
   - **Amended formalization**: `Papers.arxiv_2604_23217.distFlowCMatrix` indexes `Xp i` over `i : Fin Nc`, and `Papers.arxiv_2604_23217.downstreamDisturbanceOBar` evaluates `betaPrime Rp Xp (j.1 + 1)` with an explicit `j.1 + 1 < Nc` boundary guard (returning `0` at the terminal node).

6. **Sign of `C_i x` in customer squared-voltage equations (`Section 5.1–5.2, Eqs. (17)–(18)`, `main-v1.tex` lines 510 and 517)**
   - **Note**: Eq. `(17)` prints $v_i^2(t) = C_i x(t) - o_i(\rho(t), q_c(t)) + v_0'^2(t)$ (and Eq. `(18)` prints $+C_i \hat{x}(t)$). Under the Lur'e input definition $m_i(t) = C_i x(t) + u_i(t)$ with $m_i(t) = \bar{v}^2 - v_i^2(t)$ and $u_i(t) = \bar{v}^2 - v_0'^2(t) + o_i(\rho(t), q_c(t))$, consistency requires $v_i^2(t) = -C_i x(t) - o_i(\rho(t), q_c(t)) + v_0'^2(t)$ (matching $C$ in Eq. `(16)` having nonpositive entries).
   - **Lean witness**: `Papers.arxiv_2604_23217.not_eq_lureMeasuredInput_of_eq17_posSign` proves that the printed $+C_i x$ sign implies $(C x(t))_i = 0$ whenever $\bar{v}^2 - v_i^2(t) = (C x(t) + u(t))_i$.
   - **Amended formalization**: `Papers.arxiv_2604_23217.distFlowVoltageSq` defines $v_i^2(t) = -(C x(t))_i - o_i + v_0'^2(t)$, verified in `distFlow_droop_isLurePlantTrajectory` and `distFlowVoltageSq_estimate_iss`.

7. **Fifth customer reactive-power saturation limit (`Section 5.2, line 552`, `main-v1.tex`)**
   - **Note**: Using $\bar{s}_5 = 3600\text{ VA}$ and $\rho_{g,5} = 3000\text{ W}$ from Table 1, the formula $\bar{q}_5 = \sqrt{\bar{s}_5^2 - \rho_{g,5}^2}$ evaluates to $\sqrt{3960000} = 600\sqrt{11} \approx 1989.97\text{ VAr}$, whereas line 552 prints $1900.0$.
   - **Lean witness**: `Papers.arxiv_2604_23217.lvTableQBar_five_ne_1900` proves `lvTableQBar 4 = Real.sqrt 3960000`, `1989 < lvTableQBar 4 < 1990`, and `lvTableQBar 4 ≠ 1900`.
   - **Amended formalization**: `Papers.arxiv_2604_23217.lvTableQBar` uses the exact square-root formula, and `lvTable_droop_sector_one` proves the $\zeta = 1$ incremental sector condition for all five customers in Table 1.

## Source & Attribution

- **Title**: *Secure estimator design for Lur'e-type systems with nonuniformly and synchronously sampled measurements under attacks [extended version]*
- **Author(s)**: Julian Gootzen, Michelle S. Chong
- **Copyright**: Copyright © 2026 Julian Gootzen, Michelle S. Chong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23217 (`arXiv:2604.23217v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, and counterexamples live in `namespace Papers.arxiv_2604_23217` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

- **Combined LMI formulation for Theorems 1–2**: As recorded in `## Formalization Notes`, the literally printed LMI conditions `(10)`–`(12)` and separated Appendix A conditions `(38)` in `arXiv:2604.23217v1` are infeasible when $0 < \bar{T}$ and $P_2 > 0$. The formalization states and proves Theorem 1 (`thm_coupled_system`) and Theorem 2 (`thm_multi_observer`, `thm_multi_observer_general`) on the jointly feasible combined LMIs `lmiCombined1` and `lmiCombined2` combining $Q_1 - Q_2$ with $R_1 + \bar{T} R_2$ and $R_1 + \bar{T} R_3$, without assuming the invalid global $U \le \bar{a}_U |\xi|^2$ bound in `(23)` (handled via the $(1 - \varepsilon)$-split integral inequality `integral_trick_V2_le`).
- **Initial observer states in Theorem 2**: `thm_multi_observer` matches the exact `(13)` form in `x 0 - selectedEstimate h2Na xhat 0` under the common initial observer state convention `∀ o, xhat o 0 = xhat₀`, while `thm_multi_observer_general` establishes the attack-independent ISS bound for arbitrary observer initial states in terms of `‖tilde_z 0‖`.
- **Section 5 low-voltage distribution grid case study**: All DistFlow plant/output definitions `(14)`–`(18)`, the exact $\zeta = 1$ incremental sector characterization of the saturated dead-zone droop controller (`droopNonlinearity_sector_one_iff`), the Table 1 (`Nc = 5`) parameters and sector verification (`lvTable_droop_sector_one`), and the 8-step periodic sampling schedule (`isBoundedSamplingSchedule_periodic8`) are formalized in `PowerGridCaseStudy.lean`, bridged to `IsLurePlantTrajectory` in `distFlow_table1_system_ready`. Because the numerical YALMIP LMI solution matrices cited on line 554 of `main-v1.tex` reside on an external GitLab link omitted from the `arXiv:2604.23217v1` tarball (and numerical ODE plots such as Figure 3 / `Figures/errorplot.tex` are simulation outputs), `PowerGridWitness.lean` proves a dimension-independent joint LMI feasibility criterion (`joint_lmiCombined_posDef`) and an explicit `Nc = 3, Na = 1` end-to-end radial DistFlow voltage-estimation non-vacuity witness (`distFlow_witness_voltage_iss`).

## Module Guide

| File | Paper Sections / Equations | Key Declarations |
| --- | --- | --- |
| [`LureSystem.lean`](Papers/arxiv_2604_23217/LureSystem.lean) | Sec. 3, Eqs. `(1)`–`(4)`, Assumptions 1–3 | `IsIncrementalSectorBounded`, `IsAttackBounded`, `IsBoundedSamplingSchedule`, `IsLurePlantTrajectory` |
| [`MatrixSpectral.lean`](Papers/arxiv_2604_23217/MatrixSpectral.lean) | Sec. 4.3 & App. A matrix tools | `posDef_fromBlocks₂₂_iff`, `blockMat`, `blockMat_schur_posDef_iff`, `exists_eps_kappa_convex_neg_of_hermitian` |
| [`MatrixInequalities.lean`](Papers/arxiv_2604_23217/MatrixInequalities.lean) | Sec. 4.3 Eqs. `(10)`–`(12)`, App. A `Q₁`–`Q₇`, `R₁`–`R₃`, Eq. `(38)` | `lmiCond1`, `lmiCombined1`, `lmiCombined2`, `q1Mat`–`q7Mat`, `r1Mat`–`r3Mat`, `q1_sub_q2_negSemidef` |
| [`MultiObserver.lean`](Papers/arxiv_2604_23217/MultiObserver.lean) | Sec. 4.1–4.3, Eqs. `(5)`–`(7)` | `SuperObserver`, `SubObserver`, `IsMultiObserverTrajectory`, `consistencyMeasure`, `selectedEstimate`, `selectedEstimate_err_le` |
| [`CombinedLmiSchur.lean`](Papers/arxiv_2604_23217/CombinedLmiSchur.lean) | Thm. 1 / App. A combined LMI Schur reductions | `q1_sub_q2_add_r1_add_r2_negDef`, `q1_sub_q2_add_r1_add_r3_negDef`, `exists_eps_kappa_convex_neg_combined` |
| [`LyapunovDerivative.lean`](Papers/arxiv_2604_23217/LyapunovDerivative.lean) | App. A, Eqs. `(22)`–`(35)` | `lyapV1`, `lyapV2Epoch`, `lyapV3Epoch`, `lyapUEpoch`, `lyapUEpoch_jump_le`, `lyapUEpoch_hasDerivWithinAt_and_bound`, `lyapUEpoch_le_affine_exp_Icc` |
| [`LmiBlockRestriction.lean`](Papers/arxiv_2604_23217/LmiBlockRestriction.lean) | Thm. 2 block restriction & LMI counterexamples | `posDef_neg_lmiCombined1_single`, `posDef_neg_lmiCombined2_single`, `not_posSemidef_neg_*`, `not_eq_lmiCond2Raw_schur_example` |
| [`StabilityProof.lean`](Papers/arxiv_2604_23217/StabilityProof.lean) | Sec. 4.3, Theorems 1–2, Eqs. `(9)`, `(13)` | `thm_coupled_system`, `thm_multi_observer_general`, `thm_multi_observer` |
| [`PowerGridCaseStudy.lean`](Papers/arxiv_2604_23217/PowerGridCaseStudy.lean) | Sec. 5, Eqs. `(14)`–`(18)`, Table 1 (`Nc = 5`), periodic schedule | `droopNonlinearity_sector_one_iff`, `distFlow_droop_isLurePlantTrajectory`, `distFlowVoltageSq_estimate_iss`, `lvTable_droop_sector_one`, `isBoundedSamplingSchedule_periodic8` |
| [`PowerGridWitness.lean`](Papers/arxiv_2604_23217/PowerGridWitness.lean) | Joint LMI feasibility & concrete DistFlow witness | `l2_opNorm_le_of_blockDiag`, `joint_lmiCombined_posDef`, `witness_joint_lmi_posDef`, `distFlow_witness_voltage_iss`, `distFlow_table1_system_ready` |
