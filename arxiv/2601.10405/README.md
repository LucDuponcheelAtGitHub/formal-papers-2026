# A Predictive Model for Synergistic Oncolytic Virotherapy (`arXiv:2601.10405v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, non-dimensionalization and quasi-steady-state
approximation (QSSA) reduction, well-posedness, viral basic reproduction numbers, sensitivity
elasticities, and monotherapy and combined equilibrium stability analyses from
`arXiv:2601.10405v1`. Several compiled stability, coexistence, and calibrated steady-state claims
in Theorems 2(3), 3(3), and 4(3)–(5), Table 3, and Appendices D.2–D.4 do not hold as stated; all
sound definitions, upstream results, amended criteria, positive witnesses, and standard-Lean-axioms
refutations are proved in `namespace Papers.arxiv_2601_10405` (see `## Formalization Notes`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Joseph Malinzi, Amina Eladdadi, Rachid Ouifki, Raluca Eftimie, Anotida Madzvamuse, and
Helen M. Byrne, *"A Predictive Model for Synergistic Oncolytic Virotherapy: Unveiling the
Ping-Pong Mechanism and Optimal Timing of Combined Vesicular Stomatitis and Vaccinia Viruses"*
(`arXiv:2601.10405v1`), together with the corresponding compiling counterexamples and repaired
theorems in `namespace Papers.arxiv_2601_10405` proved under standard Lean axioms.

---

### 1. Local Stability of Positive Monotherapy Coexistence Equilibria $X^1_c$ and $X^2_c$

- **Source location**: Section 4.2.1, Theorem 2(3) (`Main_file.tex:466`) and Appendix D.2
  (`Main_file.tex:1264-1267`); Section 4.2.2, Theorem 3(3) (`Main_file.tex:481`) and Appendix D.3
  (`Main_file.tex:1286`).
- **Source statement**: Theorems 2(3) and 3(3) state that the positive monotherapy coexistence
  equilibria $X^1_c = (y_u^*, y_1^*, x_1^*)$ and $X^2_c = (y_u^*, y_2^*, x_2^*)$ exist when
  $a_i (\delta_i + \beta_i + \delta_i \kappa_i) < b_i \beta_i$ ($i = 1, 2$) and are unconditionally
  locally asymptotically stable whenever they exist.
- **Mathematical note**: While existence under $a_i (\delta_i + \beta_i + \delta_i \kappa_i) <
  b_i \beta_i$ holds (`existsUnique_pos_vvOnlyEquilibrium_iff`, `exists_pos_vsvOnlyEquilibrium_iff`)
  and the $3 \times 3$ VV monotherapy Jacobian $J(X^1_c)$ always satisfies $\mathrm{tr}(J(X^1_c)) < 0$
  and $\det(J(X^1_c)) < 0$ (`trace_vvOnlyJacobianAt_neg_of_isPosMonoEquilibrium`,
  `det_vvOnlyJacobianAt_neg_of_isPosMonoEquilibrium`), Hurwitz stability of a $3 \times 3$ Jacobian
  by the cubic Routh–Hurwitz criterion additionally requires the Hopf condition
  $(-\mathrm{tr}(J)) \cdot \Sigma_2(J) > -\det(J)$ (and in particular $\Sigma_2(J) > 0$). Because
  infection follows Michaelis–Menten saturation $\kappa_i + y_u + y_i$, when $\kappa_i < 1$ and
  $y_u^*$ is sufficiently small (including under the calibrated baseline parameters from
  Equation (12)), the $(0, 0)$ Jacobian entry becomes positive and
  $\Sigma_2(J) < 0$, so $X^i_c$ loses local asymptotic stability via a Hopf bifurcation. (Appendix
  D.2, `Main_file.tex:1247-1262`, also prints a copy-paste of the 5D symbols $X^3_0, X^3_1,
  J(E^3_1)$ in place of $X^1_0, X^1_1, J(X^1_1)$, while Appendix D.3, `Main_file.tex:1286`,
  prints `>` in place of `<` in its final sentence.)
- **Counterexamples & amended theorems**:
  - Compiling existential and universal counterexamples on strictly positive parameters
    (`NondimParams.IsStrictlyPositive`, with standing non-vacuity
    `Papers.arxiv_2601_10405.isStrictlyPositive_baselineNondimParams`):
    `Papers.arxiv_2601_10405.exists_pos_vvOnlyEquilibrium_not_isHurwitzStable` and
    `Papers.arxiv_2601_10405.not_forall_pos_vvOnlyEquilibrium_isHurwitzStable` (`MonotherapyVV.lean`),
    `Papers.arxiv_2601_10405.exists_pos_vsvOnlyEquilibrium_not_isHurwitzStable` and
    `Papers.arxiv_2601_10405.not_forall_pos_vsvOnlyEquilibrium_isHurwitzStable` (`MonotherapyVSV.lean`),
    and on `baselineNondimParams` itself in
    `Papers.arxiv_2601_10405.pos_vvOnlyEquilibrium_baselineNondimParams_unstable` and
    `Papers.arxiv_2601_10405.existsUnique_pos_vsvOnlyEquilibrium_baselineNondimParams_unstable`
    (`CombinedCoexistence.lean`).
  - Repaired Routh–Hurwitz equivalences, nonlinear local exponential decay theorems, and positive
    Hurwitz-stable witnesses: `Papers.arxiv_2601_10405.isHurwitzStable_vvOnlyJacobianAt_iff`,
    `exists_ball_localExpDecay_vvOnly_coexistence`,
    `Papers.arxiv_2601_10405.exists_pos_vvOnlyEquilibrium_isHurwitzStable`
    (`MonotherapyVV.lean`); `Papers.arxiv_2601_10405.isHurwitzStable_vsvOnlyJacobianAt_iff`,
    `exists_ball_localExpDecay_vsvOnly_coexistence`,
    `Papers.arxiv_2601_10405.exists_pos_vsvOnlyEquilibrium_isHurwitzStable` (`MonotherapyVSV.lean`).
  - Downstream results not formalized (depend on Theorem 2(3) or Theorem 3(3)): None (all
    existence, uniqueness, Routh–Hurwitz characterization, and positive stability witness results
    are formalized).

---

### 2. 5D Stability and Transverse Invasion of Embedded Single-Virus Equilibria $X^1_c$ and $X^2_c$

- **Source location**: Section 4.2.3, Theorem 4(3)–(4) (`Main_file.tex:498-499`) and Appendix D.4
  (`Main_file.tex:1309, 1313`).
- **Source statement**: Theorem 4(3)–(4) and the second paragraph of Appendix D.4 state that in the
  complete 5-dimensional VV-VSV system, $X^1_c = (y_u^*, y_1^*, 0, x_1^*, 0)$ is stable whenever
  $a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1) < b_1 \beta_1$ and $X^2_c = (y_u^*, 0, y_2^*, 0,
  x_2^*)$ is stable whenever $a_2 (\delta_2 + \beta_2 + \delta_2 \kappa_2) < b_2 \beta_2$; two
  paragraphs later (`Main_file.tex:1313`), Appendix D.4 states that when both inequalities hold,
  both $X^1_c$ and $X^2_c$ are unstable.
- **Mathematical note**: In the 5-dimensional QSSA system, the characteristic polynomial at
  $X^1_c$ (resp. $X^2_c$) factors into the 3-dimensional resident-virus monotherapy characteristic
  polynomial times the characteristic polynomial of a $2 \times 2$ transverse partner-virus invasion
  block (`charpoly_qssaJacobianAt_embedVVOnly`, `charpoly_qssaJacobianAt_embedVSVOnly`). Thus:
  1. Even when $X^1_c$ (resp. $X^2_c$) is Hurwitz stable within its 3-dimensional monotherapy
     subspace, it becomes unstable in $\mathbb{R}^5$ whenever the transverse invasion reproduction
     number exceeds unity (`vsvInvasionR0 p X > 1` or `vvInvasionR0 p X > 1`).
  2. Conversely, even when both basic reproduction numbers exceed unity
     (`IsStrongSynergyRegime p`, i.e., $1 < \mathcal{R}_0^1$ and $1 < \mathcal{R}_0^2$), the
     resident virus reduces the uninfected tumor pool $y_u^* < 1$ so that the partner virus's
     invasion reproduction number satisfies `vsvInvasionR0 p X < vsvR0 p` (resp.
     `vvInvasionR0 p X < vvR0 p`), allowing $X^1_c$ or $X^2_c$ to remain Hurwitz stable in
     $\mathbb{R}^5$ via competitive exclusion.
- **Counterexamples & amended theorems** (`CombinedBoundary.lean`):
  - Compiling existential and universal counterexamples to unconditional 5D stability
    (3D-Hurwitz-stable monotherapy states destabilized by transverse partner-virus invasion):
    `Papers.arxiv_2601_10405.exists_pos_vvOnlyEquilibrium_hurwitz3D_not_hurwitz5D`,
    `Papers.arxiv_2601_10405.exists_pos_vsvOnlyEquilibrium_hurwitz3D_not_hurwitz5D`,
    `Papers.arxiv_2601_10405.not_forall_pos_vvOnlyEquilibrium_hurwitz5D`, and
    `Papers.arxiv_2601_10405.not_forall_pos_vsvOnlyEquilibrium_hurwitz5D`.
  - Compiling existential and universal counterexamples to instability under dual
    supercriticality (`IsStrongSynergyRegime p` with 5D-Hurwitz-stable boundary exclusion):
    `Papers.arxiv_2601_10405.exists_pos_vvOnlyEquilibrium_strongSynergy_hurwitz5D`,
    `Papers.arxiv_2601_10405.exists_pos_vsvOnlyEquilibrium_strongSynergy_hurwitz5D`, and
    `Papers.arxiv_2601_10405.not_forall_strongSynergy_monotherapyBoundary_unstable`.
  - Exact repaired 5D Hurwitz and nonlinear exponential stability theorems:
    `isHurwitzStable_qssaJacobianAt_embedVVOnly_iff`,
    `Papers.arxiv_2601_10405.isHurwitzStable_qssaJacobianAt_embedVVOnly_iff_routhHurwitz`,
    `exists_ball_localExpDecay_embedVVOnly`,
    `isHurwitzStable_qssaJacobianAt_embedVSVOnly_iff`,
    `Papers.arxiv_2601_10405.isHurwitzStable_qssaJacobianAt_embedVSVOnly_iff_routhHurwitz`, and
    `exists_ball_localExpDecay_embedVSVOnly`.
  - Downstream results not formalized (depend on Theorem 4(3)–(4)): None (exact 5D characteristic
    polynomial factorizations, transverse invasion criteria, and boundary witnesses are formalized).

---

### 3. Existence of Full 5D Coexistence Equilibria $X^3_c$ and Calibrated Steady States (Table 3)

- **Source location**: Section 4.2.3, Theorem 4(5) (`Main_file.tex:500`), Section 4.3 (Table 3,
  `Main_file.tex:512-550`), and Appendix D.4 (`Main_file.tex:1311-1314`).
- **Source statement**:
  1. Theorem 4(5) and Appendix D.4 state that positive 5-component coexistence equilibria $X^3_c$
     exist whenever both single-virus coexistence equilibria $X^1_c$ and $X^2_c$ are unstable (in
     particular when $1 < \mathcal{R}_0^1$ and $1 < \mathcal{R}_0^2$).
  2. Section 4.3 and Table 3 report six biologically feasible steady
     states under the calibrated parameter vector of Equation (12),
     labeling the VSV-only steady state $(x_1, x_2) \approx (0, 4.205)$,
     $(y_1, y_2) \approx (0, 0.0001)$, $y_u \approx 8 \times 10^{-6}$ (with displayed factor
     $\lambda^2 - 0.038\lambda + 0.0007$) as **Stable**, and listing two additional VSV-only rows
     with $y_2 = 2.73$ and $y_2 = 4.771$.
- **Mathematical note**:
  1. While dual supercriticality (`IsStrongSynergyRegime p`) is necessary for a positive 5-component
     equilibrium (`isStrongSynergyRegime_of_isPosCombinedEquilibrium`), it is not sufficient—even
     when both $X^1_c$ and $X^2_c$ are unstable in $\mathbb{R}^5$. Under equal Michaelis–Menten
     constants $\kappa_1 = \kappa_2$ and $\theta_1 > 0$, coexistence additionally requires strict
     replication-potential asymmetry
     $\frac{(b_1 - a_1)\beta_1}{a_1 \delta_1} < \frac{(b_2 - a_2)\beta_2}{a_2 \delta_2}$
     (`replicationAsymmetry_of_isPosCombinedEquilibrium`) together with compatibility of the
     $\mathrm{IFN}$-$\alpha$ balance with total tumor carrying capacity. On the paper's calibrated
     `baselineNondimParams`, both $\mathcal{R}_0^1 > 1$ and $\mathcal{R}_0^2 > 1$ hold and both
     $X^1_c$ and $X^2_c$ are unstable in $\mathbb{R}^5$, yet no positive 5-component coexistence
     equilibrium exists.
  2. Every non-negative VSV-only equilibrium with $y_2 > 0$ satisfies $y_u + y_2 < 1$ (and hence
     $y_2 < 1$), so states with $y_2 = 2.73$ or $y_2 = 4.771$ cannot be equilibria of
     `qssaVectorField`. Moreover, `baselineNondimParams` admits a unique positive VSV-only
     equilibrium ($y_u^* \in (7.60 \times 10^{-6}, 7.61 \times 10^{-6})$,
     $x_2^* \in (4.20, 4.21)$), at which VV cannot invade transversely, but
     $\Sigma_2(J_{\mathrm{VSV}}(X^2_c)) < 0$ (consistent with the positive-real-part roots of the
     factor $\lambda^2 - 0.038\lambda + 0.0007$ printed in Table 3), so this equilibrium is not
     Hurwitz stable in either $\mathbb{R}^3$ or $\mathbb{R}^5$.
- **Counterexamples & amended theorems** (`CombinedCoexistence.lean`):
  - Exact 5D coexistence characterization and necessary conditions:
    `qssaVectorField_eq_zero_iff_of_pos`, `isPosCombinedEquilibrium_iff_algebraic`,
    `isStrongSynergyRegime_of_isPosCombinedEquilibrium`, and
    `replicationAsymmetry_of_isPosCombinedEquilibrium`.
  - Positive Hurwitz-stable and locally exponentially stable 5D coexistence witness:
    `exists_posCombinedEquilibrium_isHurwitzStable` and
    `Papers.arxiv_2601_10405.exists_posCombinedEquilibrium_localExpDecay`.
  - Calibrated baseline disproofs and steady-state audit (under standing non-vacuity
    `Papers.arxiv_2601_10405.isStrictlyPositive_baselineNondimParams`):
    `Papers.arxiv_2601_10405.not_exists_isPosCombinedEquilibrium_baselineNondimParams`,
    `Papers.arxiv_2601_10405.vsvOnly_equilibrium_y2_lt_one`,
    `Papers.arxiv_2601_10405.existsUnique_pos_vsvOnlyEquilibrium_baselineNondimParams_unstable`,
    `Papers.arxiv_2601_10405.pos_vvOnlyEquilibrium_baselineNondimParams_unstable`,
    `Papers.arxiv_2601_10405.baseline_equilibrium_stability_summary`, and
    `Papers.arxiv_2601_10405.not_forall_unstableBoundary_exists_posCombinedEquilibrium`.
  - Downstream results not formalized (depend on Theorem 4(5) or Table 3): None (algebraic
    characterization, necessary conditions, and Hurwitz-stable witness are formalized).

---

### 4. Tabulated Elasticities, Reproduction Numbers, Critical Burst Sizes, and Calibration Figures

- **Source location**: Section 6.1, Table 4
  (`Main_file.tex:725, 736-737`), Section 6.2 (`Main_file.tex:765`), Appendix B.2
  (Table 9, `Main_file.tex:1071-1097`), Appendix E.3 (Table 11, `Main_file.tex:1402-1422`),
  Section 6.3 (`Main_file.tex:779-795, 820`), Section 6.4 and Figure 12
  (`PhasePlotForR.png`, `Main_file.tex:830, 837`), Appendix A Tables 5 and 8
  (`Main_file.tex:915, 995`), and Appendix E.2 (`Main_file.tex:1392-1396`).
- **Source statement**:
  1. Using $S_p = \frac{\partial \mathcal{R}_0^i}{\partial p} \cdot \frac{p}{\mathcal{R}_0^i}$ and
     the partial derivatives in Equations (18)–(20), Tables 9 and 11 report $S_{\beta_i} = 0.45$,
     $S_{b_i} = 0.40$, and $S_{\delta_i} = -0.35$ for both VV and VSV across the HT29 and 4T1
     models.
  2. Substituting the HT29 and 4T1 parameters from Table 8 into Equations (14)–(15) and the direct
     ratios in Table 4 / Appendix E.2, the text prints
     $b_1^{\mathrm{critical}} \approx 0.034$, $b_2^{\mathrm{critical}} \approx 0.052$ (with
     `5,882`-fold and `1,923`-fold margins above threshold), HT29 values
     $\mathcal{R}_1 = 1855.07$, $\mathcal{R}_2 = 363.64$, ratio $0.196$, and 4T1 values
     $\mathcal{R}_1 = 347.83$, $\mathcal{R}_2 = 51.02$, ratio $0.147$.
  3. Section 6.4 (`Main_file.tex:830`) describes the optimal point as lying inside the Partial
     Response regime ($\mathcal{R}_0^1 > 1, \mathcal{R}_0^2 < 1$), whereas Figure 12
     (`PhasePlotForR.png`, `Main_file.tex:837`) plots the star
     `(5.1, 1.0)` on the boundary $\mathcal{R}_0^2 = 1$. Appendix A Table 5
     (`Main_file.tex:915`) lists VSV tumor lysis rate $1/24 \approx 0.0417$, while Table 8
     (`Main_file.tex:995`) lists $l_2 = 0.04$ (HT29) and $0.042$ (4T1).
- **Mathematical note**:
  1. Because $\mathcal{R}_0^i = \frac{b_i \beta_i}{a_i (\delta_i + \beta_i + \delta_i \kappa_i)}$ is
     strictly linear in $b_i$ and homogeneous of degree $0$ in $(\beta_i, \delta_i)$, the exact
     elasticities satisfy $S_{b_i} = 1$ identically (never $0.40$) and
     $S_{\beta_i} = -S_{\delta_i} = \frac{\delta_i (1 + \kappa_i)}{\delta_i + \beta_i + \delta_i
     \kappa_i} \in (0, 1)$ (so $S_{\beta_i} + S_{\delta_i} = 0$ identically, never $0.45 - 0.35 =
     0.10$) for all non-zero parameters.
  2. Evaluating the direct-plug HT29 expressions gives $0.01 + 0.20 + 0.01 \times 2.5 = 0.235$ and
     $0.02 + 0.10 + 0.02 \times 2.5 = 0.170$, yielding exact HT29 values
     $b_1^{\mathrm{critical}} = \frac{141}{4000} = 0.03525$,
     $b_2^{\mathrm{critical}} = \frac{17}{250} = 0.068$,
     $\mathcal{R}_1 = \frac{800000}{141} \approx 5673.76$ (fold margin $800000/141$),
     $\mathcal{R}_2 = \frac{25000}{17} \approx 1470.59$ (fold margin $25000/17$), and synergy
     ratio $\frac{141}{544} \approx 0.2592$; for 4T1 ($K = 600, l_2 = 0.042$), the exact values are
     $\mathcal{R}_1 = \frac{800000}{131} \approx 6106.87$,
     $\mathcal{R}_2 = \frac{500000}{287} \approx 1742.16$, and synergy ratio
     $\frac{655}{2296} \approx 0.2853$ (while the dimensional next-generation spectral radius
     $(\mathbf{F}_i \mathbf{V}_i^{-1})_{0,0}$ incorporates the scaling
     $\tilde{b}_i = b_i l_i K t_0 / V_i^*$; see `vvR0_toNondimParams_eq_nextGenMatrix`). All
     qualitative sign, ordering, and supercriticality conclusions ($0 < S_{\beta_i} < 1$,
     $S_{b_i} > 0$, $-1 < S_{\delta_i} < 0$, $0 < b_1^{\mathrm{critical}} <
     b_2^{\mathrm{critical}} \ll b_i$, and $1 < \mathcal{R}_0^2 < \mathcal{R}_0^1$) remain valid.
- **Exact evaluations & amended identities** (`ReproductionNumbers.lean`):
  `elasticity_viralR0_b`, `elasticity_viralR0_beta`, `elasticity_viralR0_delta`,
  `elasticity_viralR0_beta_add_delta`, `elasticity_viralR0_beta_bounds`,
  `elasticity_viralR0_delta_bounds`, `dimCriticalBurstSize1_ht29FullParams`,
  `dimCriticalBurstSize2_ht29FullParams`, `ht29_vv_burstSize_margin`,
  `ht29_vsv_burstSize_margin`, `dimCriticalBurstSize1_lt_dimCriticalBurstSize2_ht29`,
  `directPlugVV_R0_ht29FullParams`, `directPlugVSV_R0_ht29FullParams`,
  `directPlug_synergyRatio_ht29FullParams`, `directPlugVV_R0_fourT1FullParams`,
  `directPlugVSV_R0_fourT1FullParams`, `directPlug_synergyRatio_fourT1FullParams`,
  `toNondimParams_supercritical_and_vv_dominates_ht29`, and
  `toNondimParams_supercritical_and_vv_dominates_fourT1`.

---

### 5. Non-Dimensionalization Scaling Constraints and Formula Notation (Section 2.2 & Appendix C.1–C.2)

- **Source location**: Section 2.2 (`Main_file.tex:254-255, 349`) and Appendix C.1–C.2
  (Table 10, Equations (27) and (28)–(29), `Main_file.tex:1149-1150, 1155, 1175, 1177, 1185-1189`).
- **Source statement**:
  1. Appendix C.1 (`Main_file.tex:1155, 1175`) states that the characteristic viral and molecular
     concentration scales $V_1^*, V_2^*, C_1^*, C_2^*$ can be chosen based on typical physiological
     ranges or set to unity for simplicity when reducing Equations (1)–(7) to Equations (21)–(25).
  2. Table 10 (`Main_file.tex:1149-1150`), Appendix C.1
     (`Main_file.tex:1177`), and Appendix C.2 (`Main_file.tex:1185-1189`) write
     $z_1 = (\alpha_1 / \delta_3) y_1$, $z_2 = (\alpha_2 / (\delta_4 + \lambda z_1)) y_2$,
     $\theta_1 = \alpha_2 \delta_3 / (\alpha_1 \lambda)$, and
     $\theta_2 = \delta_3 \delta_4 / (\lambda \alpha_1)$, omitting the dimensionless bars/tildes
     ($\bar{a}_1, \bar{a}_2, \tilde{\lambda}$) defined in Table 10.
  3. Section 2.2 prose (`Main_file.tex:349`) writes $K_u + T_u + T_I$ in the Michaelis–Menten viral
     depletion denominator rather than $K_i + T_u + T_1 + T_2$ as in Equations (4)–(5)
     (`Main_file.tex:254-255`).
- **Mathematical note**:
  1. Using the definitions in Table 10 and Equation (27), the dimensionless viral equations
     (24)–(25) contain the identical coefficient $\bar{\beta}_i$ in both cell infection and viral
     depletion; the rescaled dimensional equations (4)–(5) match Equations (24)–(25) identically
     under $V_1^* = V_2^* = K$ (`qssaVectorField_of_fullVectorField_scaling`), whereas choosing
     $V_1^* = V_2^* = 1 \neq K$ produces a mismatch in the viral loss term
     (`fullVectorField_scaling_ne_qssaVectorField_of_V1Star_eq_one`).
  2. Restoring the dimensionless groups $\bar{a}_1 = \alpha_1 K t_0 / C_1^*$,
     $\bar{a}_2 = \alpha_2 K t_0 / C_2^*$, and $\tilde{\lambda} = \lambda C_1^* t_0$ makes
     $z_1 = (\bar{a}_1 / \delta_3) y_1$ and
     $z_2 = (\bar{a}_2 / (\delta_4 + \tilde{\lambda} z_1)) y_2 = (\theta_1 / (\theta_2 + y_1))
     y_2$ exact (`qssaZ2_eq_qssaZ2Theta`), with scale-invariant synergy parameters
     $\theta_1 = (\alpha_2 \mu_1) / (\alpha_1 \lambda C_2^*)$ and
     $\theta_2 = (\mu_1 \mu_2) / (\lambda \alpha_1 K)$ (`FullParams.toNondimParams_θ₁_eq`,
     `FullParams.toNondimParams_θ₂_eq`), differing from the unbarred printed expressions on
     `ht29FullParams` (`toNondimParams_θ₁_ne_printed_ht29`, `toNondimParams_θ₂_ne_printed_ht29`).
- **Verified identities & discrepancy disproofs** (`Defs.lean`):
  `qssaZ2_eq_qssaZ2Theta`, `synergyBeta2_reconstructFullState`,
  `qssaVectorField_of_fullVectorField_scaling`,
  `fullVectorField_scaling_ne_qssaVectorField_of_V1Star_eq_one`, `FullParams.toNondimParams_θ₁_eq`,
  `FullParams.toNondimParams_θ₂_eq`, `toNondimParams_θ₁_ne_printed_ht29`, and
  `toNondimParams_θ₂_ne_printed_ht29`.

## Source & Attribution

- **Title**: *A Predictive Model for Synergistic Oncolytic Virotherapy: Unveiling the Ping-Pong Mechanism and Optimal Timing of Combined Vesicular Stomatitis and Vaccinia Viruses*
- **Author(s)**: Joseph Malinzi, Amina Eladdadi, Rachid Ouifki, Raluca Eftimie, Anotida Madzvamuse, Helen M. Byrne
- **Copyright**: Copyright © 2026 Joseph Malinzi, Amina Eladdadi, Rachid Ouifki, Raluca Eftimie, Anotida Madzvamuse, Helen M. Byrne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10405 (`arXiv:2601.10405v1`); arXiv q-bio.QM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2601_10405` across the concrete modules under
`Papers/arxiv_2601_10405/` and are verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture or
preprint hypotheses.

- **Formalized mathematical content**:
  - The 7-compartment dimensional ODE model (Section 2.2), the $\mathrm{IFN}$-$\alpha$-modulated
    VSV infection rate $\tilde{\beta}_2(C_2)$, the Gaussian-approximated delayed viral injection
    equations (Section 3.1), calibrated HT29, 4T1, and baseline dimensionless parameter sets
    (Section 5.1, Appendix A), and the exact non-dimensionalization and molecular QSSA reduction to
    the 5-dimensional dimensionless system (Appendix C.1–C.2).
  - Theorem 1 (Section 4.1 & Appendix D.1): local, maximal, and
    global $[0, \infty)$ existence and uniqueness, forward invariance of $\mathbb{R}^5_+$, strict
    viral positivity preservation, positive invariance of the compact biological domain $\Omega$,
    and asymptotic viral upper bounds.
  - Theorems 2 and 3 (Section 4.2.1–4.2.2 & Appendix D.2–D.3): 3-dimensional VV and VSV
    monotherapy subsystems, equilibria $X^i_0, X^i_1, X^i_c$, exact $3 \times 3$ Jacobians and
    characteristic polynomials, both linearized ($\lambda = 1$) and nonlinear Lyapunov instability
    with trajectory escape for $X^1_0, X^2_0$, repaired cubic Routh–Hurwitz Hopf stability
    equivalences, nonlinear Poincaré–Lyapunov local exponential stability, and positive witnesses and
    counterexamples.
  - Theorem 4 and Section 4.3 (Table 3 & Appendix D.4): 5-dimensional combined equilibria
    $X^3_0, X^3_1, X^1_c, X^2_c, X^3_c$, exact $5 \times 5$ Jacobians and block-factored
    characteristic polynomials, linearized and nonlinear Lyapunov instability with trajectory escape
    inside $\Omega$ for $X^3_0$, transverse viral invasion reproduction numbers, repaired 5D Hurwitz
    and local exponential stability criteria, a Hurwitz-stable 5D interior coexistence witness, and
    an exact steady-state and stability audit on the calibrated baseline parameters.
  - Section 6, Appendix B.2, and Appendix E: $2 \times 2$ next-generation matrices $\mathbf{F}_i,
    \mathbf{V}_i, \mathbf{F}_i \mathbf{V}_i^{-1}$, dimensional-to-dimensionless bridge for
    $\mathcal{R}_0^1$ and $\mathcal{R}_0^2$, critical burst size bifurcation thresholds
    $b_i^{\mathrm{critical}}$, partial derivatives and normalized elasticity conservation laws, and
    the four-regime $(\mathcal{R}_0^1, \mathcal{R}_0^2)$ therapeutic landscape.
- **Empirical and numerical-simulation sections**: Empirical digitized tumor-volume tables and
  nonlinear least-squares curve-fitting plots (Appendix A), numerical ODE trajectory and timing
  sweeps (Sections 3.2 and 5), numerical continuation plot for $\lambda^{\mathrm{critical}} \approx
  0.001$ (Section 6.3), and Monte Carlo Latin Hypercube Sampling PRCC bar charts (Appendix B.1) are
  computational/empirical studies rather than analytical theorems.
- **Statement discrepancies**: Additional quantitative discrepancies in tabulated elasticities,
  direct-plug reproduction numbers, critical burst sizes, and Appendix C.1–C.2 scaling/parameter
  formulas are documented with exact evaluations and counterexamples in `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2601_10405/Defs.lean` | 7D dimensional model (`FullParams`, `synergyBeta2`, `fullVectorField`), Gaussian delayed injection (`gaussianKernel`, `delayedInjectionVectorField`), calibrated parameters (`ht29FullParams`, `fourT1FullParams`, `baselineNondimParams`), non-dimensionalization, 5D QSSA reduction (`qssaVectorField`, `qssaVectorField_of_fullVectorField_scaling`), and Appendix C.1–C.2 scale-choice/formula disproofs (`fullVectorField_scaling_ne_qssaVectorField_of_V1Star_eq_one`, `toNondimParams_θ₁_ne_printed_ht29`, `toNondimParams_θ₂_ne_printed_ht29`). |
| `Papers/arxiv_2601_10405/WellPosedness.lean` | Theorem 1 & Appendix D.1: `regularDomain` $C^1$ smoothness, maximal and global forward existence/uniqueness (`exists_maximal_qssaSolution`, `existsUnique_global_qssaSolution_nonnegOrthant`), positivity (`positivity_of_qssaSolution`), positive invariance of $\Omega$ (`boundedDomain_invariant`), viral differential bounds (`qssaVectorField_virus_le_of_totalTumor_le_one`), and explicit $\limsup$ asymptotic bounds (`eventually_virus_le_add_eps`, `limsup_virus_le_of_qssaSolution`, `limsup_virus_le_of_qssaSolution_boundedDomain`). |
| `Papers/arxiv_2601_10405/ReproductionNumbers.lean` | Section 6, Appendix B.2, & Appendix E: `viralR0`, `vvR0`, `vsvR0`, `nextGenF`, `nextGenV`, `nextGenMatrix`, `vvR0_toNondimParams_eq_nextGenMatrix`, `criticalBurstSize`, HT29/4T1 rational evaluations and fold margins, partial derivatives, `elasticity` identities, and the four therapeutic regimes (`IsTreatmentFailureRegime`, `IsPartialResponseRegime`, `IsVSVDominantRegime`, `IsStrongSynergyRegime`). |
| `Papers/arxiv_2601_10405/MonotherapyVV.lean` | Theorem 2 & Appendix D.2: 3D VV monotherapy subsystem (`vvOnlyVectorField`, `vvOnlyJacobianAt`), linearized and nonlinear Lyapunov instability of $X^1_0$ (`exists_trajectory_escape_vvOnlyX0`, `not_lyapunovStable_vvOnlyX0`), stability equivalence for $X^1_1$, quadratic coexistence state `vvCoexistenceState` (`existsUnique_pos_vvOnlyEquilibrium_iff`), trace/determinant negativity, Routh–Hurwitz Hopf criterion, positive witnesses, and universal stability disproof (`not_forall_pos_vvOnlyEquilibrium_isHurwitzStable`). |
| `Papers/arxiv_2601_10405/MonotherapyVSV.lean` | Theorem 3 & Appendix D.3: 3D VSV monotherapy subsystem (`vsvOnlyVectorField`, `vsvOnlyJacobianAt`), linearized and nonlinear Lyapunov instability of $X^2_0$ (`exists_trajectory_escape_vsvOnlyX0`, `not_lyapunovStable_vsvOnlyX0`), stability equivalence for $X^2_1$, existence equivalence `exists_pos_vsvOnlyEquilibrium_iff`, Routh–Hurwitz criterion, local exponential decay, positive witnesses, and universal stability disproof (`not_forall_pos_vsvOnlyEquilibrium_isHurwitzStable`). |
| `Papers/arxiv_2601_10405/CombinedJacobian.lean` | Explicit $5 \times 5$ Jacobian matrix `qssaJacobianAt` and Fréchet derivative theorems `hasFDerivAt_qssaVectorField_at` and `hasFDerivAt_qssaVectorField_of_mem_regularDomain`. |
| `Papers/arxiv_2601_10405/CombinedBoundary.lean` | Theorem 4(1)–(4) & Appendix D.4: 5D boundary equilibria `combinedX0`, `combinedX1`, `embedVVOnly X`, and `embedVSVOnly X`, nonlinear Lyapunov instability and trajectory escape from $X^3_0$ (`exists_trajectory_escape_combinedX0`, `not_lyapunovStable_combinedX0`), factored characteristic polynomials, transverse invasion blocks (`vsvInvasionBlock`, `vvInvasionBlock`) and reproduction numbers (`vsvInvasionR0`, `vvInvasionR0`), repaired 5D stability equivalences, invasion/exclusion witnesses, and universal disproofs (`not_forall_pos_vvOnlyEquilibrium_hurwitz5D`, `not_forall_pos_vsvOnlyEquilibrium_hurwitz5D`, `not_forall_strongSynergy_monotherapyBoundary_unstable`). |
| `Papers/arxiv_2601_10405/CombinedCoexistence.lean` | Theorem 4(5), Section 4.3, & Table 3: positive 5D coexistence `IsPosCombinedEquilibrium`, algebraic reduction, necessary supercriticality and replication-asymmetry laws, Hurwitz-stable 5D coexistence witness (`exists_posCombinedEquilibrium_isHurwitzStable`), calibrated baseline steady-state audit (`baseline_equilibrium_stability_summary`), and universal coexistence disproof (`not_forall_unstableBoundary_exists_posCombinedEquilibrium`). |
