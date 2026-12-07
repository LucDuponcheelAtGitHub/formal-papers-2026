# Formalization of *Weighted partitions with interval restrictions: exact formulas and a bivariate master identity* (`arXiv:2606.11011`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Weighted partitions with interval restrictions: exact formulas and a bivariate master identity*
- **Author(s)**: George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, Runqiao Li
- **Copyright**: Copyright © 2026 George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, Runqiao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11011 (`arXiv:2606.11011`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the compiled mathematical definitions, conjectures, theorems, corollaries, remarks, and proofs in George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li, *Weighted partitions with interval restrictions: exact formulas and a bivariate master identity* (`arXiv:2606.11011`). All declarations live inside `namespace Papers.arxiv_2606_11011` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or `sorry`s.

General $q$-hypergeometric results extracted from the paper's background (the Rogers--Fine identity and the three-parameter Dixit--Goswami summation specializing to Andrews--Subbarao--Vidyasagar) are also proved under standard Lean axioms in `PaperLib.Analysis.QCalculus.RogersFine`.

## Module Map

- [Defs.lean](Papers/arxiv_2606_11011/Defs.lean): Interval-restricted partition families $a_2(n)$, $b_2(n)$, signed counts $a_2''(n)$, $b_2''(n)$, refinements $a_2(n; r)$, $b_2(n; r)$ on `Nat.Partition`, generating series $\mathcal{A}(z, q)$, $\mathcal{B}(z, q)$, arithmetic functions $\chi, \beta, \rho, \mu_u$, and small-$n$ sanity evaluations.
- [GeneratingFunctions.lean](Papers/arxiv_2606_11011/GeneratingFunctions.lean): Slice bijections (`a2SliceEquiv`, `b2SliceEquiv`), formal $q$-Pochhammer product identities, and convergent $q$-series evaluations (`calAEval`, `calBEval`).
- [BivariateSeries.lean](Papers/arxiv_2606_11011/BivariateSeries.lean): Auxiliary $q$-series $F(z, q)$, $H(z, q)$, regularized $(1 - z)H(z, q)$, the Dixit--Goswami specialization remark (`remark_dixitGoswami_specialization`), shift/iteration identities, and the $F$/$H$ telescoping relation.
- [MasterIdentityAnalytic.lean](Papers/arxiv_2606_11011/MasterIdentityAnalytic.lean): Analytic closed forms for $z\mathcal{A}(z, q)$ and $z\mathcal{B}(z, q)$, the analytic and formal power series bivariate master identity, and the $z = -1$ specialization (`weighted_relation_analytic`, `weighted_relation_formal`, `weighted_relation_coeff`).
- [CombinatorialBijectionA.lean](Papers/arxiv_2606_11011/CombinatorialBijectionA.lean): Shared partition-pair infrastructure and explicit bijective proof of `(1 + q) z 𝒜(z, q) = q F(z, q) - q / (1 - q)`.
- [CombinatorialBijectionB.lean](Papers/arxiv_2606_11011/CombinatorialBijectionB.lean): Explicit bijective proof of the rewritten closed form for `(1 + q) z ℬ(z, q)`.
- [CombinatorialInvolution.lean](Papers/arxiv_2606_11011/CombinatorialInvolution.lean): Weight-preserving, sign-reversing involution (`masterInvolution`) proving the bivariate master identity combinatorially.
- [FalseThetaFormula.lean](Papers/arxiv_2606_11011/FalseThetaFormula.lean): Proof of Theorem 1 (Conjecture 1) and Corollary 1 from the master identity and Rogers--Fine evaluation of $F(-1, q)$.
- [DirectHeineProof.lean](Papers/arxiv_2606_11011/DirectHeineProof.lean): Independent direct proof of Theorem 1 via Heine's third transformation, the $q$-binomial theorem, and the Rogers--Fine identity.
- [CoefficientFormulas.lean](Papers/arxiv_2606_11011/CoefficientFormulas.lean): Lemma 1 (`falseThetaBlockSeries_coeff_eq`), Theorem 2 (Conjecture 2 range `b2Signed_mem_range`), and Section 5 Corollaries 2–4 (`cor_ordinary_relation_*`, `cor_fixed_r_*`, `cor_b2Signed_exact`).
- [QuantumThetaShadow.lean](Papers/arxiv_2606_11011/QuantumThetaShadow.lean): Odd character $\psi \pmod 8$, Gauss sum, partial theta series $\vartheta_\psi$, unary weight-$3/2$ shadow $\Theta_\psi$, modularity on $\Gamma_\theta$, cusp decay bounds, and the $T \in \Gamma_1(16)$ shadow counterexample.
- [QuantumEichler.lean](Papers/arxiv_2606_11011/QuantumEichler.lean): Dilated series $\Theta(\tau) = \vartheta_\psi(2\tau)$, exact rational radial limits (`varthetaPsiRat`, `thetaRat`), vertical Abel convergence, non-holomorphic Eichler integral $\widehat{\Theta}_\psi$, obstruction cocycles $r_{\gamma,\psi}$ and $R_{\delta,\psi}$, and the lower-half-plane transformation law.
- [QuantumBoundaryLimits.lean](Papers/arxiv_2606_11011/QuantumBoundaryLimits.lean): Vertical Eichler ray representation of $\vartheta_\psi$ on $\mathbb{H}$, rational cusp decay, and upper-half-plane Stolz-cone convergence (`tendsto_varthetaPsi_cone_rat`).
- [QuantumCocycleRegularity.lean](Papers/arxiv_2606_11011/QuantumCocycleRegularity.lean): Holomorphy on $\mathbb{H}^-$, real-analyticity away from the singular cusp, continuity on the closed lower half-plane, $C^\infty$-smoothness on $\mathbb{R}$ for $r_{\gamma,\psi}$ and $R_{\delta,\psi}$, and lower-half-plane Stolz-cone convergence of `eichlerLower`.
- [QuantumModularity.lean](Papers/arxiv_2606_11011/QuantumModularity.lean): False theta bridge between $A(q)$, $F(-1, q)$, $\psi$, and $\Theta(\tau)$, boundary weight-$1/2$ quantum modularity on $\mathbb{Q}$ under $\Gamma_\theta$ and $\Gamma_\Theta$ (Theorem 3), and verified Section 6 discrepancy counterexamples.
- [QuantumAsymptotics.lean](Papers/arxiv_2606_11011/QuantumAsymptotics.lean): All-orders asymptotic coefficients (`varthetaPsiAsympCoeff`, `thetaAsympCoeff`), smoothness of the rational ray Eichler integral, and all-orders Stolz-cone asymptotic power series expansion of `eichlerLower` (`isBigO_eichlerLower_asymptotic_cone`).
- [QuantumUpperAsymptotics.lean](Papers/arxiv_2606_11011/QuantumUpperAsymptotics.lean): Stolz-cone convergence of iterated derivatives (`tendsto_iteratedDeriv_varthetaPsi_cone_rat`) and all-orders asymptotic power series expansions of $\vartheta_\psi$ and $\Theta$ in upper Stolz cones and along vertical rays (`isBigO_varthetaPsi_asymptotic_cone`, `isBigO_thetaUpper_asymptotic_cone`, `isBigO_varthetaPsi_asymptotic_vertical`, `isBigO_thetaUpper_asymptotic_vertical`).
- [QuantumStrongModularity.lean](Papers/arxiv_2606_11011/QuantumStrongModularity.lean): Truncated asymptotic series and cocycle Taylor polynomials (`varthetaPsiAsympPoly`, `thetaAsympPoly`, `rGammaPsiTaylorPoly`, `RDeltaPsiTaylorPoly`), closed-lower-half-plane Taylor expansions of $r_{\gamma,\psi}$ and $R_{\delta,\psi}$ (`isBigO_rGammaPsi_taylor`, `isBigO_RDeltaPsi_taylor`), and all-orders strong quantum modularity compatibility on $\Gamma_\theta$ and $\Gamma_\Theta$ (`strong_quantum_modularity_varthetaPsi_all_orders`, `strong_quantum_modularity_theta_all_orders`).
- [Formalization Notes](#formalization-notes): Verified mathematical discrepancies in `arXiv:2606.11011` with formal counterexamples and repairs.

## Source Correspondence

| Source Location (`arXiv:2606.11011`) | Mathematical Content | Formalized Declarations |
|---|---|---|
| Section 1 (Conjectures 1–2, Eqs. (1.1)–(1.3)) | Families $a_2(n), b_2(n), a_2''(n), b_2''(n)$, refinements $a_2(n; r), b_2(n; r)$, series $\mathcal{A}, \mathcal{B}$, character $\chi$ | `IsA2PartitionWith`, `IsB2PartitionWith`, `a2`, `b2`, `a2Signed`, `b2Signed`, `calA`, `calB`, `chi`, `calAEval_eq_tsum`, `calBEval_eq_tsum` |
| Sections 1–2 (Main Theorem, Eqs. (1.4)–(1.8), Remark 1, Eqs. (2.1)–(2.7)) | Main Theorem closed forms and master identity, $z = -1$ specialization, recurrence, Dixit--Goswami specialization remark | `mainTheorem_calA`, `mainTheorem_calB_reg`, `mainTheorem_calB`, `mainTheorem_master_analytic`, `mainTheorem_master_formal`, `mainTheorem_master_formal_inv`, `weighted_relation_*`, `remark_dixitGoswami_specialization`, `zshift1`, `zshift2`, `ziterate1`, `ziterate2` |
| Sections 3.1–3.2 (Eqs. (3.1)–(3.2)) | Bijective proofs of $(1 + q) z \mathcal{A}$ and $(1 + q) z \mathcal{B}$ | `bijection_zA_closed_rewrite`, `fPair_gf_eq_qF`, `zA_closed_rewrite_formal`, `bijection_zB_closed_rewrite`, `hPair_gf_eq`, `zB_closed_rewrite_formal` |
| Section 3.3 (Eq. (1.6)) | Sign-reversing involutive proof of the master identity | `SignedAugmented`, `masterInvolution`, `masterInvolution_involutive`, `masterInvolution_sign_reversing`, `masterInvolution_fixedPoints`, `master_coeff_relation_combinatorial`, `master_bivariate_formal_combinatorial` |
| Section 4.1 (Theorem 1, Corollary 1, Eqs. (4.1)–(4.3)) | Theorem 1 (Conjecture 1) via $F(-1, q)$ and Rogers--Fine, Corollary 1 parity rule | `calAEval_neg_one_eq_sub_seriesF`, `seriesF_neg_one_eq_alternating`, `seriesF_neg_one_eq_falseTheta`, `thm_main1_analytic`, `thm_main1_formal`, `thm_main1_formal_inv`, `cor_a2Signed_eq_beta`, `cor_a2Signed_even_interval`, `cor_a2Signed_odd_interval` |
| Section 4.2 (Eqs. (4.4)–(4.9)) | Direct proof of Theorem 1 via Heine's third transformation, $q$-binomial theorem, and Rogers--Fine | `directIk`, `direct_A_eq_sum_Ik`, `directIk_eq_phi21`, `directIk_heine`, `direct_A_eq_geom_swap`, `direct_inner_sum_qBinomial`, `direct_A_before_rogersFine`, `direct_A_after_rogersFine`, `direct_thm_main1_analytic`, `direct_thm_main1_formal` |
| Section 4.3 (Lemma 1, Theorem 2, Eqs. (1.9), (4.10)–(4.13)) | False theta block Lemma 1, Theorem 2 generating function for $B(q)$ and Conjecture 2 range $\{-1, 0, 1, 2\}$ | `falseThetaBlockSeries`, `blockPoly`, `falseThetaBlockSeries_coeff_eq`, `thm_main2_formal`, `thm_main2_formal_inv`, `thm_main2_analytic`, `rationalPartB`, `coeff_rationalPartB_eq_rho`, `b2Signed_mem_range` |
| Section 5 (Corollaries 2–4, Eqs. (1.10)–(1.14)) | Ordinary relation, $r = 0$ and $r \ge 1$ fixed-refinement relations, exact formula $b_2''(n) = \rho(n) + \mu_u(n)\chi(n - 1)$ | `cor_ordinary_relation_analytic`, `cor_ordinary_relation_formal`, `cor_ordinary_relation_coeff`, `cor_fixed_r_zero`, `cor_fixed_r_pos`, `cor_fixed_r_coeff`, `cor_b2Signed_exact` |
| Section 6 (Theorem 3, Eqs. (6.1)–(6.6)) | False theta bridge, shadow modularity, rational radial and Stolz-cone limits, all-orders asymptotic power series expansions, Eichler regularity and Taylor expansions, 0-th order and all-orders strong quantum modularity of $\Theta$ on $\Gamma_\Theta$, and Section 6 normalization/group repairs | `seriesF_neg_one_eq_tsum_psi`, `thetaUpper_eq_cexp_mul_seriesF`, `thetaUpper_eq_cexp_sub_calAEval`, `thetaShadowPsi_smul`, `tendsto_varthetaPsi_rat`, `tendsto_theta_rat`, `eichlerLower_sub_slash_eq_rGammaPsi`, `differentiableOn_RDeltaPsi_lowerHalfPlane`, `contDiff_RDeltaPsi`, `analyticOnNhd_RDeltaPsi`, `varthetaPsiRat_sub_slash_eq_rGammaPsi`, `halfSlashRat_varthetaPsiRat_two_mul`, `thetaRat_sub_slash_eq_RDeltaPsi`, `varthetaPsiAsympCoeff`, `thetaAsympCoeff`, `varthetaPsiAsympPoly`, `thetaAsympPoly`, `rGammaPsiTaylorPoly`, `RDeltaPsiTaylorPoly`, `isBigO_eichlerLower_asymptotic_cone`, `isBigO_varthetaPsi_asymptotic_cone`, `isBigO_thetaUpper_asymptotic_cone`, `isBigO_rGammaPsi_taylor`, `isBigO_RDeltaPsi_taylor`, `strong_quantum_modularity_varthetaPsi_all_orders`, `strong_quantum_modularity_theta_all_orders`, `thetaRat_sub_slash_ne_RDeltaPsiEightI`, `not_exists_multiplier_varthetaPsiRat_T` |

## Scope Notes

- All mathematical statements and proofs in the compiled source of `arXiv:2606.11011` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); commented-out LaTeX fragments and the non-mathematical competing-interests statement (Section 7) are excluded as outside the compiled mathematical body.
- In Theorem 3 (Section 6), both the 0-th order boundary quantum modularity identity on $\mathbb{Q}$ (`thetaRat_sub_slash_eq_RDeltaPsi`) and the all-orders asymptotic power series strong quantum modularity compatibility (`strong_quantum_modularity_theta_all_orders`, paired with `isBigO_thetaUpper_asymptotic_cone` and `isBigO_RDeltaPsi_taylor`) exclude the singular cusp locus $\delta^{-1}(i\infty)$ (where $\delta_{1,0}\alpha + \delta_{1,1} = 0$), matching the singularity excluded in the paper's real-analyticity statement on $\mathbb{R} \setminus \{\delta^{-1}(i\infty)\}$; see [Formalization Notes](#formalization-notes) for the prefactor and congruence-group adjustments.

## Formalization Notes

The following adjustments relative to the compiled preprint of George E. Andrews, Mohamed El
Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li, *Weighted partitions with interval
restrictions: exact formulas and a bivariate master identity* (`arXiv:2606.11011v1`) were needed
during formalization. For each item, a compiling genuine-carrier counterexample and the repaired
statement are formalized in `Papers/arxiv_2606_11011/`.

1. **Section 6 (Eqs. (6.3) and (6.5), `arXiv:2606.11011v1`) — $(8i)^{-1/2}$ vs. $(32i)^{-1/2}$
   normalization of the Eichler integral and obstruction cocycles**:
   Equation (6.3) defines the weight-$3/2$ unary theta shadow as the bilateral
   series $\Theta_\psi(z) = \sum_{r \in \mathbb{Z}} r\psi(r)e^{2\pi i z r^2/16}$, which equals
   twice the unilateral sum $\sum_{r \ge 1} r\psi(r)e^{2\pi i z r^2/16}$ because $r\psi(r)$ is
   even in $r$. The displayed formulas for $\widehat{\Theta}_\psi(\tau)$ and
   $r_{\gamma,\psi}(\tau)$ (Eq. (6.5)), however, retain the
   unilateral prefactor $(8i)^{-1/2}$ rather than $(32i)^{-1/2} = \frac{1}{2}(8i)^{-1/2}$. With
   the bilateral shadow $\Theta_\psi$, the $(8i)^{-1/2}$ cocycle equals
   $R_{\delta,\psi}^{(8i)} = 2\,R_{\delta,\psi}$, so the cocycle identity in Theorem 3 fails; in
   particular, for $\delta = \begin{pmatrix} 1 & 0 \\ 32 & 1 \end{pmatrix} \in \Gamma_\Theta$ and
   $\alpha = -1/16$ (with $32\alpha + 1 = -1 \neq 0$),
   $\Theta(-1/16) - (\Theta|_{1/2,\nu_\Theta}\delta)(-1/16) \neq R_{\delta,\psi}^{(8i)}(-1/16)$.
   - **Counterexample**: `Papers.arxiv_2606_11011.thetaRat_sub_slash_ne_RDeltaPsiEightI` in
     [QuantumModularity.lean](Papers/arxiv_2606_11011/QuantumModularity.lean).
   - **Repair**: Defining `eichlerRayIntegral`, `widehatThetaPsi`, `rGammaPsi`, and `RDeltaPsi`
     with prefactor $(32i)^{-1/2}$ makes both Eq. (6.4)
     (`varthetaPsiRat_sub_slash_eq_rGammaPsi`) and Theorem 3
     (`thetaRat_sub_slash_eq_RDeltaPsi`) hold identically.

2. **Section 6 (`arXiv:2606.11011v1`) — Congruence group
   $\Gamma_1(16)$ vs. $\Gamma_\theta$ for $\vartheta_\psi$**:
   Section 6 states that $\vartheta_\psi(z)$ is a strong quantum modular form of weight $1/2$ on
   $\mathbb{Q}$ with respect to $\Gamma_8 = \Gamma_1(16)$. However, the translation matrix
   $T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ belongs to $\Gamma_1(16)$, while neither the
   shadow $\Theta_\psi$ satisfies $\Theta_\psi(\tau + 1) = c\,\Theta_\psi(\tau)$ for any
   $c \in \mathbb{C}$, nor does the rational limit function satisfy
   $\vartheta_\psi(\alpha + 1) = c\,\vartheta_\psi(\alpha)$ across $\alpha \in \mathbb{Q}$ for any
   $c \in \mathbb{C}$.
   - **Counterexamples**: `Papers.arxiv_2606_11011.modular_T_mem_gamma1_sixteen` and
     `Papers.arxiv_2606_11011.not_exists_const_mul_thetaShadowPsi_add_one` in
     [QuantumThetaShadow.lean](Papers/arxiv_2606_11011/QuantumThetaShadow.lean);
     `Papers.arxiv_2606_11011.not_exists_multiplier_varthetaPsiRat_T` in
     [QuantumModularity.lean](Papers/arxiv_2606_11011/QuantumModularity.lean).
   - **Repair**: $\Theta_\psi$ and $\vartheta_\psi$ are modular / quantum modular with respect to
     the theta group $\Gamma_\theta = \langle T^2, S \rangle$
     (`thetaShadowPsi_smul`, `varthetaPsiRat_sub_slash_eq_rGammaPsi`), and conjugation by
     $D = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$ maps $\Gamma_\Theta =
     D^{-1}\Gamma_1(16)D \cap \mathrm{SL}_2(\mathbb{Z})$ into
     $\Gamma_1(16) \cap \Gamma^0(2) \le \Gamma_\theta$ (`conjByD_mem_gammaTheta`), so
     Theorem 3 (`thetaRat_sub_slash_eq_RDeltaPsi`) holds as
     stated on all of $\Gamma_\Theta$.
