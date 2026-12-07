# Formalization of `arXiv:2602.20757v2` (Entropy Stable Schemes for GLM-CGL Plasma Flows)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Entropy stable numerical schemes for divergence diminishing Chew, Goldberger & Low equations for plasma flows*
- **Author(s)**: Chetan Singh, Harish Kumar, Deepak Bhoriya, Dinshaw S. Balsara
- **Copyright**: Copyright © 2026 Chetan Singh, Harish Kumar, Deepak Bhoriya, Dinshaw S. Balsara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.20757 (`arXiv:2602.20757v2`); arXiv physics.plasm-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the definitions, algebraic and differential identities, Kato hyperbolicity inequalities, Barth-scaled eigenstructure, second- and higher-order entropy-conservative and entropy-stable finite-difference fluxes, semi-discrete entropy stability (Theorem 4.1, `thm_ES_higher_order`), isotropic relaxation source analysis, explicit SSP-RK and L-stable ARK-IMEX time discretizations, and all Section 6 numerical test initial conditions (`Tests 6.1–6.10`) from `cas-sc-main.tex` (`arXiv:2602.20757v2`).

## Notes on Source Discrepancies & Section Details

- **Repaired Source Discrepancies**: Four mathematical discrepancies in `arXiv:2602.20757v2` are formally refuted on genuine carriers under standard Lean axioms and repaired across all downstream proofs (along with a historical v1 sign discrepancy in Section 5 that is already corrected in v2); see [Formalization Notes](#formalization-notes) (`erratum_lemma_ent_eq_glm_plus_sign_false`, `erratum_ent_flux_chain_false`, `ncMatY_row9_zero`, `erratum_scaledRevY_missing_half`, `erratum_scaledRevY_label_typo`, `erratum_scaledRev_missing_sgn_x`, `erratum_scaledRev_missing_sgn_y`, and `erratum_L737_plus_Cy_false`).
- **Fourth-Order Explicit Scheme (`O4esExp`, `cas-sc-main.tex:747`)**: `TimeIntegrators.lean` and `TimeDiscretization.lean` formalize classical 4-stage 4th-order `rk4Tableau` (`IsOrderFour`, matched to `RungeKuttaFour.rk4Step`) and explicitly prove the Gottlieb–Shu–Tadmor (2001) obstruction `not_rk4Tableau_shuOsher_ssp` (no 4-stage 4th-order explicit RK method admits nonnegative Shu–Osher SSP coefficients).
- **IMEX-ARK Stiffly Accurate Tableaus (`cas-sc-main.tex:750-759`)**:
  - `O2esImex` uses the 2-stage L-stable 2nd-order Pareschi–Russo (2005) `SSP2(2,2,2)` tableau (`ssp222ImexTableau`).
  - `O3esImex` uses the 4-stage L-stable 3rd-order Kennedy–Carpenter (2003) `ARK3(2)4L[2]SA` tableau parametrized algebraically over the exact L-stable cubic root `dirk3Nu` (`ark324L2saTableau`).
  - `O4esImex` uses the 6-stage L-stable 4th-order Kennedy–Carpenter (2003) `ARK4(3)6L[2]SA` tableau with exact rational coefficients (`ark436L2saTableau`, `IsIMEXOrderFour`).
- **Minor Section 6 Editorial Notes**: `cas-sc-main.tex` contains benign prose/formatting slips in Section 6 (e.g. `cas-sc-main.tex:830` `"might not have a non-zero"`, `cas-sc-main.tex:1133` extra `))`, `cas-sc-main.tex:1195` stray comma, and `tab:2` skipped label numbering); the simulation figures/tables in Section 6 are empirical outputs, while all mathematical initial conditions, cleaning speeds, CFL time steps, divergence norms, and exact steady-state/divergence-free verifications are formalized in `NumericalTests.lean`.

## Module Map

- [Papers/arxiv-2602.20757.lean](Papers/arxiv_2602_20757/) — Umbrella export module importing all 16 paper modules.
- [ModelDefs.lean](Papers/arxiv_2602_20757/ModelDefs.lean) — Conservative/primitive GLM-CGL states, EOS, entropy variables, Godunov potential, fluxes, non-conservative matrices, and eigenvalues (`Sections 2–3`, `Appendix A–B`).
- [KatoHyperbolicity.lean](Papers/arxiv_2602_20757/KatoHyperbolicity.lean) — Symmetrized CGL wave speeds and strict Kato Regime 1–3 hyperbolicity inequalities (`Section 3.3`, `Appendix A`).
- [EntropyAndSymmetrization.lean](Papers/arxiv_2602_20757/EntropyAndSymmetrization.lean) — Entropy potential, differential pairings, `Upsilon`/`Phi` identities, and `ncMatY` 10th-row fix (`Section 3`, `Appendix B`).
- [PrimConsMetric.lean](Papers/arxiv_2602_20757/PrimConsMetric.lean) — Explicit Jacobians `dUdW`, `dWdU`, and primitive/entropy symmetrization metrics (`Section 3`).
- [FluxDerivatives.lean](Papers/arxiv_2602_20757/FluxDerivatives.lean) — Fréchet derivatives of `fluxX`/`fluxY` and exact non-conservative Jacobian equivalence (`Section 3`).
- [EntropyBalance.lean](Papers/arxiv_2602_20757/EntropyBalance.lean) — Repaired entropy-flux chain rules, repaired Lemma 3.1, GLM-CGL entropy conservation, and `Erratum 2–3` counterexamples (`Section 3`).
- [Symmetrization.lean](Papers/arxiv_2602_20757/Symmetrization.lean) — Conservative symmetrization via `dUdV > 0` and symmetric flux Jacobians (`Section 3.3`).
- [PrimConsEigen.lean](Papers/arxiv_2602_20757/PrimConsEigen.lean) — Complete 10-wave primitive and conservative right eigensystems across all Kato regimes (`Section 3.3`, `Appendix C`).
- [BarthScaling.lean](Papers/arxiv_2602_20757/BarthScaling.lean) — Repaired Barth-scaled right eigenvectors and positive-definite factorizations (`Section 4.2`, `Appendix C`).
- [BarthScalingErrata.lean](Papers/arxiv_2602_20757/BarthScalingErrata.lean) — Standard-Lean-axiom refutations of the four Appendix C.2 printed matrix defects (`Appendix C.2`).
- [ECFluxes.lean](Papers/arxiv_2602_20757/ECFluxes.lean) — Second- and `2p`-th order LeFloch–Mercier–Rohde entropy-conservative fluxes, central differences, and semi-discrete entropy conservation (`Section 4.1`, `Appendix D`).
- [RusanovAndReconstruction.lean](Papers/arxiv_2602_20757/RusanovAndReconstruction.lean) — Rusanov diffusion operators and MinMod (`k = 2`) / ENO (`k = 1, 3, 4`) sign-preserving dissipation inequalities (`Section 4.2`, backed by `PaperLib.NumericalAnalysis.FiniteVolume.ENOSignPreserving`).
- [SchemesAndStability.lean](Papers/arxiv_2602_20757/SchemesAndStability.lean) — Higher-order entropy-stable fluxes, Theorem 4.1 (`thm_ES_higher_order`), isotropic relaxation source `isoSource`, and Section 5 `L737` `+ C_y` refutation (`Sections 4.3, 5`).
- [TimeIntegrators.lean](Papers/arxiv_2602_20757/TimeIntegrators.lean) — Classical/IMEX order-4 conditions, `heunTableau`, `shuOsherRK3Tableau`, `rk4Tableau`, `ssp222ImexTableau`, `ark324L2saTableau`, and `ark436L2saTableau` (`Section 5`).
- [TimeDiscretization.lean](Papers/arxiv_2602_20757/TimeDiscretization.lean) — Grid-level explicit SSP-RK (`o2esExpStep`, `o3esExpStep`, `o4esExpStep`) and L-stable DIRK-IMEX (`o2esImexStep`, `o3esImexStep`, `o4esImexStep`) schemes with closed-form stiff relaxation solver (`Section 5`).
- [NumericalTests.lean](Papers/arxiv_2602_20757/NumericalTests.lean) — Divergence-cleaning speed, CFL step, discrete `L_1`/`L_2` divergence norms, and all `Tests 6.1–6.10` configurations (`Section 6`).

## Formalization Notes

This note records mathematical discrepancies found in the compiled LaTeX source `cas-sc-main.tex` (`arXiv:2602.20757v2`) during Lean 4 formalization (along with a historical v1 sign discrepancy in Section 5), together with standard-Lean-axiom refutations and repaired statements in `Papers.arxiv_2602_20757`. All repairs preserve every downstream theorem in the paper.

1. **Lemma 3.1 divergence-term sign (`cas-sc-main.tex:354, 378, 383`, Lemma 3.1, Eq. (7))**
   - *Discrepancy*: The printed identity writes $+2\rho (\mathbf{v}\cdot\mathbf{B})/p_\perp (\nabla\cdot\mathbf{B}) = 0$ on the left-hand side of the entropy balance for the conservative GLM-CGL system (Eq. (6), `cas-sc-main.tex:354`), repeated in `cas-sc-main.tex:378` and `cas-sc-main.tex:383`. Since the Godunov-symmetrized GLM-CGL system (Eq. (24), `cas-sc-main.tex:557`) adds $+\Phi'(\mathbf{V})^\top (\nabla\cdot\mathbf{B})$ to the left-hand side (equivalently $-\Phi'(\mathbf{V})^\top (\nabla\cdot\mathbf{B})$ on the right-hand side), where $\Phi(\mathbf{U}) = +2\rho(\mathbf{v}\cdot\mathbf{B})/p_\perp$, the conservative system (Eq. (6)) carries $-\Phi(\mathbf{U})(\nabla\cdot\mathbf{B}) = -\frac{2\rho(\mathbf{v}\cdot\mathbf{B})}{p_\perp}(\nabla\cdot\mathbf{B})$ on the left-hand side when $\mathbf{v}\cdot\mathbf{B} \neq 0$.
   - *Formal refutation & repair*: `Papers.arxiv_2602_20757.erratum_lemma_ent_eq_glm_plus_sign_false` constructs an explicit smooth, Kato Regime 3 solution (`erratumSol`) of Eq. (6) on which the printed `+` equation fails; `lemma_ent_eq_glm_repaired` and `satisfiesGlmCglMhd_entropy_balance` prove the repaired `-` identity.

2. **Entropy-flux chain rule missing Godunov term (`cas-sc-main.tex:472`, Eq. (14))**
   - *Discrepancy*: The printed differential identity $\mathbf{q}_d'(\mathbf{U}) = \mathbf{V}^\top \mathbf{f}_d'(\mathbf{U})$ omits the $+\Phi(\mathbf{U})\mathbf{e}_{6+d}^\top$ contribution whenever $\mathbf{v}\cdot\mathbf{B} \neq 0$ (with $\Phi(\mathbf{U}) = +2\rho(\mathbf{v}\cdot\mathbf{B})/p_\perp$).
   - *Formal refutation & repair*: `Papers.arxiv_2602_20757.erratum_ent_flux_chain_false` proves that `q_x'(U) ≠ V^T f_x'(U)` on a positive admissible state with `v · B ≠ 0`; `hasFDerivAt_entropyFluxX_repaired` and `hasFDerivAt_entropyFluxY_repaired` establish the exact identity `q_d'(U) = V^T f_d'(U) + Φ(U) e_{6+d}^T`.

3. **Appendix B `C_y(U)` matrix dimension (`cas-sc-main.tex:1374-1385`, Appendix B)**
   - *Discrepancy*: The displayed matrix $\mathbf{C}_y(\mathbf{U})$ prints 9 rows instead of 10, omitting its 10th zero row (the $\Psi$ equation has no non-conservative $\mathbf{C}_y \partial_y\mathbf{U}$ contribution, matching $\mathbf{C}_x(\mathbf{U})$ at `cas-sc-main.tex:1361-1372`).
   - *Formalization*: `ncMatY` restores the 10th row as zero, verified by `Papers.arxiv_2602_20757.ncMatY_row9_zero`, `entropyVar_vecMul_ncMatY`, and `primJacY_sub_ncMatY_prim_eq`.

4. **Appendix C.2 `y`-direction scaled primitive eigenvector matrix (`cas-sc-main.tex:1728-1852`)**
   - *Missing `1/2` factor (`cas-sc-main.tex:1801-1813`)*: The printed vectors $\tilde{R}_{\mathbf{w}, v_y \pm c_h}^y$ omit the leading `1/2` factor required for $\tilde{R}^y (\tilde{R}^y)^\top = \mathbf{P}_{\mathbf{w}}$ (`Papers.arxiv_2602_20757.erratum_scaledRevY_missing_half`).
   - *Duplicated fast-wave label (`cas-sc-main.tex:1839-1851`)*: Columns corresponding to slow waves $\tilde{R}_{\mathbf{w}, v_y \pm c_s}^y$ are printed with the subscript $v_y \pm c_f$ (`Papers.arxiv_2602_20757.erratum_scaledRevY_label_typo`).
   - *Missing $\mathrm{sgn}(B_d)$ factors (`cas-sc-main.tex:1728-1764` and `cas-sc-main.tex:1815-1851`)*: Both $\tilde{R}_{\mathbf{w}}^x$ and $\tilde{R}_{\mathbf{w}}^y$ omit the $\mathrm{sgn}(B_d)$ factors multiplying the transverse fast/slow magnetic and velocity entries (in the Alfvén columns and/or fast/slow couplings when $B_d < 0$), causing the printed matrices to fail both the eigenvector relation and Barth's scaling factorization when $B_d < 0$ (`Papers.arxiv_2602_20757.erratum_scaledRev_missing_sgn_x`, `Papers.arxiv_2602_20757.erratum_scaledRev_missing_sgn_y`). The repaired matrices `scaledPrimRightEigX`/`Y` and `scaledConsRightEigX`/`Y` satisfy Barth's identity and full eigendecomposition across all Kato regimes (`scaledConsRightEigX_barths_id`, `scaledConsRightEigY_barths_id`, `scaledConsRightEigX_col_eig`, `scaledConsRightEigY_col_eig`).

5. **Section 5 semi-discrete spatial operator `+ C_y` sign (`cas-sc-main.tex:737`, Eq. (36))**
   - *Historical v1 discrepancy (fixed in v2)*: `arXiv:2602.20757v1` printed `-\mathbf{C}_x(\mathbf{U}_{i,j})(\partial_x \mathbf{U})_{i,j} + \mathbf{C}_y(\mathbf{U}_{i,j})(\partial_y \mathbf{U})_{i,j}` in the definition of $\mathcal{L}_{i,j}(\mathbf{U}(t))$ (yielding $+\mathbf{C}_y \partial_y\mathbf{U}$ instead of $-\mathbf{C}_y \partial_y\mathbf{U}$ as required by Eq. (25) at `cas-sc-main.tex:597`). The staged `arXiv:2602.20757v2` manuscript already corrects this to $-\mathbf{C}_x(\mathbf{U}_{i,j})(\partial_x \mathbf{U})_{i,j} - \mathbf{C}_y(\mathbf{U}_{i,j})(\partial_y \mathbf{U})_{i,j}$.
   - *Formal refutation & consistency*: `Papers.arxiv_2602_20757.erratum_L737_plus_Cy_false` formalizes the refutation of the v1 $+\mathbf{C}_y$ sign against Eq. (25) on an explicit divergence-free, positive, Kato-admissible grid state; `semiDiscreteRhs` uses the consistent $-\mathbf{C}_y$ sign throughout Section 4.3 and Section 5.
