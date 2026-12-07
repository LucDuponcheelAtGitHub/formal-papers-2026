# A Multiplicative-Noise Mechanism for Variability Amplification under Radiative Forcing in an Arctic Energy-Balance Model (`arXiv:2603.01617v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in *A Multiplicative-Noise Mechanism for Variability Amplification under Radiative Forcing in an Arctic Energy-Balance Model* (`arXiv:2603.01617v1`, `main8.tex`) by Gianmarco Del Sarto, Franco Flandoli, and Marta Lenzi.

## Source & Attribution

- **Title**: *A Multiplicative-Noise Mechanism for Variability Amplification under Radiative Forcing in an Arctic Energy-Balance Model*
- **Author(s)**: Gianmarco Del Sarto, Franco Flandoli, Marta Lenzi
- **Copyright**: Copyright © 2026 Gianmarco Del Sarto, Franco Flandoli, Marta Lenzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.01617 (`arXiv:2603.01617v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all mathematical definitions, lemmas, propositions, theorems, corollaries, global strong `L²` Itô SDE well-posedness (existence and pathwise uniqueness), and the analytical two-dimensional counterexample in Sections 1 and 2 of `arXiv:2603.01617v1` (`main8.tex:800-1968`), together with intended-domain joint `Nontrivial` Wiener-space witnesses for all main results.
- **Observational data section**: Section 3 (`main8.tex:1971-2049`) presents empirical summaries and plots of NOAA Optimum Interpolation Sea Surface Temperature (OI SST) V2 observational data (1982–2025) and contains no mathematical definitions, theorems, or proofs.

## Formalization Notes

None.

## Module Map & Source Correspondence

| Lean Module | Source (`main8.tex`) | Formalized Content |
| :--- | :--- | :--- |
| `Papers.arxiv_2603_01617` | Umbrella export | Re-exports all six modules under `namespace Papers.arxiv_2603_01617`. |
| `Papers.arxiv_2603_01617.ZeroDimEBM` | Section 1 (`main8.tex:800-1169`) | Budyko outgoing longwave radiation `ℛ_e(T)`, greenhouse-forced absorbed shortwave radiation `ℛ_a(T, Q, λ)`, Sellers continuous piecewise-linear co-albedo `β(T)` (Section 1.1) and local linearisation (Section 1.2), explicit fast–slow Ornstein–Uhlenbeck insolation process `X_t^τ` (Section 1.2), stochastic Fubini representation and `L²(P)` small-`τ` limit (Lemma 1.1), mean and second-moment ODEs for the linearised 0D anomaly SDE (Section 1.2–1.3), stationary variance formula (Proposition 1.3), strict positivity of `Var_∞'(λ)` in the ice-sensitive regime `T^{*,λ} ∈ (T_l, T_u)` (Proposition 1.4), plateau constancy (`T^{*,λ} < T_l` and `T^{*,λ} > T_u`), and an Arctic Sellers parameter witness (`exists_nontrivial_zeroDimStationaryVar_deriv_pos`). |
| `Papers.arxiv_2603_01617.ZeroDimSDE` | Section 1 (Linearised 0D anomaly SDE, Proposition 1.3, Proposition 1.4) | Global strong `L²` existence and pathwise uniqueness up to indistinguishability for the linearised 0D multiplicative-noise anomaly SDE (`zeroDimAnomalySolution`, `existsUnique_isZeroDimAnomalySolution`, general `σ₁ ∈ ℝ`), unconditional mean and second-moment evolution, stationary variance convergence coupled to `Var_∞'(λ) > 0` (`zeroDimStationaryVar_eq_lim_and_deriv_pos`), and a `Nontrivial` `SingleWienerSpace` witness with `σ₁ > 0` (`exists_nontrivial_zeroDimAnomaly_witness`). |
| `Papers.arxiv_2603_01617.EllipticAndGrid` | Section 2.2 (`main8.tex:1270-1384`) & Section 2.4 Step 1 (`main8.tex:1733-1751`) | Euclidean Laplacian `Δ` and strong interior positivity for `-Δ u + c u = f > 0` on bounded open sets (`elliptic_pos_of_neg_laplacian_add_mul_eq_pos`, `elliptic_sens_pos_of_coercive`), 2D rectangular interior grid `rectGridPoint` and row-major bijection `rectGridEquiv`, five-point discrete Dirichlet Laplacian `discreteDirichletLaplacian` (Section 2.2), symmetry, Z-matrix property, positive definiteness of `-A_Δ`, irreducibility of its off-diagonal nonnegative part, and spatial variance `Var_sp(Γ) = Tr(Γ)` (Definition 2.1) with Markov tail bound (`prob_sup_abs_ge_le_spatialVariance_div_of_diag_eq`, Remark 2.2). |
| `Papers.arxiv_2603_01617.MMatrixAndLyapunov` | Section 2.3 (`main8.tex:1386-1633`) | Nonsingular M-matrix characterization (Theorem 2.3), strict entrywise positivity of inverses of irreducible nonsingular M-matrices, Z-matrix and irreducibility preservation under Kronecker sums and diagonal perturbations, Kronecker and vectorisation identities (Section 2.3.1), zero-mean property and matrix covariance ODE for the semi-discrete anomaly SDE (Lemma 2.4), vectorised linear Lyapunov ODE (Lemma 2.5), M-matrix entrywise nonnegativity of `(-K)⁻¹`, exponential convergence `Γ_t → Γ_∞`, and a two-node non-diagonal witness (`exists_nontrivial_lyapunov_mmatrix_fin_two`). |
| `Papers.arxiv_2603_01617.MonotoneCovariance` | Section 2.3–2.4 (`main8.tex:1601-1968`) | Stationary covariance `Γ_∞ = mat((-K)⁻¹ F)` and entrywise nonnegativity (Corollary 2.6), elliptic PDE differentiation with respect to `λ` (`ellipticEquilibrium_hasDerivAt_pde`), strict entrywise positivity `(-K)⁻¹ > 0` on 2D rectangular grids, strict component-wise increase `∂_λ (Γ_∞^λ)_{ij} > 0` (Proposition 2.7), strict monotonicity of stationary spatial variance `Var_sp(Γ_∞^λ)` (Corollary 2.8), joint non-vacuity witness on the unit disk (`exists_nontrivial_monotone_covariance`), and the 2D additive-noise counterexample with negative off-diagonal noise correlation (Example 2.10, `main8.tex:1854-1968`, `exists_negCorr_spatialVariance_decreasing`). |
| `Papers.arxiv_2603_01617.SemiDiscreteSDE` | Section 2.2–2.4 (Semi-discrete anomaly SDE, Lemma 2.4, Lemma 2.5, Corollary 2.6, Proposition 2.7, Corollary 2.8, Example 2.10, `main8.tex:1854-1968`) | Global strong `L²` existence and pathwise uniqueness up to indistinguishability for the semi-discrete anomaly SDE on `ℝ^d` via Picard iteration (`semiDiscreteAnomalySolution`, `existsUnique_isSemiDiscreteAnomalySolution`), discharging all solution hypotheses for the spatial-variance tail bound, matrix and vectorised covariance ODEs, stationary covariance convergence, monotone covariance and spatial variance amplification, and the 2D negative-correlation counterexample, together with three concrete `Nontrivial` `MultiWienerSpace (Fin 2)` witnesses. |
