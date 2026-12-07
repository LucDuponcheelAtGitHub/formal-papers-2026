# Maslov Indicies In Symplectic Geometry Revisited (`arXiv:2609.03061v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Maslov Indicies In Symplectic Geometry Revisited*
- **Author(s)**: Sylvain E. Cappell, Edward Y. Miller
- **Copyright**: Copyright © 2026 Sylvain E. Cappell, Edward Y. Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.03061 (`arXiv:2609.03061v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the compiled LaTeX source (`Maslov-Indicies-in-Symplectic-Geometry-Revisited-B.tex`, Sections 1–9 including Subsection 9.1) inside `namespace Papers.arxiv_2609_03061`, imported via [`Papers/arxiv_2609_03061.lean`](Papers/arxiv_2609_03061/). Seven statement discrepancies identified during formalization (together with minor inline typos) are documented in [Formalization Notes](#formalization-notes), accompanied by compiling Lean counterexamples on genuine symplectic/unitary carriers and repaired theorems establishing the sharp hypotheses and corrections.

## Canonical Shared Carriers

Statements are formulated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types:

* Symplectic group & sign convention: `Matrix.symplecticGroup (Fin n) ℝ` (`Mathlib.LinearAlgebra.SymplecticGroup`), where the source paper's `J_n = [[0, I_n], [-I_n, 0]]` equals `-Matrix.J` (`symplecticJ`). Since `Mᵀ J_n M = J_n ↔ Mᵀ (-J_n) M = -J_n`, the group coincides with `Matrix.symplecticGroup n ℝ`.
* Unitary group, inclusion, and Lagrangian subspaces: `Matrix.unitaryGroup`, `Matrix.realify` (`unitaryInclusion`), `TauCeti.SymplecticForm.IsLagrangian`, `TauCeti.realSubspace`, `Matrix.UnitaryGroup.souriau`, and `Matrix.UnitaryGroup.maslovIndex`.
* Circle degree, spectral perturbation, manifolds, and ODEs: `Circle`, `Circle.exp`, `Circle.degree`, `TauCeti.unitaryTorusHom`, `TauCeti.Lie.symplecticGroupChartedSpace`, `Unitary.instChartedSpace`, `TauCeti.dysonSeriesLeft`, `PaperLib.Analysis.Spectral.RieszPerturbation`, `PaperLib.Analysis.Matrix.HermitianSpectralCount`, `PaperLib.KnotTheory.TristramLevine.Nullity`, and `PaperLib.Analysis.ODE.PiecewiseGluing`.

## Section-to-Module Map

| Source section / statement | Lean module | Main declarations |
| :--- | :--- | :--- |
| Sec 1, 2, 5 (Lemma 1.1, Theorem 5.1) | [`Defs.lean`](Papers/arxiv_2609_03061/Defs.lean) | `symplecticJ`, `unitaryInclusion`, `refLagrangian`, `lagrangianSouriau`, `gramBlock`, `unitaryRetract`, `symplecticAct_unitaryInclusion_unitaryRetract`, `iwasawa_decomposition`, `iwasawaDeform` |
| Sec 2, 6, 7 (`N(f)`, pullback integrals) | [`CircleCrossing.lean`](Papers/arxiv_2609_03061/CircleCrossing.lean) | `IsPiecewiseSmoothOn`, `circlePullbackIntegral`, `circlePullbackIntegral_rectangle_eq_zero`, `circleCanonicalAngle`, `circleCrossingNumber`, `circleCrossingNumber_eq_integral_add_endpoint`, `torusCrossingNumber_eq_prod_integral_add_endpoint` |
| Sec 1, 3, 7 (Theorem 1.2, Theorem 3.1, Theorem 1.3, crossing form) | [`CLMMaslov.lean`](Papers/arxiv_2609_03061/CLMMaslov.lean) | `clmMaslovIndex`, `clmMaslovIndex_eq_unitaryGroup_maslovIndex_add`, `clmMaslovIndex_symplectic_eq_unitaryRetract`, `etaOperatorD`, `etaOperatorDSharp`, `clmMaslovIndex_eq_integral_add_eta`, `clmMaslovIndex_pair_eq_integral_add_relEndpoint`, `clmMaslovIndex_refLagrangian_eq_souriau_formula`, `clmMaslovIndex_refLagrangian_eq_sqEigen_formula`, `clmMaslovIndex_eq_sum_souriau_crossing`, `thmMain_uncoupled_endpoint_counterexample`, `thmMain_nonsymmetric_frame_counterexample` |
| Sec 2 (first-kind eigenvalues, `\rho`) | [`FirstKindEigenvalues.lean`](Papers/arxiv_2609_03061/FirstKindEigenvalues.lean) | `symplecticSesquilinear`, `gelfandLidskiiForm`, `firstKindMult`, `firstKindEigenvalues`, `salamonZehnderRho`, `salamonZehnderRho_unitaryInclusion`, `salamonZehnderRho_symplecticDiamond` |
| Sec 4, 6 (Lemma 4.1, `\rho` continuity, `X` loop degree, `\mathrm{SL}(2, \mathbb{R})` loop) | [`FirstKindContinuity.lean`](Papers/arxiv_2609_03061/FirstKindContinuity.lean) | `continuous_salamonZehnderRho`, `symplecticNoPlusMinusOne`, `rhoSqLiftOnX`, `degree_rho_eq_zero_of_loop_in_X`, `not_simplyConnected_component_symplecticNoPlusMinusOne_fin_one` |
| Sec 1, 4, 7 (Theorem 1.4, strong invariance, crossing form) | [`HZMaslov.lean`](Papers/arxiv_2609_03061/HZMaslov.lean) | `HZLoopExtension`, `exists_hzLoopExtension`, `hzMaslovIndex`, `hzMaslovIndex_eq_integral_add_endpoint`, `hzMaslovIndex_eq_integral_add_endpoint_of_norm_one`, `hzMaslovIndex_conj`, `hzMaslovIndex_eq_sum_circleCrossingNumber`, `thmHZ_unnormalized_count_counterexample` |
| Sec 6 (CZ normal-form blocks) | [`ConleyZehnderBlocks.lean`](Papers/arxiv_2609_03061/ConleyZehnderBlocks.lean) | `rotMat2`, `planarRot`, `czHyperbolicBlock`, `czEllipticBlock`, `czLoxodromicBlock`, `symplecticReindex`, `symplecticBlockSum`, `IsCZStandardBlockSum`, `charpoly_unitaryRetract_czEllipticBlock`, `charpoly_roots_unitaryRetract_czLoxodromicBlock` |
| Sec 6 (distinct-eigenvalue conjugation) | [`ConleyZehnderNormalForm.lean`](Papers/arxiv_2609_03061/ConleyZehnderNormalForm.lean) | `exists_symplectic_conj_isCZStandardBlockSum`, `exists_smooth_path_symplecticGroup`, `exists_smooth_path_conj_isCZStandardBlockSum` |
| Sec 1, 6 (Theorem 1.5, Theorem 6.1, divergence example) | [`Comparison.lean`](Papers/arxiv_2609_03061/Comparison.lean) | `hzMaslovIndex_sub_clmMaslovIndex_eq`, `hzMaslovIndex_eq_clmMaslovIndex_of_isSymm`, `hzMaslovIndex_sub_clmMaslovIndex_of_isSymm`, `thmsame_nonsymmetric_counterexample`, `thmgen1_nonsymmetric_counterexample`, `section6DivergencePath`, `section6_divergence_example` |
| Sec 6 (CZ block counts & Iwasawa eval) | [`ConleyZehnderBlockEval.lean`](Papers/arxiv_2609_03061/ConleyZehnderBlockEval.lean) | `loxodromicBlockCount`, `iwasawaDeform_symplecticBlockSum`, `hzMaslovIndex_iwasawaDeform_of_isCZStandardBlockSum`, `endpointCorrection_diff_of_isCZStandardBlockSum` |
| Sec 6 (Theorem 6.2, Theorem 6.3, counterexamples) | [`ConleyZehnderComparison.lean`](Papers/arxiv_2609_03061/ConleyZehnderComparison.lean) | `clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform`, `clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform_of_isSymm`, `exists_smooth_path_thmlast`, `hzMaslovIndex_sub_clmMaslovIndex_eq_conj_czBlock`, `exists_smooth_paths_thmgen2`, `thmlast_sign_counterexample`, `thmgen2_sign_counterexample`, `thmlast_loxodromic_counterexample`, `thmgen2_loxodromic_counterexample` |
| Sec 8 (Theorem 8.1, polar coordinates & smoothness) | [`GelfandLidskii.lean`](Papers/arxiv_2609_03061/GelfandLidskii.lean) | `glPolarPos`, `glPolarOrth`, `glPolarRetract`, `glPolarLog`, `glPolarHomeomorph`, `contDiffOn_glPolarCoords`, `contDiff_glPolarInvCoords`, `contDiff_glPolarHomeomorph_iff`, `not_injective_symplectic_to_wrong_symm_dim_fin_one` |
| Sec 8 (Theorem 8.1, manifold diffeomorphism) | [`GelfandLidskiiManifold.lean`](Papers/arxiv_2609_03061/GelfandLidskiiManifold.lean) | `contMDiff_glPolarHomeomorph`, `contMDiff_glPolarHomeomorph_symm`, `glPolarDiffeomorph` |
| Sec 9, 9.1 (Theorem 9.1, Theorem 9.2, Theorem 9.3, Theorem 9.4, Lemma 9.5) | [`GelfandLidskiiTrace.lean`](Papers/arxiv_2609_03061/GelfandLidskiiTrace.lean) | `glHamiltonian_properties`, `existsUnique_symplectic_ode`, `trace_neg_glHamiltonian_eq_sum_eigenvalues`, `trace_symplecticJ_mul_deriv_mul`, `trace_symplecticJ_deriv_unitaryInclusion_conj_diagonal`, `trace_symplecticJ_deriv_eq_glPolar_add_integral`, `trace_symplecticJ_deriv_eq_glPolar_of_isUnit`, `glPolarLog_not_isUnit_counterexample`, `trace_symplecticJ_deriv_eq_unitaryRetract_sub_trace` |

## Verification

Build the umbrella module and audit its axioms from the repository root:

```bash
lake build
lake exe axioms --module Papers.arxiv_2609_03061
```

## Formalization Notes

This section records mathematical statement discrepancies identified while formalizing Sylvain E. Cappell and Edward Y. Miller, *Maslov Indicies In Symplectic Geometry Revisited* (`arXiv:2609.03061v1`, compiled source `Maslov-Indicies-in-Symplectic-Geometry-Revisited-B.tex`). Each item cites the exact compiled location, summarizes the discrepancy, references a compiling Lean counterexample on genuine symplectic/unitary carriers satisfying the source assumptions, and identifies the repaired Lean theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Two-path coupling and frame symmetry in Theorem 1.3 (`Sec 1`, lines 206–247; `Sec 3`, lines 606–661)

* **Source statement**: Theorem 1.3 expresses `\mu_{\mathrm{CLM}}(t \mapsto (M_1(t)\cdot L_0, M_2(t)\cdot L_0))` as the difference between the individual endpoint corrections for `G[M_2]` and `G[M_1]`, using either the squared eigenvalues of `G[M_k]` or the eigenvalues of `G[M_k] G[M_k]^T`.
* **Discrepancy**:
  1. **Uncoupled endpoint subtraction**: Because `clmMaslovIndex` depends on the relative Souriau matrix `souriau (G[M_1]⁻¹ * G[M_2])` rather than `souriau (G[M_1])` and `souriau (G[M_2])` separately, subtracting the individual `M_2` and `M_1` endpoint corrections fails in general even when `L_1(t) ∩ L_2(t) = {0}` everywhere (note that the individual `det²` pullback integrals *do* decouple).
  2. **Frame symmetry for squared eigenvalues**: Even for a single-path pair `(L_0, M(t)\cdot L_0)`, the eigenvalues of `G[M]\,G[M]^T` coincide with the squared eigenvalues of `G[M]` when `G[M]` is complex symmetric (`G[M]^T = G[M]`, or when `n = 1`), whereas for non-symmetric `G[M] ∈ U(2)` (e.g. a real rotation `R(\theta) ∈ SO(2) ⊂ U(2)`), `G[M]\,G[M]^T = I_2` while `G[M]^2` has eigenvalues `e^{\pm 2i\theta}`. The same applies to the Section 3 `eta(D)` eigenvalue formula (`lines 631–639`, where `etaOperatorD` matches `etaOperatorDSharp` under `A^T = A` via `etaOperatorD_eq_etaOperatorDSharp_of_isSymm`) and the Section 7 squared-eigenvalue crossing formula (`lines 1397–1399`).
* **Lean counterexamples** ([`CLMMaslov.lean`](Papers/arxiv_2609_03061/CLMMaslov.lean)):
  * `thmMain_uncoupled_endpoint_counterexample` (`Fin 1`, `M_1(t) = K(e^{i\pi/4})`, `M_2(t) = K(e^{it\pi/8})` on `[0, 1]`): `L_1(t) ∩ L_2(t) = \bot` and `\mu_{\mathrm{CLM}} = 0`, while the uncoupled subtraction evaluates to `1`.
  * `thmMain_nonsymmetric_frame_counterexample` (`Fin 2`, `M(t) = K(R(t\pi/3))` on `[0, 1]`): `M(t) \cdot L_0 = L_0` and `\mu_{\mathrm{CLM}} = 0`, while both the unguarded squared-eigenvalue endpoint formula and the sum of squared-eigenvalue crossing numbers evaluate to `1`.
* **Repaired Lean theorems** ([`CLMMaslov.lean`](Papers/arxiv_2609_03061/CLMMaslov.lean)): `clmMaslovIndex_pair_eq_integral_add_relEndpoint` (relative endpoint `souriau (G[M_1]⁻¹ * G[M_2])`), `clmMaslovIndex_refLagrangian_eq_souriau_formula` (unconditional single-path Souriau eigenvalues), `clmMaslovIndex_refLagrangian_eq_sqEigen_formula` (assuming `G[M(a)]^T = G[M(a)]`, `G[M(b)]^T = G[M(b)]`), `clmMaslovIndex_refLagrangian_eq_sqEigen_formula_of_subsingleton`, `clmMaslovIndex_eq_sum_souriau_crossing`, and `clmMaslovIndex_eq_sum_sq_crossing_of_isSymm`.

---

### 2. Normalization in `h#(t)` for Theorem 1.4 (`Sec 1`, lines 259–279)

* **Source statement**: Theorem 1.4 defines `h#(t)` as the number of first-kind eigenvalues `\lambda#_j(M(t))` with `\lambda#_j(M(t))^2 = +1` (line 270).
* **Discrepancy**: As confirmed by the Section 4 proof (lines 903–908) and the Section 7 convention (line 1370), the endpoint integer count `h#(t)` counts *normalized* first-kind eigenvalues satisfying `(\lambda#_j(M(t)) / |\lambda#_j(M(t))|)^2 = +1` (equivalently `\theta#_j(t) = 0`), not unnormalized `\lambda#_j(M(t))^2 = +1`. For real positive hyperbolic eigenvalues `\lambda#_1 > 1` or `0 < \lambda#_1 < 1`, the normalized square is `(+1)^2 = +1` even though `\lambda#_1^2 \neq 1`.
* **Lean counterexample** ([`HZMaslov.lean`](Papers/arxiv_2609_03061/HZMaslov.lean)): `thmHZ_unnormalized_count_counterexample` (`Fin 1`, `M(t) = \mathrm{diag}(1+t^2, (1+t^2)⁻¹)` on `[0, 1]`): `\mu_{\mathrm{HZ}} = 0`, `\int \rho^2 = 0`, and `\theta#_1 = 0`, whereas the unnormalized count gives `1 - 0 = 1`.
* **Repaired Lean theorems** ([`HZMaslov.lean`](Papers/arxiv_2609_03061/HZMaslov.lean)): `hzMaslovIndex_eq_integral_add_endpoint` (using normalized `hzNormSqOneCount`) and `hzMaslovIndex_eq_integral_add_endpoint_of_norm_one` (matching the unnormalized count whenever endpoint first-kind eigenvalues have modulus `1`).

---

### 3. Non-simply-connected hyperbolic component of `X = Sp(2n, ℝ) \ (Sp_1 ∪ Sp_{-1})` in Lemma 4.1 (`Sec 4`, lines 821–830)

* **Source statement**: Section 4 (Lemma 4.1) cites the lemma that each connected component of `X = Sp(2n, ℝ) \ (Sp_1(2n, ℝ) \cup Sp_{-1}(2n, ℝ))` is simply connected (lines 827–829), and uses this (lines 851–854) to conclude that `\rho^2` has zero integral around loops in `X`.
* **Discrepancy**: Already for `n = 1` (`Sp(2, ℝ) = SL(2, ℝ)`), the positive hyperbolic component `{M ∈ X \mid \mathrm{tr}(M) > 2}` is homeomorphic to `S^1 \times \mathbb{R}_{>0} \times \mathbb{R}` rather than simply connected. The zero-integral conclusion for `\rho` and `\rho^2` along any loop in `X` nevertheless holds unconditionally, because `\rho^2` admits an explicit single-valued continuous lift `rhoSqLiftOnX : Sp(2n, ℝ) → ℝ` on all of `X`.
* **Lean counterexample** ([`FirstKindContinuity.lean`](Papers/arxiv_2609_03061/FirstKindContinuity.lean)): `not_simplyConnected_component_symplecticNoPlusMinusOne_fin_one` exhibits the non-contractible loop `t \mapsto R(\pi t)\,\mathrm{diag}(2, 2⁻¹)\,R(-\pi t)` inside `symplecticNoPlusMinusOne (Fin 1)` (detected by a degree-`1` circle invariant on `{M ∈ X \mid 2 < \mathrm{tr}(M)}`).
* **Unconditional Lean replacement** ([`FirstKindContinuity.lean`](Papers/arxiv_2609_03061/FirstKindContinuity.lean)): `exp_rhoSqLiftOnX`, `continuousOn_rhoSqLiftOnX`, `circlePullbackIntegral_rho_sq_eq_of_path_in_X`, `degree_rho_sq_eq_zero_of_loop_in_X`, and `degree_rho_eq_zero_of_loop_in_X`.

---

### 4. Symmetry of endpoint unitary frames in Theorem 1.5 and Theorem 6.1 (`Sec 1`, lines 291–297; `Sec 6`, lines 1086–1121)

* **Source statement**: Theorem 1.5 asserts `\mu_{\mathrm{HZ}}(M) = \mu_{\mathrm{CLM}}(L_0, M \cdot L_0)` whenever `M(a) = K(A)` and `M(b) = K(B)` for arbitrary `A, B ∈ U(n)` (`lines 291–297`), and Theorem 6.1 asserts `\mu_{\mathrm{HZ}}(M) - \mu_{\mathrm{CLM}}(L_0, M \cdot L_0) = \mu_{\mathrm{HZ}}(u \mapsto H(M(a), u)) - \mu_{\mathrm{HZ}}(u \mapsto H(M(b), u))` for every `M : [a, b] \to Sp(2n, ℝ)` (`lines 1110–1118`).
* **Discrepancy**: For `n \ge 2`, the equality `\rho(K(G))^2 = \det(G)^2` makes the integral parts match (`hzMaslovIndex_eq_hzMaslovIndex_unitaryRetract_of_mem_range`), while the spectral endpoint corrections differ unless `G[M(a)]` and `G[M(b)]` (or `A, B`) are complex symmetric (`A^T = A`): for non-symmetric `A ∈ U(n)`, `hzEndpointCorrection (K(A))` uses the eigenvalues of `A` whereas `clmEndpointCorrection A` uses the eigenvalues of `souriau A = A A^T`.
* **Lean counterexamples** ([`Comparison.lean`](Papers/arxiv_2609_03061/Comparison.lean)):
  * `thmsame_nonsymmetric_counterexample` (`Fin 2`, `M(t) = K(R(t\pi/3))` on `[0, 1]`): `M(0) = K(I_2)`, `M(1) = K(R(\pi/3))`, yet `\mu_{\mathrm{HZ}}(M) = 1` while `\mu_{\mathrm{CLM}}(L_0, M \cdot L_0) = 0`.
  * `thmgen1_nonsymmetric_counterexample`: the same path has `\mu_{\mathrm{HZ}}(M) - \mu_{\mathrm{CLM}}(L_0, M \cdot L_0) = 1`, while `\mu_{\mathrm{HZ}}(H(M(0), \cdot)) - \mu_{\mathrm{HZ}}(H(M(1), \cdot)) = 0`.
* **Repaired Lean theorems** ([`Comparison.lean`](Papers/arxiv_2609_03061/Comparison.lean)): `hzMaslovIndex_sub_clmMaslovIndex_eq` (exact unconditional difference), `hzMaslovIndex_eq_clmMaslovIndex_of_isSymm`, `hzMaslovIndex_eq_clmMaslovIndex_of_subsingleton`, `hzMaslovIndex_eq_hzMaslovIndex_unitaryRetract_of_mem_range`, `hzMaslovIndex_sub_clmMaslovIndex_of_isSymm`, and `hzMaslovIndex_sub_clmMaslovIndex_of_subsingleton`.

---

### 5. Sign reversal and loxodromic Type 3 contribution in Theorem 6.2 and Theorem 6.3 (`Sec 6`, lines 1140–1252)

* **Source statement**: Section 6 lists three Conley–Zehnder normal-form blocks `M[1]`, `M[2]`, `M[3]`, states Theorem 6.2 as `\mu_{\mathrm{CLM}}(t \mapsto (L_0, (P(t) M P(t)⁻¹)\cdot L_0)) = +\mu_{\mathrm{HZ}}(u \mapsto H(M, u))` (`lines 1198–1223`), and derives Theorem 6.3 as `\mu_{\mathrm{HZ}}(M) - \mu_{\mathrm{CLM}}(L_0, M\cdot L_0) = \mu_{\mathrm{CLM}}(X\cdot M(a)\cdot X⁻¹) - \mu_{\mathrm{CLM}}(Y\cdot M(b)\cdot Y⁻¹)` (`lines 1230–1252`).
* **Discrepancy**:
  1. **Sign reversal**: Around the boundary of `[0, 1] \times [0, 1]` in the rectangle homotopy `W(t, u) = H(P(t) M P(t)⁻¹, u)`, the `t = 0` vertical edge runs in the positive `+u` direction while the `u = 1` top edge runs in the `+t` direction, so Stokes's/rectangle cancellation makes their contributions **sum** to zero rather than equal each other: even for `n = 1` (and whenever `G[M]` is symmetric without Type 3 blocks), `\mu_{\mathrm{CLM}}(P M P⁻¹ \cdot L_0) = -\mu_{\mathrm{HZ}}(H(M, \cdot))`, flipping the right-hand side of Theorem 6.3 to `\mu_{\mathrm{CLM}}(Y \cdot M(b) \cdot Y⁻¹) - \mu_{\mathrm{CLM}}(X \cdot M(a) \cdot X⁻¹)`.
  2. **Type 3 loxodromic edge (`t = 1`)**: For a loxodromic block `M[3](r, \theta) = \mathrm{diag}(r R(\theta), r⁻¹ R(\theta))` (`0 < r < 1`, `\sin\theta \neq 0`), the normalized first-kind eigenvalues are `\{e^{i\theta}, e^{-i\theta}\}` (note `line 1150` also misprints the eigenvalues of `G[M[3]] = R(\theta)` as `\{e^{i\theta}, e^{i\theta}\}` instead of `\{e^{i\theta}, e^{-i\theta}\}`, `line 1141` misprints `\sin\alpha \neq 0` on `M[2]` as `\alpha \neq \pm 1`, and `lines 1154–1158` claim `G[M]` shares eigenvalues with `G[X_M M X_M⁻¹]` whereas `G` is not conjugation-equivariant, e.g. `G[\mathrm{diag}(2, 2⁻¹)] = 1` while `G[R(\pi/4)\,\mathrm{diag}(2, 2⁻¹)\,R(-\pi/4)] = (5 + 3i)/\sqrt{34}`; the proof of Theorem 6.2 only requires `G` at `t = 1`, where the matrix is already a standard block sum), so `souriau(G[M[3]]) = R(2\theta)` has eigenvalues `e^{\pm 2i\theta}` whose canonical angles sum to `2\pi` rather than `0` (whereas `\rho^2(M[3]) = 1` and `h# = 0`). Thus the `t = 1` edge contributes a nonvanishing endpoint term equal to `loxodromicBlockCount M`, even when `G[M]` is complex symmetric.
* **Lean counterexamples** ([`ConleyZehnderComparison.lean`](Papers/arxiv_2609_03061/ConleyZehnderComparison.lean)):
  * `thmlast_sign_counterexample` (`Fin 1`, `M = R(\pi/4)\,\mathrm{diag}(2, 2⁻¹)\,R(-\pi/4)`, `P(t) = R(-t\pi/4)`): `\mu_{\mathrm{CLM}} = -1` while `\mu_{\mathrm{HZ}}(H(M, \cdot)) = +1`.
  * `thmgen2_sign_counterexample` (`Fin 1`, `M(t) = R(t\pi/4)\,\mathrm{diag}(2, 2⁻¹)\,R(-t\pi/4)`): `\mu_{\mathrm{HZ}}(M) - \mu_{\mathrm{CLM}}(L_0, M \cdot L_0) = -1` while `\mu_{\mathrm{CLM}}(X) - \mu_{\mathrm{CLM}}(Y) = +1`.
  * `thmlast_loxodromic_counterexample` (`Fin 2`, `M_0 = K(\mathrm{diag}(1, i))\,M[3](1/2, \pi/3)\,K(\mathrm{diag}(1, -i))`): `M_0` has distinct eigenvalues avoiding `-1` and `G[M_0]` is complex symmetric, yet `\mu_{\mathrm{CLM}} = -1` while `\mu_{\mathrm{HZ}}(H(M_0, \cdot)) = 0`.
  * `thmgen2_loxodromic_counterexample` (`Fin 2`, connecting `M_0` to two elliptic blocks): `\mu_{\mathrm{HZ}}(M) - \mu_{\mathrm{CLM}}(L_0, M \cdot L_0) = 0` while `\mu_{\mathrm{CLM}}(Y) - \mu_{\mathrm{CLM}}(X) = +1` and `\mu_{\mathrm{CLM}}(X) - \mu_{\mathrm{CLM}}(Y) = -1`.
* **Repaired Lean theorems**: `charpoly_unitaryRetract_czEllipticBlock`, `charpoly_roots_unitaryRetract_czLoxodromicBlock` ([`ConleyZehnderBlocks.lean`](Papers/arxiv_2609_03061/ConleyZehnderBlocks.lean)), `loxodromicBlockCount`, `endpointCorrection_diff_of_isCZStandardBlockSum` ([`ConleyZehnderBlockEval.lean`](Papers/arxiv_2609_03061/ConleyZehnderBlockEval.lean)), and `clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform`, `_of_isSymm`, `_fin_one`, `exists_smooth_path_thmlast`, `hzMaslovIndex_sub_clmMaslovIndex_eq_conj_czBlock`, `_of_loxodromic_eq`, `_fin_one`, `exists_smooth_paths_thmgen2` ([`ConleyZehnderComparison.lean`](Papers/arxiv_2609_03061/ConleyZehnderComparison.lean)).

---

### 6. Symmetric matrix dimension in Theorem 8.1 (`Sec 8`, lines 1464–1493)

* **Source statement**: Theorem 8.1 states `\{n \times n \text{ real symmetric}\} \cong \mathbb{R}^{n(n-1)/2}` and writes the smooth bijection `Sp(2n, ℝ) \to U(n) \times \mathbb{R}^{n(n-1)/2} \times \mathbb{R}^{n(n-1)/2}` (`lines 1488–1492`).
* **Discrepancy**: Including the `n` diagonal entries, the space of `n \times n` real symmetric matrices has real dimension `n(n + 1)/2`, not `n(n - 1)/2` (for `n = 1`, `n(n - 1)/2 = 0` gives `U(1) \times \mathbb{R}^0 \times \mathbb{R}^0 \cong S^1`, whereas `Sp(2, ℝ) \cong S^1 \times \mathbb{R}^2`).
* **Lean counterexample** ([`GelfandLidskii.lean`](Papers/arxiv_2609_03061/GelfandLidskii.lean)): `not_injective_symplectic_to_wrong_symm_dim_fin_one` proves that no continuous bijection `Sp(2, ℝ) \to U(1) \times \mathbb{R}^{1(1-1)/2} \times \mathbb{R}^{1(1-1)/2}` exists.
* **Repaired Lean theorems**: `glPolarHomeomorph`, `contDiffOn_glPolarCoords`, `contDiff_glPolarInvCoords`, `contDiff_glPolarHomeomorph_iff`, `symmMatrixEquivEuclid`, `existsUnique_glPolar_decomposition` ([`GelfandLidskii.lean`](Papers/arxiv_2609_03061/GelfandLidskii.lean)), and `glPolarDiffeomorph` ([`GelfandLidskiiManifold.lean`](Papers/arxiv_2609_03061/GelfandLidskiiManifold.lean)) establish the smooth diffeomorphism `Sp(2m, ℝ) ≃ₘ^∞ U(m) \times \mathbb{R}^{m(m+1)/2} \times \mathbb{R}^{m(m+1)/2}`.

---

### 7. Invertibility of `A(t)` in Theorem 9.3 (`Sec 9`, lines 1573–1580)

* **Source statement**: For `f(t) = K(\Pi(f(t)))\,e^{A(t)}`, Theorem 9.3 writes the polar remainder term as `\mathrm{Trace}(J\,A(t)'\,A(t)^{-1}\,(1/2)(I_{2n} - e^{-2A(t)}))` unconditionally for every smooth path `f : [a, b] \to Sp(2n, ℝ)`.
* **Discrepancy**: At points where `A(t)` is singular (for example whenever `f(t) \in K(U(n))` so `A(t) = 0`, or when `A(t)` has rank strictly between `0` and `2n`), `A(t)^{-1}` does not exist (and the true derivative contribution `\int_0^1 \mathrm{Trace}(J\,A'(t)\,e^{-2u A(t)})\,du` can be strictly nonzero even when `\det A(t) = 0` and `A(t) \neq 0`). The closed-form `A(t)^{-1}` factor holds whenever `A(t)` is invertible (`IsUnit (glPolarLog ⟨f t, hsp t⟩)`), while the integral Duhamel form holds unconditionally.
* **Lean counterexample** ([`GelfandLidskiiTrace.lean`](Papers/arxiv_2609_03061/GelfandLidskiiTrace.lean)): `glPolarLog_not_isUnit_counterexample` constructs a `C^\infty` path in `Sp(4, ℝ)` at `t = 0` where `glPolarLog` is singular (`¬ IsUnit (A 0)`) yet the polar trace contribution `\int_0^1 \mathrm{Trace}(J\,A'(0)\,e^{-2u A(0)})\,du` is strictly nonzero.
* **Repaired Lean theorems** ([`GelfandLidskiiTrace.lean`](Papers/arxiv_2609_03061/GelfandLidskiiTrace.lean)): `trace_symplecticJ_deriv_eq_glPolar_add_integral` (unconditional Duhamel integral formula) and `trace_symplecticJ_deriv_eq_glPolar_of_isUnit` (literal `A(t)^{-1}` formula under `IsUnit (glPolarLog ⟨f t, hsp t⟩)`).

---

### Minor Inline Typos

* **Lemma 1.1 (`Sec 1`, line 176)**: Writes `\{v \in \mathbb{C}^{2n} \mid (A \cdot A^t) \cdot v = v\}` where `A \in U(n)` is an `n \times n` matrix acting on `\mathbb{C}^n` (formalized on `n → ℂ` in [`Defs.lean`](Papers/arxiv_2609_03061/Defs.lean), `finrank_ker_toBlocks₂₁_eq`).
