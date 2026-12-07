# Extrapolating from Regularised Solutions for Solving Ill-Conditioned Linear Systems in Machine Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Disha Hegde, Jon Cockayne, Chris. J. Oates
- **Preprint**: [arXiv:2606.30328](https://arxiv.org/abs/2606.30328) (`arXiv:2606.30328v1`)
- **Lean namespace**: `Papers.arxiv_2606_30328`
- **Axiom footprint**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This formalization covers all mathematical definitions, propositions, theorems, corollaries, and
analytical formulas in `arXiv:2606.30328v1` (Sections 1–4 and Appendices A–C) under standard Lean
axioms:

1. **Tikhonov regularisation, shifted spectral calculus, and trajectory derivatives**
   (`SpectralNugget.lean`): positive definiteness and invertibility of `A + σ I` for `σ ≥ 0`,
   continuity as `σ → 0⁺`, exact shifted eigenvalues and `ℓ₂` condition number
   `κ(A + σ I) = (λ_max(A) + σ) / (λ_min(A) + σ)`, strict antitonicity in `σ`, a priori norm
   bounds (Eq. (7)), variational characterization
   `λ_min(M)⁻¹ = sup_{‖v‖₂ = 1} ‖M v‖₂⁻¹` (`02_methodology.tex:183-188`), and spectral
   derivatives `(d^n / dσ^n) [(A + σ I)⁻¹ b]_i = (-1)^n n! [(A + σ I)^{-(n+1)} b]_i`
   (`A2_proofs.tex:90-111`).
2. **Polynomial extrapolation, Lebesgue constants, and Propositions 1–2**
   (`PolynomialExtrapolation.lean`): generalized Vandermonde matrices `V(Σ)` and determinants
   `VDM(Σ)`, `P`-unisolvence, the extrapolation estimator (Definition 1),
   generalized Lagrange polynomials via Cramer determinant ratios, Lebesgue function
   `λ(σ; Σ)` (Eq. (3)), exact operator norm `‖Π_Σ‖_op = λ(0; Σ)`
   (Eq. (13)), **Proposition 1**, dilation invariance of
   polynomial spaces, repaired **Proposition 2**, and explicit
   counterexamples to the unamended Proposition 2 (see `## Formalization Notes`).
3. **Parametric differentiation and kernel/spectral matrix models**
   (`ParametricDifferentiation.lean`): Fréchet, directional, and partial-derivative forms of the
   forward-differentiation identity `∇_θ x_θ = -A_θ⁻¹ (∇_θ A_θ) A_θ⁻¹ b_θ + A_θ⁻¹ (∇_θ b_θ)`
   (Eq. (12)), the linear-scaling derivative `∇_θ x_θ = -x_θ / θ`
   (`04_experiments.tex:67-68`), squared-exponential kernel Gram matrices and their length-scale
   derivatives (`04_experiments.tex:29-30`, Section 4.4), and orthogonal eigendecomposition models
   `U D Uᵀ` (`A1_moreplots.tex:63-64`).
4. **Extrapolation and numerical error bounds (Theorems 1 and 2)** (`ErrorBounds.lean`):
   Lagrange Taylor remainder bounds for `(A + σ I)⁻¹ b`, **Theorem 1**,
   total error decomposition (Eq. (4)), **Theorem 2**, and
   the combined practical error bound (Eqs. (5)–(7)).
5. **Adaptive nugget selection, scaling regimes, and geometric designs** (`NuggetSelection.lean`):
   balancing equivalence (Eq. (8)), existence and uniqueness of `h_star > 0`,
   well-conditioned (Eq. (9)) and ill-conditioned (Eq. (10)) scaling
   bounds, risk-averseness under finite-sample minimum-eigenvalue underestimation, geometric grids
   `{2^j σ_min}` (`03_package.tex:12`) and default `m = 1` linear extrapolation (`λ(0; Σ_ref) = 3`),
   the `autonugget-cond` threshold selector (`A1_moreplots.tex:85-88`), and concrete
   squared-exponential kernel Gram matrix instantiations.

Empirical benchmark tables and figures in Section 4 and Appendix C (Python/NumPy/JAX runtime
measurements and stochastic plots) are outside the scope of formal proof; their underlying
analytical test models are formalized in `ParametricDifferentiation.lean` and
`NuggetSelection.lean`.

## Module Mapping

| Source Location (`arXiv:2606.30328v1`) | Formalization Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1 (`01_introduction.tex:6-11`), Eq. (1) | `Papers/arxiv_2606_30328/SpectralNugget.lean` | `tikhonovSol`, `posDef_add_smul_one`, `tendsto_tikhonovSol_zero`, `l2CondNumber_add_smul_one_lt_of_lt` |
| Section 2 (`02_methodology.tex:9-18`), Eq. (2) | `Papers/arxiv_2606_30328/SpectralNugget.lean`, `Papers/arxiv_2606_30328/PolynomialExtrapolation.lean` | `l2CondNumber_add_smul_one`, `norm_tikhonovSol_le_inv_minEigenvalue_mul_norm_two`, `extrapProjScalar`, `extrapProj` |
| Section 2.1 (`02_methodology.tex:28-46`), Definition 1 | `Papers/arxiv_2606_30328/PolynomialExtrapolation.lean` | `polySubspace`, `basisVandermonde`, `basisVdm`, `IsUnisolvent`, `polyInterp`, `vecPolyInterp`, `extrapEstimator` |
| Section 2.2 (`02_methodology.tex:61-84`), Eq. (3), **Theorem 1** | `Papers/arxiv_2606_30328/PolynomialExtrapolation.lean`, `Papers/arxiv_2606_30328/ErrorBounds.lean` | `lagrangeElem`, `eval_lagrangeElem_eq_vdm_div`, `lebesgueFn`, `extrapErrorBound_of_bound`, `extrapErrorBound` |
| Section 2.3 (`02_methodology.tex:113-145`), Eqs. (4)–(7), **Theorem 2** | `Papers/arxiv_2606_30328/ErrorBounds.lean` | `total_error_decompose`, `numErrorBound_continuous`, `numErrorBound`, `totalExtrapErrorBound_of_relError` |
| Section 2.4 (`02_methodology.tex:158-188`), Eqs. (8)–(10) | `Papers/arxiv_2606_30328/SpectralNugget.lean`, `Papers/arxiv_2606_30328/NuggetSelection.lean` | `minEigenvalue_eq_sInf_unitSphere`, `existsUnique_nuggetCriterion`, `optimalNuggetScale`, `hstar_well_conditioned_bounds`, `hstar_ill_conditioned_bounds`, `riskAverse_nuggetScale_of_finite_sample` |
| Section 3 (`03_package.tex:12-21`), Eq. (12) | `Papers/arxiv_2606_30328/ParametricDifferentiation.lean`, `Papers/arxiv_2606_30328/NuggetSelection.lean` | `hasFDerivAt_inv_mulVec`, `hasDerivAt_inv_mulVec`, `hasDerivAt_partial_inv_mulVec`, `geomGrid`, `geomGrid_one_lagrange_and_lebesgue`, `extrapEstimator_geomGrid_one` |
| Section 4 (`04_experiments.tex:15, 29-30, 58, 67-68`) & Appendix C (`A1_moreplots.tex:63-64, 85-88`) | `Papers/arxiv_2606_30328/ParametricDifferentiation.lean`, `Papers/arxiv_2606_30328/NuggetSelection.lean` | `hasDerivAt_smul_inv_const`, `sqExpKernel`, `sqExpGramMatrix`, `posDef_sqExpGramMatrix`, `hasDerivAt_inv_mulVec_sqExpGramMatrix`, `posDef_orthogonal_mul_diagonal_mul_transpose`, `autoNuggetCond_spec`, `sqExpGramMatrix_two_point_pipeline` |
| Appendix A.1 (`A2_proofs.tex:16-81`), Eqs. (13)–(14), **Proposition 1**, **Proposition 2** | `Papers/arxiv_2606_30328/PolynomialExtrapolation.lean` | `norm_extrapProjScalar_eq`, `abs_sub_extrapProjScalar_le`, `IsDilationInvariant`, `lebesgueFn_smul_zero`, `abs_sub_extrapProjScalar_smul_le`, `not_isUnisolvent_erratumBasis_one_third`, `erratum_prop2_counterexample` |
| Appendix A.2–A.3 (`A2_proofs.tex:88-141`), Eq. (15), Proofs of Theorems 1 and 2 | `Papers/arxiv_2606_30328/SpectralNugget.lean`, `Papers/arxiv_2606_30328/ErrorBounds.lean` | `iteratedDerivWithin_tikhonovSol_apply`, `abs_tikhonovSol_sub_taylor_le`, `extrapErrorBound`, `numErrorBound` |

## Formalization Notes

### 1. Dilation-Invariance Hypothesis in Proposition 2

- **Source location**: `arXiv:2606.30328v1`, Appendix A.1 (`A2_proofs.tex`, lines 47–81, Proposition 2), building on the general polynomial subspace setup in Section 2.1 (`02_methodology.tex`, lines 28–37).
- **Note**: In `02_methodology.tex` (lines 28–29), the approximation space is introduced as $\mathcal{P} := \mathrm{span}\{p_1, \dots, p_m\}$ where each $p_i : [0, \infty) \to \mathbb{R}$ is a polynomial and the constant function belongs to $\mathcal{P}$. In `A2_proofs.tex` (lines 47–81), Proposition 2 is stated for this general $\mathcal{P}$ without requiring $\mathcal{P}$ to be closed under positive dilations ($q \in \mathcal{P} \implies q(h\,\cdot) \in \mathcal{P}$ for $h > 0$). Its proof asserts (line 65) that $\mathcal{P}$-unisolvence of $\Sigma_{\mathrm{ref}}$ implies $\mathcal{P}$-unisolvence of $\Sigma_h = \{h \sigma_i\}_{i=1}^n$ and (line 71) that $\lambda(0; \Sigma_h) = \lambda(0; \Sigma_{\mathrm{ref}})$ for all $h > 0$. While both properties hold for the monomial basis $\mathcal{P} = \mathrm{span}\{1, \sigma, \dots, \sigma^{n-1}\}$ used throughout Theorems 1–2 and Sections 2.2–4, they do not hold for an arbitrary polynomial span containing the constants:
  1. Take $\mathcal{P} = \mathrm{span}\{1, \sigma - \sigma^2\}$ (so $1 \in \mathcal{P}$) and $\Sigma_{\mathrm{ref}} = \{1, 2\} \subset [0, 2]$. Then $\mathrm{VDM}(\Sigma_{\mathrm{ref}}) = -2 \neq 0$, so $\Sigma_{\mathrm{ref}}$ is $\mathcal{P}$-unisolvent with $\lambda(0; \Sigma_{\mathrm{ref}}) = 1$. However, at $h = 1/3 \in (0, 1]$, the scaled design $\Sigma_{1/3} = \{1/3, 2/3\}$ has $\mathrm{VDM}(\Sigma_{1/3}) = 0$, so $\Sigma_{1/3}$ is not $\mathcal{P}$-unisolvent and the interpolant $f_n^h$ is not uniquely defined.
  2. At $h = 1/4 \in (0, 1]$, $\Sigma_{1/4} = \{1/4, 1/2\}$ remains $\mathcal{P}$-unisolvent, yet $\ell_0(0; \Sigma_{1/4}) = 4$ and $\ell_1(0; \Sigma_{1/4}) = -3$, so $\lambda(0; \Sigma_{1/4}) = 7 \neq 1 = \lambda(0; \Sigma_{\mathrm{ref}})$. For the continuous function $f(\sigma) = \max(-1, \min(4\sigma, 3 - 8\sigma))$ on $[0, 2]$ and $\beta = (0, 0)$, the residual $R(\sigma) = f(\sigma)$ satisfies $R(\sigma) \to 0$ as $\sigma \to 0$ and $\|R\|_{\infty, [0, 1/2]} = 1$, while $|f_n^{1/4}(0) - f(0)| = 7 > 2 = (1 + \lambda(0; \Sigma_{\mathrm{ref}})) \|R\|_{\infty, h\sigma_{\max}}$.
- **Machine-checked counterexamples** (`Papers/arxiv_2606_30328/PolynomialExtrapolation.lean`):
  - `Papers.arxiv_2606_30328.not_isUnisolvent_erratumBasis_one_third`
  - `Papers.arxiv_2606_30328.erratum_prop2_counterexample`
- **Repaired formalization** (`Papers/arxiv_2606_30328/PolynomialExtrapolation.lean`):
  Adding the dilation-invariance condition `IsDilationInvariant p` (`∀ q ∈ polySubspace p, ∀ h > 0, q.comp (h • X) ∈ polySubspace p`, verified for the standard monomial basis via `isDilationInvariant_monomialBasis`) restores preservation of unisolvence (`IsUnisolvent.smul_of_dilationInvariant`), scale invariance `λ(0; h • σ_ref) = λ(0; σ_ref)` (`lebesgueFn_smul_zero`), Proposition 2 (`abs_sub_extrapProjScalar_smul_le`), and convergence as $h \to 0^+$ (`tendsto_extrapProjScalar_smul`).

## Source & Attribution

- **Original work**: *Extrapolating from Regularised Solutions for Solving Ill-Conditioned Linear Systems in Machine Learning* by Disha Hegde, Jon Cockayne, Chris. J. Oates
- **Source identifier**: [arXiv:2606.30328](https://arxiv.org/abs/2606.30328) (`arXiv:2606.30328v1`)
- **Copyright**: Copyright © 2026 the author(s), retained under the license.
- **License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of warranties**: Provided without warranties as set out in Section 5 of the CC BY 4.0 license.
- **Modification / adaptation notice**: This formalization (Lean 4 source files, and `README.md`) is an AI-generated adaptation of the original preprint, translating the mathematical definitions, statements, and proofs into machine-checked Lean 4 code.
- **Non-endorsement**: No endorsement by the original authors or by arXiv is implied.
