# Formalization of `arXiv:2606.25501v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mihailo Stojnic, *"An RDT based approach to large deviations of Wishart and Wigner matrices spectral edges"* (`arXiv:2606.25501v1`, 24 June 2026), proven completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or conjecture hypotheses.

## Formalization Notes

The notes below record five statement discrepancies identified in the compiled source of Mihailo Stojnic, *"An RDT based approach to large deviations of Wishart and Wigner matrices spectral edges"* (`arXiv:2606.25501v1`, `ldpwigwish.tex`), together with the corresponding compiling counterexamples and amended formulations in `Papers.arxiv_2606_25501`.

### 1. Extraneous Square Root in Wigner Maximal Eigenvalue Expression (`(eq:wiginteq1ab0)`, Section 3.1)

- **Source location**: `ldpwigwish.tex` line 1724 (`(eq:wiginteq1ab0)`).
- **Note**: Line 1724 writes the Wigner edge statistic as
  $$\xi^+_{wig} = \lim_{n \to \infty} \frac{1}{\sqrt{n}} \sqrt{\lambda_n(\bar{W})},$$
  placing an extraneous square root around the maximal eigenvalue $\lambda_n(\bar{W})$ of the symmetrized Wigner matrix $\bar{W} = \frac{1}{2}(A^T + A)$, whereas lines 1718 and 1726–1733 define it via the Rayleigh quotient $\max_{\|x\|_2 = 1} x^T \bar{W} x = \lambda_n(\bar{W})$. Because $\bar{W}$ is symmetric but need not be positive semidefinite, $\lambda_n(\bar{W})$ can be negative (making a real square root inapplicable as a spectral edge) and fails to match the Rayleigh quotient even for positive multiples of the identity.
- **Counterexample**: `Papers.arxiv_2606_25501.counterexample_eq_wiginteq1ab0_sqrt` in [`Ensembles.lean`](Papers/arxiv_2606_25501/Ensembles.lean) exhibits $n = 2$ with $A_1 = 4 I_2$ (where $2^{-1/2}\sqrt{\lambda_{\max}(\bar{W})} = \sqrt{2} \ne 2\sqrt{2} = \mathrm{xiPlusWig}\,2\,A_1$) and $A_2 = -I_2$ (where $\mathrm{xiPlusWig}\,2\,A_2 = -1/\sqrt{2} < 0$).
- **Amended formalization**: `xiPlusWig` (`Ensembles.lean`), `wignerMax_ldp_upper_bound` (`WignerMaxLDP.lean`).

### 2. Omitted Positivity Hypothesis $u > 0$ in Theorem 4 (`thm:thm2`, `(eq:minthm1eq2)`, Section 2.2)

- **Source location**: `ldpwigwish.tex` lines 1335–1346 (`\label{thm:thm2}`, `(eq:minthm1eq2)`).
- **Note**: Theorem 4 states the variational upper bound
  $$\lim_{n\to\infty} \frac{\log(\mathbb{P}(\xi^-_{sph} \le u))}{n} \le \min_{c_3 \ge 0} \phi_l(u) \triangleq -\zeta_l(u)$$
  for all real scalars $u \le \mathbb{E}\xi^-_{sph}$ without requiring $u > 0$. When $\alpha > 1$ and $u \le 0$, however,
  $$\phi_l(c_3) = -\frac{c_3^2}{2} + \phi_{1,l}(\hat{\gamma}_{1,l}) + \phi_2(\hat{\gamma}_2) + c_3 u \le -(\alpha - 1)\log c_3 + K \xrightarrow{c_3 \to +\infty} -\infty,$$
  so the real infimum over $c_3 \ge 0$ fails to be bounded below (and `hatC3WishartMin α u = S / u` requires $u > 0$; consistently, Figure 1 plots $\zeta_l$ and $\Phi_l$ only on $0 < u \le 1$).
- **Counterexample**: `Papers.arxiv_2606_25501.tendsto_phiWishartMin_atBot_of_nonpos` and `Papers.arxiv_2606_25501.not_bddBelow_phiWishartMin_of_nonpos` in [`RateFunctions.lean`](Papers/arxiv_2606_25501/RateFunctions.lean).
- **Amended formalization**: `limsup_inv_mul_log_prob_xiMinusSph_le_phiWishartMin`, `wishartMin_ldp_upper_bound`, `wishartMin_ldp_coulomb` (`WishartMinLDP.lean`), and `phiWishartMinCoulomb_eq_zetaWishartMin` (`CoulombGasAgreement.lean`), each assuming `0 < u`.

### 3. Diagonal-Only Variance Condition in Theorem 5 (`thm:minGordonpos1`, item 1, Section 2.2)

- **Source location**: `ldpwigwish.tex` line 1407 (`\label{thm:minGordonpos1}`, item 1).
- **Note**: Theorem 5 states Gordon's comparison theorem with item 1 written as $\mathbb{E}(X_{ii}^2) = \mathbb{E}(Y_{ii}^2)$ (only equal indices $i = j$) rather than $\mathbb{E}(X_{ij}^2) = \mathbb{E}(Y_{ij}^2)$ for all $1 \le i \le n$ and $1 \le j \le m$. Under only the diagonal condition $i = j$ together with items 2 and 3, off-diagonal entries have unconstrained variances and Gordon's min-max inequality fails even on $2 \times 2$ centered Gaussian arrays (for instance $X_{ij} = \mathbf{1}_{i \ne j}\, g_i$ and $Y_{ij} = 0$, where $\mathbb{E}[\min_i \max_j X_{ij}] > 0 = \mathbb{E}[\min_i \max_j Y_{ij}]$).
- **Counterexample**: `Papers.arxiv_2606_25501.counterexample_thm_minGordonpos1_diag_only` in [`SphereComparison.lean`](Papers/arxiv_2606_25501/SphereComparison.lean) (and `ProbabilityTheory.exists_gordon_counterexample_diag_only` in `PaperLib/Probability/RandomMatrix/GordonComparison.lean`).
- **Amended formalization**: `gordon_min_max_le_and_max_min_ge`, `gordon_comp_min_max_le`, and `gordon_comp_max_min_ge` (`SphereComparison.lean`), enforcing entrywise variance equality `∀ i j, 𝔼[X_{ij}^2] = 𝔼[Y_{ij}^2]`.

### 4. Misprinted `2 \pi x` Kernel in Wishart Upper-Edge Coulomb Gas Formula (`(eq:agr1)`, Section 2.3.1)

- **Source location**: `ldpwigwish.tex` line 1587 (`(eq:agr1)`).
- **Note**: In summarizing Majumdar–Vergassola (2009), line 1587 prints the Marchenko–Pastur density as
  $$f(x') = \frac{1}{2\pi x}\sqrt{(b - x')(x' - a)},$$
  using the exterior threshold shift $x = u^2 - (\sqrt{\alpha} + 1)^2$ instead of the integration variable $x'$ in the denominator. Under the literal printed $2\pi x$ denominator (`phiWishartMaxCoulombPrinted`), the integral $I_\Phi$ is strictly smaller than the true $2\pi x'$ integral whenever $x > b$ (equivalently $\sqrt{2}(\sqrt{\alpha} + 1) < u$), causing the printed formula to strictly exceed $\zeta_u(u)$ (for example at $\alpha = 4$ and $u = 5, 6$ in Table 1).
- **Counterexample**: `Papers.arxiv_2606_25501.zetaWishartMax_lt_phiWishartMaxCoulombPrinted`, `Papers.arxiv_2606_25501.counterexample_eq_agr1_printed_kernel`, and the fourth conjunct of `table1_wishartMax_agreement` in [`CoulombGasAgreement.lean`](Papers/arxiv_2606_25501/CoulombGasAgreement.lean).
- **Amended formalization**: `wishartMaxCoulombIntegral`, `phiWishartMaxCoulomb`, and `phiWishartMaxCoulomb_eq_zetaWishartMax` (`CoulombGasAgreement.lean`), using the `2 * π * x'` denominator.

### 5. Omitted $\sqrt{2}$ Factor in Wigner Intermediate MGF Limit (`(eq:wigldpeq4)`, Section 3.1)

- **Source location**: `ldpwigwish.tex` line 1872 (`(eq:wigldpeq4)`).
- **Note**: Equation `(eq:wigldpeq4)` states
  $$\lim_{n \to \infty} \frac{1}{n} \log \mathbb{E}_{\mathbf{g}^{(1)}} e^{c_3 \sqrt{n} \|\mathbf{g}^{(1)}\|_2} = \min_{\gamma_1 > 0} \bar{\phi}_1(\gamma_1),$$
  omitting the factor $\sqrt{2}$ inside the exponential on the left-hand side that is present in `(eq:wigldpeq3)` (`ldpwigwish.tex` line 1866) and `(eq:wigldpeq6)` (line 1898), where $\bar{\phi}_1(\gamma_1) = \gamma_1 c_3\sqrt{2} - \frac{1}{2}\log(1 - \frac{c_3\sqrt{2}}{2\gamma_1})$ matches $\mathbb{E}[\exp(c_3\sqrt{2}\sqrt{n}\|\mathbf{g}^{(1)}\|_2)]$. Without $\sqrt{2}$, the left-hand limit evaluates to $\phi_+(c_3, 1, \hat{\gamma}_+(c_3, 1))$, which is strictly smaller than $\phi_+(c_3\sqrt{2}, 1, \hat{\gamma}_+(c_3\sqrt{2}, 1))$ for all $c_3 > 0$.
- **Counterexample**: `Papers.arxiv_2606_25501.counterexample_eq_wigldpeq4_missing_sqrt2` in [`WignerMaxLDP.lean`](Papers/arxiv_2606_25501/WignerMaxLDP.lean) (at $c_3 = 1$).
- **Amended formalization**: `limsup_inv_mul_log_prob_xiPlusWig_le_phiWignerMax` (`WignerMaxLDP.lean`), applying `tendsto_inv_mul_log_integral_exp_pos_norm_pi_gaussianReal` at `c = c_3 * √2`.

## Source & Attribution

- **Title**: *An RDT based approach to large deviations of Wishart and Wigner matrices spectral edges*
- **Author(s)**: Mihailo Stojnic
- **Copyright**: Copyright © 2026 Mihailo Stojnic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25501 (`arXiv:2606.25501v1`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Standard Lean axioms only**: Every declaration in `Papers.arxiv_2606_25501` and its supporting `PaperLib.Probability.RandomMatrix.*` modules depends solely on `propext`, `Classical.choice`, and `Quot.sound`.
- **Asymptotic LDP upper bounds and expectation bounds**: Theorems 1, 4, and 7 (`thm:thm1`, `thm:thm2`, `thm:wigthm1`) and the expectation bounds `(eq:mt5a1)`, `(eq:minmt5a1)`, and `(eq:wigmt5a1)` are formulated unconditionally using `Filter.limsup` and `Filter.liminf` (`Filter.limsup (fun n ↦ (n : ℝ)⁻¹ * Real.log ...) atTop ≤ -zeta...` for all proportional sequences `m n / n → α`), without assuming existence of the finite-`n` probability log-limits (which requires separate lower-bound machinery not proved in the preprint).
- **Exact analytic Coulomb gas agreements and numerical enclosures**: The exact identities between the RDT rate functions and the Coulomb gas formulas of Majumdar–Vergassola (2009) and Katzav–Perez-Castillo (2010) are proved analytically on all exterior spectral regimes (`phiWishartMaxCoulomb_eq_zetaWishartMax`, `phiWishartMinCoulomb_eq_zetaWishartMin`, `phiWignerMaxCoulomb_eq_zetaWignerMax`, `phiWignerMinCoulomb_eq_zetaWignerMin`). Tables 1–3 (`tab:tab1`–`tab:tab3`) are verified via rigorous rational enclosures (`table1_wishartMax_enclosures` to `< 5e-5`, and `table2_wishartMin_enclosures` and `table3_wigner_enclosures` to `< 1e-4`), complementing Figures 1–2 (`fig:fig1`, `fig:fig2`).
- **Source statement discrepancies**: Five discrepancies in `arXiv:2606.25501v1` (`ldpwigwish.tex`) are documented in `## Formalization Notes`, each paired with a compiling counterexample and a repaired formalization (in particular requiring `0 < u` in Theorem 4 and `u ≤ √α - 1` strictly inside the lower-edge exterior).

## Module Map

### `Papers/arxiv_2606_25501/` (`namespace Papers.arxiv_2606_25501`)

- [`Papers/arxiv_2606_25501.lean`](Papers/arxiv_2606_25501/): Umbrella module re-exporting all seven paper modules.
- [`Ensembles.lean`](Papers/arxiv_2606_25501/Ensembles.lean): Wishart Gram matrix (`wishartMatrix`, `wishartGramSym`), symmetrized Wigner matrix (`wignerMatrix`), scaled spectral edges (`xiPlusSph`, `xiMinusSph`, `xiPlusWig`), variational and eigenvalue identities, Gaussian covariance comparisons, and `counterexample_eq_wiginteq1ab0_sqrt`.
- [`RateFunctions.lean`](Papers/arxiv_2606_25501/RateFunctions.lean): Variational objectives (`phiWishartMax`, `phiWishartMin`, `phiWignerMax`), optimal parameters (`hatC3WishartMax`, `hatC3WishartMin`, `hatC3WignerMax`), derivatives, `IsMinOn` attainment, closed forms (`zetaWishartMax`, `zetaWishartMin`, `zetaWignerMax`), exterior positivity, and `not_bddBelow_phiWishartMin_of_nonpos`.
- [`SphereComparison.lean`](Papers/arxiv_2606_25501/SphereComparison.lean): Entry second-moment identities (`(eq:amat1)`), Slepian (`thm:Gordonpos1`, `thm:Gordoncor1`) and Gordon (`thm:minGordonpos1`, `thm:minGordoncor1`) theorems, `counterexample_thm_minGordonpos1_diag_only`, Gaussian matrix-net comparison bridges, chi-norm Gamma/Jensen/Laplace-limit bounds, and the finite-`(m, n)` Davidson–Szarek lower bound.
- [`CoulombGasAgreement.lean`](Papers/arxiv_2606_25501/CoulombGasAgreement.lean): Exact analytic rate-function equivalence with Majumdar–Vergassola (`phiWishartMaxCoulomb_eq_zetaWishartMax`, `phiWignerMaxCoulomb_eq_zetaWignerMax`, `phiWignerMinCoulomb_eq_zetaWignerMin`) and Katzav–Perez-Castillo (`phiWishartMinCoulomb_eq_zetaWishartMin`), exact Table 1–2 algebraic witnesses, and `counterexample_eq_agr1_printed_kernel`.
- [`WishartMaxLDP.lean`](Papers/arxiv_2606_25501/WishartMaxLDP.lean): Finite-`n` and asymptotic upper-edge Wishart expectation bounds (`wishartMax_expectation_le`, `limsup_expectation_xiPlusSph_le`), symmetric `η`-net MGF bound (`wishartMax_net_mgf_le`), RDT upper-edge LDP (`wishartMax_ldp_upper_bound`, `wishartMax_ldp_coulomb`), and `table1_wishartMax_enclosures`.
- [`WishartMinLDP.lean`](Papers/arxiv_2606_25501/WishartMinLDP.lean): Symmetric `η`-net min-max sandwich, finite-`n` and asymptotic lower-edge Wishart expectation bounds (`wishartMin_expectation_ge`, `liminf_expectation_xiMinusSph_ge`), column-cube sublevel positivity, truncated Gordon MGF bound, RDT lower-edge LDP (`wishartMin_ldp_upper_bound`, `wishartMin_ldp_coulomb`), and `table2_wishartMin_enclosures`.
- [`WignerMaxLDP.lean`](Papers/arxiv_2606_25501/WignerMaxLDP.lean): Symmetrized Wigner expectation bounds (`wignerMax_expectation_le`, `limsup_expectation_xiPlusWig_le`), tail positivity, upper-edge LDP (`wignerMax_ldp_upper_bound`, `wignerMax_ldp_coulomb`), `counterexample_eq_wigldpeq4_missing_sqrt2`, negation symmetry and lower-edge LDP (`xiMinusWig`, `wignerMin_ldp_upper_bound`, `wignerMin_ldp_coulomb`), and `table3_wigner_enclosures`.

### Reusable Foundations in `PaperLib/Probability/RandomMatrix/`

- `PaperLib.Probability.RandomMatrix.GordonSmooth`: Smooth min-max indicator `gordonSmoothMinMax`, bounded coordinate derivatives, and smooth Gaussian interpolation (`integral_gordonSmoothMinMax_le`, `integral_gordonSmoothMinMax_step_le`).
- `PaperLib.Probability.RandomMatrix.GordonComparison`: Finite-index Gordon tail, Lebesgue/Bochner-integral, and negative-exponential comparison inequalities, Slepian specializations, and non-vacuity/diagonal-sharpness witnesses.
- `PaperLib.Probability.RandomMatrix.GaussianNormLaplace`: Chi-squared bridge, non-asymptotic log-MGF upper bound, variational optimizers (`phiPos`/`hatGammaPos`, `phiNeg`/`hatGammaNeg`), and asymptotic Laplace limits for `n⁻¹ log 𝔼[exp(±c √n ‖g‖₂)]`.
