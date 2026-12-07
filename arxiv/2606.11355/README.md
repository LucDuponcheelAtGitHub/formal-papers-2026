# Formalization of `arXiv:2606.11355` (*Dual Gauss--Legendre polynomials*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Paweł Woźny, *"Dual Gauss--Legendre polynomials"* (`arXiv:2606.11355v2`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2606_11355`.

## Formalization Notes

The notes below record mathematical and typographic discrepancies identified during the Lean 4 formalization of Paweł Woźny, *"Dual Gauss--Legendre polynomials"* (`arXiv:2606.11355v2`, source file `GL-dual-basis-rev.tex`). Every item below refers strictly to `arXiv:2606.11355v2`.

### 1. Constant-Factor and Dummy-Variable Discrepancies in Section 4.1 (`GL-dual-basis-rev.tex`)

- **Source version**: `arXiv:2606.11355v2`, Section 4.1 (*Representations*), `GL-dual-basis-rev.tex`.
- **Note**:
  1. **Christoffel--Darboux prefactor**: The paper writes
     $$(n + 1)\frac{P_{n+1}(x)P_n(t) - P_n(x)P_{n+1}(t)}{x - t} = \sum_{j=0}^{n} d_j^n(t)b_j^n(x)$$
     for any dual basis pair $(b_j^n, d_j^n)$ of $\Pi_n$ with respect to $\langle\cdot,\cdot\rangle_{0,0}$. Because the leading coefficients of Legendre polynomials satisfy $k_n / k_{n+1} = (n + 1)/(2n + 1)$ and the squared norm is $h_n = \langle P_n, P_n \rangle_{0,0} = 2/(2n + 1)$, the Christoffel--Darboux prefactor is $k_n / (k_{n+1} h_n) = \frac{n + 1}{2}$, not $n + 1$ (missing a factor of $1/2$).
  2. **Quotient expansion prefactor**: Setting $t = \tau_i$ ($P_n(\tau_i) = 0$) in the unscaled identity led the paper to write
     $$\frac{P_n(x)}{x - \tau_i} = -\frac{1}{(n + 1)P_{n+1}(\tau_i)}\sum_{j=0}^{n} d_j^n(\tau_i)b_j^n(x),$$
     which is missing a factor of $2$ in the numerator; the exact identity is
     $$\frac{P_n(x)}{x - \tau_i} = -\frac{2}{(n + 1)P_{n+1}(\tau_i)}\sum_{j=0}^{n} d_j^n(\tau_i)b_j^n(x).$$
  3. **Integral representation of $G_i^n(t)$ and dummy variable**: Substituting $\frac{P_n(x)}{x - \tau_i} = -\frac{2}{(n + 1)P_{n+1}(\tau_i)}\sum_{j=0}^n d_j^n(\tau_i)b_j^n(x)$ into
     $$G_i^n(t) = -\frac{1}{2} + \frac{n P_{n-1}(\tau_i)}{2}\int_{-1}^{t} \frac{P_n(x)}{x - \tau_i}\,\mathrm{d}x$$
     and using the Legendre node identity $(n + 1)P_{n+1}(\tau_i) + n P_{n-1}(\tau_i) = 0$ (`legendre_succ_add_pred_eval_tauNode`) gives $\frac{n P_{n-1}(\tau_i)}{2} \cdot \left(-\frac{2}{(n + 1)P_{n+1}(\tau_i)}\right) = 1$, hence
     $$G_i^n(t) = -\frac{1}{2} + \sum_{j=0}^{n} d_j^n(\tau_i) \int_{-1}^{t} b_j^n(x)\,\mathrm{d}x.$$
     Section 4.1 instead writes $G_i^n(t) = -\frac{1}{2} + \frac{1}{2}\sum_{j=0}^{n} d_j^n(\tau_i)g_j^n(x)$, which has (a) an extraneous factor of $\frac{1}{2}$ multiplying the sum, and (b) a dummy-variable typo writing $g_j^n(x)$ instead of $g_j^n(t) := \int_{-1}^t b_j^n(x)\,\mathrm{d}x$.
- **Formalized repairs & machine-checked counterexamples (`Papers/arxiv_2606_11355/Applications.lean`)**:
  - Amended identities: `legendre_christoffelDarboux_eq_sum_dual`, `legendreQuotientPoly_eval_eq_dual_sum`, `glAuxPoly_succ_eval_eq_dual_integral`, `glPoly_castSucc_eval_eq_dual_integral`, and `glPoly_last_eval_eq_dual_integral`.
  - Disproof witnesses on $n = 1$ with the standard Legendre dual basis: `errata_section4_1_christoffel_scaling_counterexample` ($1 \neq 1/2$ at $x = 1, t = 0$), `errata_section4_1_quotient_scaling_counterexample` ($1 \neq 1/2$ at $x = 1, \tau_0 = 0$), and `errata_section4_1_glAuxPoly_scaling_counterexample` ($G_1^1(1) = 1/2 \neq 0$ at $t = 1$).

### 2. Jacobi Subscript Typo in Proof of Theorem 3.7 (`GL-dual-basis-rev.tex`)

- **Source version**: `arXiv:2606.11355v2`, Section 3.3 (*Dual Gauss-Legendre polynomials*), `GL-dual-basis-rev.tex` (proof of Theorem 3.7).
- **Note**: The proof of Theorem 3.7 displays the coefficient recurrence
  $$a^{(\alpha,\beta)}_{ji} = a^{(\alpha,\beta)}_{j-1,i} + \frac{i+\sigma}{2}\omega_j P^{(\alpha+1,\beta+1)}_{j-1}(\tau_j),$$
  where the Jacobi polynomial degree index is misprinted as $j - 1$ instead of $i - 1$ (comparing with the definition of $a^{(\alpha,\beta)}_{ji}$ in Section 3.3, where the sum runs over $\ell = 1, \dots, j$ against $P_{i-1}^{(\alpha+1,\beta+1)}(\tau_\ell)$).
- **Formalized repair (`Papers/arxiv_2606_11355/DualGL.lean`)**: Proved with the corrected index $i - 1$ in `dualGLCoeff_succ_eq_add_dualGLAuxCoeff` and `dualGLPoly_succ_eq_add_dualGLAuxPoly`.

### 3. Basis Degree Superscript Typo in Section 4.2 (`GL-dual-basis-rev.tex`)

- **Source version**: `arXiv:2606.11355v2`, Section 4.2 (*Degree reduction*), `GL-dual-basis-rev.tex`.
- **Note**: For degree reduction of $w_n(t) = \sum_{i=0}^n g_i G_i^n(t)$ and $v_n(t) = \sum_{i=0}^n f_i F_i^n(t)$ to optimal approximants $w_m^*, v_m^* \in \Pi_m$ ($m < n$), Section 4.2 writes
  $$w_m^*(t) = \sum_{j=0}^{m} g_j^* G_j^n(t), \qquad v_m^*(t) = \sum_{j=0}^{m} f_j^* F_j^n(t)$$
  with superscript $n$ on the primal basis elements $G_j^n, F_j^n$ instead of superscript $m$. The optimal coefficients $g_j^* = \langle w_n, dG_j^m \rangle_{\alpha,\beta}$ and $f_j^* = \langle v_n, dF_j^m \rangle_{\alpha,\beta}$ pair with the dual basis of $\Pi_m$, so the expansion must use the degree-$m$ primal bases $\{G_j^m\}_{j=0}^m$ and $\{F_j^m\}_{j=0}^m$ (indeed, $\operatorname{span}\{G_0^n, \ldots, G_m^n\} \not\subseteq \Pi_m$ for $m < n$).
- **Formalized repair (`Papers/arxiv_2606_11355/Applications.lean`)**: Defined `degRedGLAuxPoly` and `degRedGLPoly` using `glAuxPoly m j` and `glPoly m j`, and proved membership in `Polynomial.degreeLE ℝ m`, orthogonality of the residual, and weighted least-squares optimality in `degRedGLAuxPoly_is_best_approx` and `degRedGLPoly_is_best_approx`.

## Source & Attribution

- **Title**: *Dual Gauss--Legendre polynomials*
- **Author(s)**: Paweł Woźny
- **Copyright**: Copyright © 2026 Paweł Woźny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11355 (`arXiv:2606.11355v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Paper Section(s) | Key Formalized Definitions & Theorems |
|:--- |:--- |:--- |
| [`Papers/arxiv_2606_11355/Defs.lean`](Papers/arxiv_2606_11355/Defs.lean) | §1, §2, §3 | `polyAntideriv`, `tauNode` ($\tau_k$), `glWeight` ($\omega_k$), `glQuadrature`, `lagrangeNodePoly` ($L_k$), `legendreQuotientPoly` ($P_n(x)/(x-\tau_k)$), `glAuxPoly` ($G_k^n$), `glPoly` ($F_k^n$), `sum_glPoly`, `jacobiInner` ($\langle\cdot,\cdot\rangle_{\alpha,\beta}$), `IsDualBasisOn`, `shiftedJacobi`, `dualGLAuxCoeff` ($c_{ji}^{(\alpha,\beta)}$), `dualGLAuxPoly` ($dG_j^n$), `dualGLCoeff` ($a_{ji}^{(\alpha,\beta)}$), `dualGLPoly` ($dF_j^n$). |
| [`Papers/arxiv_2606_11355/DualBases.lean`](Papers/arxiv_2606_11355/DualBases.lean) | §2, §4.3 | `dualBasis_repr`, `dualBasis_leastSquares` (weighted least-squares optimality), `dualPolyBasis_of_ortho` (Theorem 2.1), `christoffelDarbouxKernel_eq_sum_dual` & `christoffelDarbouxKernel_eq_quotient` (Theorem 2.2), `dualLagrangePoly` ($dL_j^n$), `isDualBasisOn_lagrange`, `eval_dualLagrangePoly_eq_sum` & `eval_dualLagrangePoly_eq_quotient` (Theorem 4.1). |
| [`Papers/arxiv_2606_11355/GLBasis.lean`](Papers/arxiv_2606_11355/GLBasis.lean) | §1, §3.1 | `glWeight_eq_closed_form` (Eq. (1.1)), `lagrangeNodePoly_eq_glWeight_mul_quotient` (Eq. (3.3)), `derivative_glAuxPoly_succ_eq_inv_glWeight_mul_lagrange`, `eval_one_glAuxPoly`, `poly_eq_sum_glAuxPoly` / `linearIndependent_glAuxPoly` / `span_glAuxPoly` (Lemma 3.1), `glAuxPoly_succ_add_half_eq_sum_glPoly`, `poly_eq_sum_glPoly` / `linearIndependent_glPoly` / `span_glPoly_eq_degreeLE` (Corollary 3.2). |
| [`Papers/arxiv_2606_11355/DualGL.lean`](Papers/arxiv_2606_11355/DualGL.lean) | §3.2, §3.3 | `jacobiNormSq_eq_paper`, `coeff_jacobiPoly_eq_pochhammer`, `eval_one_jacobiPoly_eq_pochhammer`, `eval_neg_one_jacobiPoly_eq_pochhammer`, `derivative_jacobiPoly_eq_shifted`, `jacobiPoly_eq_sum_glAuxPoly`, `isDualBasisOn_dualGLAuxPoly` (Theorem 3.3), `closedForm_prefactor`, `jacobiCDKernel`, `jacobiDerivNodeCoeff`, `closedForm_prefactor_mul_jacobiCDKernel`, `eval_dualGLAuxPoly_succ_closedForm` (Theorem 3.5), `jacobiCDKernel_zero_zero_tauNode`, `jacobiPoly_eq_sum_glPoly`, `isDualBasisOn_dualGLPoly` (Theorem 3.6), `dualGLCoeff_succ_eq_add_dualGLAuxCoeff` & `dualGLPoly_succ_eq_add_dualGLAuxPoly` (Theorem 3.7). |
| [`Papers/arxiv_2606_11355/Applications.lean`](Papers/arxiv_2606_11355/Applications.lean) | §4.1, §4.2 | `legendre_succ_add_pred_eval_tauNode`, `jacobiPoly_succ_eval_tauNode_ne_zero`, `legendre_christoffelDarboux_eq_sum_dual`, `legendreQuotientPoly_eval_eq_dual_sum`, `glAuxPoly_succ_eval_eq_dual_integral`, `glPoly_castSucc_eval_eq_dual_integral`, `glPoly_last_eval_eq_dual_integral`, Section 4.1 scaling counterexamples, `degRedGLAuxCoeffs`, `degRedGLAuxPoly`, `degRedGLCoeffs`, `degRedGLPoly`, `degRedGLAuxPoly_is_best_approx`, `degRedGLPoly_is_best_approx`, `jacobiInner_zero_zero_glPoly_dualGLPoly_eq_glQuadrature`, and non-vacuity witness `intended_domain_dualGL_n_one`. |
| [`Papers/arxiv_2606_11355.lean`](Papers/arxiv_2606_11355/) | Root export | Re-exports all five formalization modules. |

## Upstream Canonical Carriers & Reuse

- `PaperLib.Analysis.OrthogonalPolynomials.Jacobi` (`Polynomial.jacobiPoly`, leading-coefficient, boundary-evaluation, and orthogonality API)
- `PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros` (`Polynomial.jacobiZero`, strict monotonicity, interior location in `(-1, 1)`, derivative relation)
- `PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature` (`Polynomial.jacobiWeight`, `Polynomial.jacobiNormSq`, `Polynomial.gaussJacobiWeight`, Gauss--Jacobi quadrature exactness)
- `PaperLib.Analysis.OrthogonalPolynomials.JacobiShift` (`Polynomial.jacobiPoly_three_term_cleared`)
- `PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal` (`Polynomial.christoffelDarbouxKernel`)
- `Mathlib.LinearAlgebra.Lagrange` (`Lagrange.basis`) and `Mathlib.RingTheory.Polynomial.Basic` (`Polynomial.degreeLE`)

## Verification

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Minor typographic and constant-factor discrepancies identified in `arXiv:2606.11355v2` are documented with constructive counterexamples in `## Formalization Notes`.
