# On the role of weak Marcinkiewicz-Zygmund constants in polynomial approximation by orthogonal bases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Congpei An, Alvise Sommariva, and Marco Vianello, *On the role of weak Marcinkiewicz-Zygmund constants in polynomial approximation by orthogonal bases* (`arXiv:2601.04708v1`, compiled TeX source `MZ-new.tex`).

## Source & Attribution

- **Title**: *On the role of weak Marcinkiewicz-Zygmund constants in polynomial approximation by orthogonal bases*
- **Author(s)**: Congpei An, Alvise Sommariva, Marco Vianello
- **Copyright**: Copyright © 2026 Congpei An, Alvise Sommariva, Marco Vianello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.04708 (`arXiv:2601.04708v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Mathematical Content**: All definitions, propositions, theorems, remarks, and domain stability/reproduction results from Sections 1–3 of `MZ-new.tex` (up to `\end{document}`) are formalized in `namespace Papers.arxiv_2601_04708`:
  - **Section 1**: Weak Marcinkiewicz–Zygmund (MZ) inequalities, relative constant $\eta = \max\{|A-1|, |B-1|\}$, accessory inequality $|S(p^2) - I(p^2)| \le \eta I(p^2)$, unfettered hyperinterpolation $\mathcal{H}_n$ under partial exactness ($\mathbb{P}_{n+k}$) and Quasi-Monte Carlo (QMC) aliasing, discrete weighted least-squares orthogonal projection $\mathcal{G}_n$ error bounds (Proposition 1.1, both general condition-number and constant-exact refinements), and the comparison between $\mathcal{G}_n$ and $\mathcal{H}_n$ (Remark 1.1).
  - **Section 2**: Spectral characterization of the optimal weak MZ constants $A(n) = \lambda_{\min}(G)$, $B(n) = \lambda_{\max}(G)$, and $\eta(n) = \|I - G\|_2$ via the discrete Gram matrix $G_{j,k} = S(\phi_j \phi_k)$ (Proposition 2.1), applicability to general/discrete measures (Remark 2.1), convergence of $\eta(n) \to 0$ for convergent cubature rules (Remark 2.2), worst-case error attainment by extremal eigenvectors of $E = I - G$ (Remark 2.3), and the negative result $\eta \ge 1$ for $k$-point univariate and tensor-product Gaussian quadrature rules at polynomial degree $n \ge k$ (Theorem 2.1, Remarks 2.4–2.5).
  - **Section 3**: Affine invariance of weak MZ constants and Gram spectral conditioning across Euclidean domains and intervals, Halton QMC stability on $[0, 1]^d$ and $[-1, 1]^d$ (including the square $[-1, 1]^2$ and cube $[-1, 1]^3$) plus the $\eta > 1$ well-conditioned least-squares regime, discrete weighted $\ell^2_u$ relative error exactness and convergence, polynomial subspace dimension counts ($d_n = n + 1$ in 1D, $d_n = (n+1)(n+2)/2$ in 2D, $d_{15} = 136$), and exact degree-15 polynomial reproduction by $\mathcal{G}_n$ versus non-projection of $\mathcal{H}_n$.
- **Numerical Plots Boundary**: Section 3 also displays MATLAB contour and scatter plots of numerical values of $\eta$ and $\operatorname{cond}_2(G)$ on tabulated node sets (Gauss–Legendre, Clenshaw–Curtis, Padua points, Morrow–Patterson–Xu, disk/triangle rules, and spherical $t$-designs); those empirical figures are graphical illustrations rather than mathematical theorems, whereas their underlying theoretical properties are formalized above.

## Module Map

- `Papers/arxiv_2601_04708.lean`: Top-level module re-exporting all formalization components.
- `Papers/arxiv_2601_04708/Basic.lean`: Core definitions (`cubatureEval`, `domainIntegral`, `domainL2NormSq`, `HasWeakMZProperty`, `mzRelBoundConst`, `HasAccessoryMZBound`, `unfetteredHyperinterp`, `cubatureGram`, `gramErrorMatrix`, `optimalMZLower`, `optimalMZUpper`, `optimalMZRelConst`, `weightedLeastSquaresPoly`), bridges to `PaperLib` carriers, and polynomial subspace dimension formulas (`dim_poly1D_eq`, `dim_poly2D_eq`, `dim_poly2D_deg15`).
- `Papers/arxiv_2601_04708/LeastSquaresError.lean`: Section 1 orthogonal projection properties of $\mathcal{G}_n$, Proposition 1.1 (`proposition_1_1_least_squares_error`), unfettered hyperinterpolation bounds (`unfettered_hyperinterp_partial_exact_bound`, `unfettered_hyperinterp_qmc_aliasing_bound`), and Remark 1.1 (`remark_1_1_ls_vs_hyperinterp`).
- `Papers/arxiv_2601_04708/SpectralCharacterization.lean`: Section 2 Gram eigenvalue characterization (`proposition_2_1_eigenvalue_characterization`), Remarks 2.1–2.3, Gaussian quadrature barrier (`theorem_2_1_gaussian_negative_result`, `theorem_2_1_threeTerm_gaussian_negative_result`), and Remarks 2.4–2.5.
- `Papers/arxiv_2601_04708/NumericalDomains.lean`: Section 3 affine invariance (`affine_invariance_weak_mz_and_conditioning`, `interval_affine_invariance_weak_mz_and_conditioning`), Halton QMC stability (`halton_qmc_unit_cube_stability`, `halton_qmc_symmetric_cube_stability`, `halton_qmc_closed_symmetric_cube_stability`), discrete $\ell^2_u$ relative error (`weighted_discrete_l2_relative_error`), and degree-15 polynomial reproduction (`exact_poly_reproduction_vs_hyperinterp`, `exact_reproduction_f2_test_polynomials`).
- `## Formalization Notes`: Formalization notes (`None.`).
- Supporting reusable `PaperLib` modules:
  - `PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Spectral`
  - `PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Convergence`
  - `PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.Approximation`
  - `PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.GaussianBarrier`
  - `PaperLib.NumericalAnalysis.Approximation.MarcinkiewiczZygmund.AffineInvariance`
