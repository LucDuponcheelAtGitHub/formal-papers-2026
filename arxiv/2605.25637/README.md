# Sharp Weighted 1D Sobolev Estimates (`arXiv:2605.25637`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raul Hindov and Evgeniy Lokharu, *On a class of sharp Sobolev type estimates with weights* (`arXiv:2605.25637`), formalized from `Final_arxiv_valid.tex`.

## Source & Attribution

- **Title**: *On a class of sharp Sobolev type estimates with weights*
- **Author(s)**: Raul Hindov, Evgeniy Lokharu
- **Copyright**: Copyright © 2026 Raul Hindov, Evgeniy Lokharu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25637 (`arXiv:2605.25637v2`, recorded unversioned in `SOURCE_LICENSE.txt` with publication date `2026-06-01` and no separate `arxiv_metadata.json`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All results in `Papers/arxiv_2605_25637/` are formalized inside `namespace Papers.arxiv_2605_25637` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`.

- **Complete source coverage**: The formalization covers the Sobolev space $H^k_0(0,1)$ and homogeneous Dirichlet boundary conditions, the sharp weighted Sobolev inequality, the variational characterization of the optimal constant, Theorem 1, the explicit Vandermonde/Cauchy-kernel solver formulas (repeated-integral formula for $u^{(k)}$, $A\mathbf{u} = \mu\mathbf{b}$, explicit $1/\mu$, and $k = 1, 2$ specializations), the Boggio Green-kernel representation, Lemma 1, the sign-definiteness comparison proof of Theorem 1, and all four explicit examples in Section 1.
- **Variational existence proved**: Section 2 of the source paper invokes a standard compactness argument without proof to guarantee a minimizer in $H^k_0(0,1)$. In `VariationalMinimizer.lean`, `exists_weighted_sobolev_minimizer` proves existence directly via `TauCeti.Wkp0 volume unitIntervalOpen 2 k` (`SobolevForward.lean`, `SobolevEquiv.lean`), `PaperLib.Analysis.Sobolev.ContinuousBoundary`, and weak sequential compactness.
- **Example 3 polynomial sign correction**: The printed formula for $H(x,a)$ on line 242 of `Final_arxiv_valid.tex` omits the alternating sign $(-1)^{k-1-m}$. In `Example3Boggio.lean`, `H_corr` provides the corrected formula matching Boggio's Green kernel (`boggioGreenKernel_eq_H_corr`), while `example3_paper_H_not_continuous_at_k2` verifies the jump discontinuity of the printed `H_paper` at $k = 2, a = 1/3$. See [Formalization Notes](#formalization-notes).
- **Example 4 singular weight $\rho(x) = 1/x^k$**: Because $\rho(x) = 1/x^k \notin L^1(0,1)$, Theorem 1 does not apply directly; following `Final_arxiv_valid.tex` (lines 243–248), `HardyGeneral.lean` proves Hardy integrability and the general $k \ge 1$ bound $C(k) \le \sqrt{2}/(k-1)!$, and `HardyExample.lean` establishes positivity and sharpness of `hardyOptimalConstant k` for all $k \ge 1$ together with the exact $k = 1$ constant $C(1) = 1$ and minimizer $u(x) = -x \ln x$ (`example4_hardy_k1`).

## Paper-to-Module Map

| Source location (`Final_arxiv_valid.tex`) | Content | Lean module & declarations |
| :--- | :--- | :--- |
| §1, lines 104–128 (Dirichlet BC, Sobolev inequality, variational infimum) | $H^k_0(0,1)$, Dirichlet BC, Rayleigh quotient, $\Lambda(k,\rho)$ | `Defs.lean`: `dirichletBC`, `InH1k0`, `sobolevRayleighQuotient`, `invOptimalConstant`, `optimalConstant` |
| §1, line 122 & §2, line 253 | Equivalence with canonical Sobolev space $W^{k,2}_0(0,1)$ | `SobolevForward.lean`, `SobolevEquiv.lean`: `inH1k0_of_wkp0`, `exists_wkp0_of_inH1k0`, `inH1k0_iff_exists_wkp0`, `norm_iteratedGradient_wkp0_eq` |
| §1, lines 131–143 (Theorem 1) | Main weighted Sobolev theorem & unique positive eigenpair | `MainTheorem.lean`: `sobolev_inequality`, `theorem1_weighted_sobolev`, `invOptimalConstant_eq_sqrt_of_positive_eigenpair` |
| §1, lines 147–151 ($\mu$ identity) | $k$-fold integration by parts and $\mu = \int_0^1 (u^{(k)})^2$ | `Defs.lean`: `integral_iteratedDeriv_mul_polyharmonicBVP`, `integral_iteratedDeriv_sq_of_eigenpair` |
| §1, lines 153–214 ($u^{(k)}$ formula, $A\mathbf{u}=\mu\mathbf{b}$, $1/\mu$, $k=1,2$) | Cauchy repeated integral, Vandermonde invertibility, BVP uniqueness, explicit $1/\mu$ | `ExplicitSolver.lean`: `cauchyKernelIntegral`, `polyharmonicMatrix`, `det_polyharmonicMatrix_ne_zero`, `isPolyharmonicBVP_unique`, `isPolyharmonicBVP_iteratedDeriv_k`, `polyharmonicMatrix_mulVec_init_eq_mu_mul`, `inv_mu_explicit_eq`, `inv_mu_k1_eq`, `inv_mu_k2_eq` |
| §1, lines 217–221 (Example 1) | Constant weight $\rho \equiv 1$, $u(x) = x^k(1-x)^k$, $\mu = (2k)!(2k+1)!/(k!)^2$ | `Examples.lean`: `ex1Eigenfunction`, `ex1Eigenvalue`, `example1_constant_weight` |
| §1, lines 223–226 (Example 2) | Indicator weight $\rho = (b-a)^{-1}\chi_{[a,b]}$ at $k=1$, $\mu = \frac{12}{4(2a+b)-3(a+b)^2}$ | `Examples.lean`: `intervalAvgWeight`, `example2_indicator_weight_k1` |
| §1, lines 228–242 (Example 3) | Pointwise Kalyabin inequality ($\rho = \delta(x-a)$) & Boggio Green kernel | `Example3Pointwise.lean`: `boggioGreenKernel_inH1k0`, `boggioGreenKernel_self`, `example3_kalyabin_pointwise`; `Example3Boggio.lean`: `H_corr`, `ex3Minimizer`, `boggioGreenKernel_eq_H_corr`, `example3_paper_H_not_continuous_at_k2` |
| §1, lines 243–248 (Example 4) | Hardy weight $\rho(x) = 1/x^k$, general bound, and sharp $k=1$ estimate ($u = -x\ln x$) | `HardyGeneral.lean`: `hardy_weight_integrableOn`, `hardy_inequality_general`; `HardyExample.lean`: `hardyOptimalConstant`, `hardyOptimalConstant_pos`, `hardyOptimalConstant_sharp`, `hardyMinimizer`, `hardy_inequality_k1`, `example4_hardy_k1` |
| §2, lines 253–262 | Existence of constrained minimizer and Euler–Lagrange equation | `VariationalMinimizer.lean`: `exists_weighted_sobolev_minimizer`; `EulerLagrange.lean`: `eigenpair_of_variational_minimizer`, `existsUnique_positive_eigenpair` |
| §2, lines 266–277 & 295–301 (Lemma 1) | Maximum principle for $(-1)^k w^{(2k)} = f \ge 0$ via Rolle & Boggio kernel | `RolleZeros.lean`: `rolle_maximal_interval_vanish`, `boggioGreenKernel_pos`; `MaximumPrinciple.lean`: `polyharmonic_green_repr`, `lemma1_polyharmonic_pos_or_zero`, `polyharmonic_comparison` |
| §2, lines 279–293 | Sign-definiteness and $\pm v$ classification of minimizers | `MainTheorem.lean`: `minimizer_constant_sign_and_eq_eigenfunction` |

## Canonical Carriers

- **Domain & Sobolev carrier**: `(0, 1)` is modeled as `unitIntervalOpen : TopologicalSpace.Opens ℝ`, and `InH1k0 k u` is proven equivalent (`inH1k0_iff_exists_wkp0`) to the canonical Sobolev space `TauCeti.Wkp0 volume unitIntervalOpen 2 k`, bridged via `PaperLib.Analysis.Sobolev.ContinuousBoundary` and `TauCeti`'s absolutely continuous interval integration lemmas.
- **Root re-export module**: `Papers/arxiv_2605_25637.lean` publicly re-exports all 14 modules.

## Formalization Notes

Compiled source checked: `Final_arxiv_valid.tex` (`arXiv:2605.25637`, *On a class of sharp Sobolev type estimates with weights* by Raul Hindov and Evgeniy Lokharu; `SOURCE_LICENSE.txt` records unversioned `arXiv ID: 2605.25637` with publication date `2026-06-01` and no separate `arxiv_metadata.json`).

### 1. Missing alternating sign `(-1)^{k-1-m}` in Example 3 (`Final_arxiv_valid.tex`, lines 234–242)

- **Source location**: Section 1, Example 3 ($\rho(x) = \delta(x - a)$), `Final_arxiv_valid.tex`, lines 234–242 (`arXiv:2605.25637`).
- **Discrepancy**: The source gives the piecewise minimizer for the pointwise estimate at $a \in (0, 1)$ as
  $$u(x) = \begin{cases} (1 - a)^k x^k H(1 - x, 1 - a), & x \in [0, a], \\ a^k (1 - x)^k H(x, a), & x \in [a, 1], \end{cases}$$
  with
  $$H(x, a) = \sum_{n=0}^{k-1} x^n \sum_{m=0}^n \binom{2k-1}{m} \binom{k-1+n-m}{n-m} a^{k-1-m}.$$
  For $k \ge 2$, the factor $a^{k-1-m}$ omits the alternating sign $(-1)^{k-1-m}$ arising in the Boggio Green-function expansion. Without that sign, the two piecewise expressions fail to agree at $x = a$ for $k \ge 2$, so the resulting piecewise function is discontinuous at $x = a$ and does not lie in $H^k_0(0, 1)$.
- **Lean counterexample**: In `Papers/arxiv_2605_25637/Example3Boggio.lean`, `H_paper` encodes the printed formula and `Papers.arxiv_2605_25637.example3_paper_H_not_continuous_at_k2` proves at $k = 2$, $a = 1/3 \in (0, 1)$:
  - left branch value at $x = 1/3$: `(1 - 1/3)^2 * (1/3)^2 * H_paper 2 (1 - 1/3) (1 - 1/3) = 128 / 729`,
  - right branch value at $x = 1/3$: `(1/3)^2 * (1 - 1/3)^2 * H_paper 2 (1/3) (1/3) = 56 / 729`,
  - hence `(1 - a)^2 * a^2 * H_paper 2 (1 - a) (1 - a) ≠ a^2 * (1 - a)^2 * H_paper 2 a a`.
- **Repaired statement**: Replacing $a^{k-1-m}$ with $(-a)^{k-1-m}$ yields `Papers.arxiv_2605_25637.H_corr`:
  $$H_{\mathrm{corr}}(x, a) = \sum_{n=0}^{k-1} x^n \sum_{m=0}^n \binom{2k-1}{m} \binom{k-1+n-m}{n-m} (-a)^{k-1-m}.$$
  In `Example3Boggio.lean`, `boggioGreenKernel_eq_H_corr` proves `(2k - 1)! * boggioGreenKernel k x a = ex3Minimizer k a x` globally for all $k \ge 1$ and $x, a \in \mathbb{R}$, and `example3_paper_H_not_continuous_at_k2` verifies that both branches of `H_corr` match at `16 / 729 = 6 * boggioGreenKernel 2 (1/3) (1/3)`. In `Example3Pointwise.lean`, `boggioGreenKernel_inH1k0` and `example3_kalyabin_pointwise` prove that `x ↦ boggioGreenKernel k x a` belongs to $H^k_0(0, 1)$ and saturates Kalyabin's sharp pointwise inequality.
