# Formalization of `arXiv:2610.06728`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Konstantinos Bampouras, *Failure of Nehari's Theorem for Multiplicative
Hankel Forms in Schatten Classes II* (`arXiv:2610.06728`), proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) across the full Section 1 Bohr correspondence and
Section 2 analytic, Schatten-norm, and $H^1$-duality proof.

## Source & Attribution

- **Title**: *Failure of Nehari's Theorem for Multiplicative Hankel Forms in Schatten Classes II*
- **Author(s)**: Konstantinos Bampouras
- **Copyright**: Copyright © 2026 Konstantinos Bampouras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.06728v1 (`arXiv:2610.06728v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, intermediate estimates, duality arguments,
and main theorems in `TorusSchatten.tex` (`arXiv:2610.06728`) under
standard Lean axioms:

- **Product tori, Hardy spaces, and Hankel operators** (`Defs.lean`): normalized product Haar
  probability measures `torusHaar ι` on $\mathbb{T}^\iota$, monomial characters `torusChar`,
  Fourier coefficients `torusFourierCoeff` / `lpFourierCoeff`, Hardy spaces `HardyLpSpace ι p` and
  `HardySpace ι`, Hankel operators `IsHankelOperator`, bounded-symbol operators `hankelOfLInf`, and
  bounded-symbol solvability `AdmitsBoundedSymbol` (including $\|\Ha_\psi\| \le \|\psi\|_{L^\infty}$
  via `norm_hankelOfLInf_le`).
- **Bohr correspondence and $H^2$ Brevig–Perfekt duality** (`BohrAndNehari.lean`): prime-exponent
  multiplicativity `bohrExponent_mul`, identification of multiplicative Hankel forms on
  $\ell^2(\mathbb{N}_+)$ with Hankel forms on $H^2(\mathbb{T}^\infty)$
  (`inner_hankel_bohrIso_eq_multHankelForm`), isometric finite-torus embeddings `liftHardy` /
  `liftHankelOp`, and the constant-free Brevig–Perfekt duality inequality on finite tori
  (`brevigPerfekt_duality_of_finite`, `brevigPerfekt_duality`) proved via the open mapping theorem
  and tensor-power amplification.
- **$H^1(\mathbb{T}^n)$ Fejér approximation and duality (equation (2))** (`H1Duality.lean`):
  analytic Fejér means `fejerApprox` in $H^2(\mathbb{T}^n)$, $L^1$-convergence
  `tendsto_fejerApprox_L1`, and the full $H^1(\mathbb{T}^n)$ Brevig–Perfekt duality inequality
  `brevigPerfekt_duality_H1`.
- **Schatten block decomposition** (`HankelBlockNorm.lean`): moments of $L$ and $F$, pairing
  $\langle F_t, \phi_t \rangle = 1 + t^2$ (`inner_bampourasPhitHardy_bampourasFtHardy`),
  orthonormal subset products `bampourasE`, explicit rank-one block decomposition of $\Ha_{\phi_t}$
  (`hankelOfLInf_bampourasPhit_eq_sum_rankOne`), and the exact Schatten $p$-norm
  $\|\Ha_{\phi_t}\|_{S^p}^p = 1 + t^{2p} + (2^m - 2)t^p$
  (`gauge_schatten_hankelOfLInf_bampourasPhit_toReal_rpow`).
- **Auxiliary integrals and Mellin amplification** (`AuxiliaryIntegral.lean`): identity
  $\|F_t\|_{L^1} = 1 + t^2 - \int D_\eta(t|F|)\,dm_{mN}$ (`integral_bampourasFt_norm_eq`),
  upper bounds $|D_\eta(u)| \le |\eta|u^2$ (`abs_bampourasD_le`) and the quartic small-$u$ bound
  (equation (6)) $|D_\eta(u)| \le 12\eta^2 u^4$ (`abs_bampourasD_le_of_le`) via a holomorphic
  square root, Mellin inequality (equations (4)–(7), `bampourasI_mul_moment_le`), Cauchy–Schwarz
  lower bounds (equations (9)–(11)), and existence of $\eta \in (0, 1/6)$ with
  $I_\kappa(\eta) > 0$ (`exists_eta_bampourasI_pos`).
- **Main theorems** (`MainTheorem.lean`): $L^1$ duality lower bound (equation (3),
  `integral_bampourasFt_ge`), $\kappa$-th moment bound (equation (8),
  `integral_bampourasL_rpow_le`), fourth-moment bound `two_sub_inv_le_two_rpow`
  ($2 - 1/N \le 2^{4/p}$), Theorem 1 on $H^2(\mathbb{T}^\infty)$ (`thm_main`), and its
  multiplicative Hankel form corollary on $\ell^2(\mathbb{N}_+)$ (`thm_main_multiplicative`).

## Module Map

| File | Description |
|:--- |:--- |
| [Papers/arxiv-2610.06728.lean](Papers/arxiv_2610_06728/) | Top-level export module re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2610_06728/Defs.lean) | Product tori, Hardy spaces, Hankel operators, Bohr map, test functions |
| [BohrAndNehari.lean](Papers/arxiv_2610_06728/BohrAndNehari.lean) | Bohr equivalence, Haar product lifts, $H^2$ Brevig–Perfekt duality |
| [H1Duality.lean](Papers/arxiv_2610_06728/H1Duality.lean) | Multidimensional Fejér approximation and $H^1(\mathbb{T}^n)$ duality |
| [HankelBlockNorm.lean](Papers/arxiv_2610_06728/HankelBlockNorm.lean) | Block decomposition and exact Schatten $p$-norm of $\Ha_{\phi_t}$ |
| [AuxiliaryIntegral.lean](Papers/arxiv_2610_06728/AuxiliaryIntegral.lean) | $D_\eta$ bounds, Mellin integral amplification, positivity of $I_\kappa(\eta)$ |
| [MainTheorem.lean](Papers/arxiv_2610_06728/MainTheorem.lean) | Limits $m \to \infty$, $\kappa \to 4^-$, $N \to \infty$, and Theorem 1 |
