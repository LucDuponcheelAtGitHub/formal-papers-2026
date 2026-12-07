# Some Eigenvalue Inequalities for the Schrödinger Operator on Integer Lattices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Wentao Liu, *"Some Eigenvalue Inequalities for the Schrödinger Operator on Integer Lattices"* (`arXiv:2601.10523v1`).

## Source & Attribution

- **Title**: *Some Eigenvalue Inequalities for the Schrödinger Operator on Integer Lattices*
- **Author(s)**: Wentao Liu
- **Copyright**: Copyright © 2026 Wentao Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10523 (`arXiv:2601.10523v1`, submitted 2026-01-15); arXiv `math.SP` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, and theorems in the compiled source `On_Schodinger_Equation.tex` (`arXiv:2601.10523v1`) with zero `sorry`s:

- **Section 1 & Section 3 (`Theorems 1.1–1.4`)**:
  - Yang's first type inequality (`yang_first_inequality`, eq. (1.1))
  - Yang's second type inequality (`yang_second_inequality`, eq. (1.2))
  - Hile–Protter type inequality (`hile_protter_inequality`, eq. (1.3)) for non-degenerate steps $\lambda_{k-1} < \lambda_k$ in $\mathbb{R}$, together with the unconditional $\mathbb{R}_{\ge 0}^\infty$ version (`hile_protter_inequality_ennreal`) covering degenerate spectra $\lambda_{k-1} = \lambda_k$ where $\lambda_{k-1}/(\lambda_k - \lambda_{k-1}) = +\infty$
  - Payne–Pólya–Weinberger (PPW) type inequality (`payne_polya_weinberger_inequality`, eq. (1.4))
  - Constant-density ($\rho \equiv 1$) specializations (`*_unit_density`)
- **Section 2 (`Proposition 2.1`, `Definition 2.2`, `Lemma 2.3`)**:
  - Normalized graph Laplacian $\Delta$, carré du champ $\Gamma(f, g)$ and $\Gamma(f)$, Leibniz rules, discrete Green's formula (`greens_formula_tsum` and `greens_formula_finset`) on finitely supported functions, and coordinate gradient identities (`latticeGradEnergy_coord_sum_tsum`, `sum_carreDuChampBilin_coord_sq_le_tsum`, and finite-box variants) on $\mathbb{Z}^n$
- **Section 3 (`Proposition` and eq. (3.1)–(3.17))**:
  - Spectral commutator identity $2b_{ij} = (\lambda_i - \lambda_j)a_{ij}$, orthogonalized trial functions $\phi_i$, Rayleigh quotient bound, numerator identity with edge-gradient correction $I_g(u_i)$, Cauchy–Schwarz/Bessel bound, and single-mode Yang/Hile–Protter estimates

*(Indexing note: the paper indexes $N = |\Omega|$ eigenvalues as $0 < \lambda_1 \le \cdots \le \lambda_N$ and sums over $1 \le i \le k$; the Lean development uses 0-based `Fin Ω.card` indices $0 \le i < |\Omega|$ so `schrodingerEigenvalue ... ⟨k, hk⟩` corresponds to $\lambda_{k+1}$ and `i : Fin k` sums over indices $0, \dots, k - 1$.)*

## Formalization Notes

None.

## Files

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2601_10523.lean](Papers/arxiv_2601_10523/) | Top-level umbrella module exporting the formalization |
| [GraphCalculus.lean](Papers/arxiv_2601_10523/GraphCalculus.lean) | Graph Laplacian, carré du champ, Green's formula, and $\mathbb{Z}^n$ coordinate identities |
| [SchrodingerSpectrum.lean](Papers/arxiv_2601_10523/SchrodingerSpectrum.lean) | Weighted space $\ell^2(\Omega, \rho)$, self-adjoint operator $\widetilde{H}$, spectrum, and Rayleigh bound |
| [KeyEstimates.lean](Papers/arxiv_2601_10523/KeyEstimates.lean) | Commutator identity, trial functions $\phi_i$, numerator identity, Bessel bound, and mode estimates |
| [EigenvalueInequalities.lean](Papers/arxiv_2601_10523/EigenvalueInequalities.lean) | Theorems 1.1–1.4 and constant-density ($\rho \equiv 1$) corollaries |
| [SpectralWitnesses.lean](Papers/arxiv_2601_10523/SpectralWitnesses.lean) | Monotone-spectrum eigenvector identification and $\mathbb{Z}^2$ non-vacuity witnesses |
