# Convergence of Sparse Square-Summable NLFT (`arXiv:2606.06661v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Sergey A. Denisov, *Convergence of sparse square-summable NLFT* (`arXiv:2606.06661v2`, submitted `2026-06-08`, updated `2026-06-09`).

## Formalization Notes

Source: Sergey A. Denisov, *Convergence of sparse square-summable NLFT*, `arXiv:2606.06661v2` (submitted `2026-06-08`, updated `2026-06-09`), compiled text in `NLFT-sparse-corrected.tex` (lines 1–468 up to `\end{document}`).
===

None.

## Source & Attribution

- **Title**: *Convergence of sparse square-summable NLFT*
- **Author(s)**: Sergey A. Denisov
- **Copyright**: Copyright © 2026 Sergey A. Denisov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06661 (`arXiv:2606.06661`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All theorems, propositions, lemmas, corollaries, and definitions in the compiled paper (`NLFT-sparse-corrected.tex`, lines 1–468 up to `\end{document}`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Definitions & Matrix Recursions** (`Defs.lean`): Compactly supported truncations $F^{\langle N\rangle}$, star involution $f^{(*)}(z) = \overline{f(\bar{z}^{-1})}$, $\mathrm{SU}(1,1)$ and $\mathrm{SU}(2)$ transfer matrices and NLFTs, unnormalized transfer recursion $Y_n$, bilateral splitting, and lacunary sparse sequences ($n_{j+1}/n_j \ge q \ge 2$, $n_0 = 1$).
2. **$L^2(\mathbb{T}, m)$ Orthogonality & Stabilization** (`L2Orthogonality.lean`): Polynomial realizations $\alpha_j, \beta_j$, disjoint Fourier support blocks, Pythagorean $L^2$ bounds (Lemma 1.2), Fourier coefficient stabilization (Lemma 1.3), Carleson partial-sum convergence, and $L^\infty(\mathbb{T}, m)$ unboundedness for $\ell^2 \setminus \ell^1$ data.
3. **Almost-Everywhere Convergence** (`AeConvergence.lean`): Convergence of normalizing products and almost-everywhere convergence of $\mathrm{SU}(1,1)$ (Corollary 1.4) and $\mathrm{SU}(2)$ (Corollary 1.6) NLFTs on `UnitAddCircle` and `Circle`.
4. **$L^p(\mathbb{T}, m)$ Convergence for $p \in [2, \infty)$** (`SubBlockLpBounds.lean`, `LpConvergence.lean`): Residue-class sub-block decomposition modulo $\mu$, binomial Fourier orthogonality, discrete Gronwall $L^{2\ell}$ estimates, and $L^p(\mathbb{T}, m)$ convergence of one-sided (Theorem 1.1) and two-sided bilateral sparse $\mathrm{SU}(1,1)$ NLFTs.
5. **Orthogonal Polynomials on the Unit Circle** (`OpucBridge.lean`, `OpucLpMeasure.lean`): Exact correspondence between OPUC, Wall polynomials, Verblunsky coefficients, and $\mathrm{SU}(1,1)$ NLFT; almost-everywhere convergence of $\phi_n^*(z,\sigma)$ and $\Phi_n^*(z,\sigma)$ (Corollary 1.5); uniform $L^p$ bounds on Bernstein–Szegő densities via Khrushchev's inequality; weak-$L^2$ sequential compactness and moment identification proving $d\sigma = w\,dm$ with $w \in L^p(\mathbb{T}, m)$ and $L^p(\mathbb{T}, m)$ convergence of $\{\phi_n^*\}$ and $\{\Phi_n^*\}$ (Theorem 1.7).

## Module Map

- `Papers/arxiv_2606_06661.lean`: Top-level umbrella importing all modules below.
- `Papers/arxiv_2606_06661/Defs.lean`: Truncations, star involution, $\mathrm{SU}(1,1)$ / $\mathrm{SU}(2)$ / unnormalized transfer products, bilateral factorization, and lacunary sparse sequences.
- `Papers/arxiv_2606_06661/L2Orthogonality.lean`: Polynomial recursions, disjoint Fourier blocks, $L^2(\mathbb{T}, m)$ orthogonality, Fourier stabilization, and $L^\infty$ unboundedness sharpness.
- `Papers/arxiv_2606_06661/AeConvergence.lean`: Normalizing products and almost-everywhere convergence for sparse $\mathrm{SU}(1,1)$ and $\mathrm{SU}(2)$ NLFTs.
- `Papers/arxiv_2606_06661/SubBlockLpBounds.lean`: Residue-class sub-block partitioning, binomial orthogonality, and uniform $L^{2\ell}$ bounds.
- `Papers/arxiv_2606_06661/LpConvergence.lean`: $L^p(\mathbb{T}, m)$ convergence (`2 ≤ p < ∞`) for one-sided and bilateral sparse $\mathrm{SU}(1,1)$ NLFTs.
- `Papers/arxiv_2606_06661/OpucBridge.lean`: OPUC–NLFT bridge, almost-everywhere convergence of $\phi_n^*$ and $\Phi_n^*$, and uniform $L^p$ bounds on Bernstein–Szegő densities.
- `Papers/arxiv_2606_06661/OpucLpMeasure.lean`: Weak-$L^2$ compactness, absolute continuity $d\sigma = w\,dm$ with $w \in L^p(\mathbb{T}, m)$, and $L^p(\mathbb{T}, m)$ convergence of $\phi_n^*$ and $\Phi_n^*$.
- `PaperLib/Analysis/OrthogonalPolynomials/BernsteinSzego.lean`: Supporting unit-circle Haar measure, orthonormal OPUC, Wall polynomials, Khrushchev identities, and Bernstein–Szegő approximations.
