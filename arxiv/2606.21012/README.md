# Asynchronous Multi-Channel USF: Modified CRT for Modulo Unfolding

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ruiming Guo and Ayush Bhandari, *Asynchronous Multi-Channel USF: Modified CRT for Modulo Unfolding* (`arXiv:2606.21012v1`, 2026).

## Source & Attribution

- **Title**: *Asynchronous Multi-Channel USF: Modified CRT for Modulo Unfolding*
- **Author(s)**: Ruiming Guo, Ayush Bhandari
- **Copyright**: Copyright © 2026 Ruiming Guo, Ayush Bhandari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.21012 (`arXiv:2606.21012v1`); arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem and definition in this formalization is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Section 4 (`Experimental Validation`) reports empirical simulation benchmarks (`Table 1` and `Fig. 4`) for randomly generated signals; these numerical simulation tables are not mathematical theorems and are outside the formal theorem scope.

## Module Structure

- [`Papers/arxiv_2606_21012.lean`](Papers/arxiv_2606_21012/): root export module for `Papers.arxiv_2606_21012`.
- [`Defs.lean`](Papers/arxiv_2606_21012/Defs.lean): centered modulo operator $\mathscr{M}_\lambda$, integer folding index $\gamma$, sample decomposition $x = \mathscr{M}_\lambda(x) + 2\lambda\gamma$, complete-graph incidence matrix $\mathbf{B} \in \mathbb{Z}^{\binom{L}{2} \times L}$, finite $\ell_\infty$ norm, multi-channel architecture, and constrained integer program objective (`(1)`–`(5)`, `(10)`–`(13)`).
- [`Smoothness.lean`](Papers/arxiv_2606_21012/Smoothness.lean): matrix row-sum norm $\|\mathbf{B}\|_\infty = 2$, frame center offset $T_c^n$ and pairwise spread $t_c^n$ bounds, integral representation of offset perturbations $\eta_l^n$, and the band-limited graph smoothness bound $\|\mathbf{B}\mathbf{g}_n\|_{\ell_\infty} \le \Omega t_c^n \|g\|_{L_\infty}$ (`(6)`–`(9)`).
- [`Recovery.lean`](Papers/arxiv_2606_21012/Recovery.lean): dynamic-range residue box $[-\Gamma_l, \Gamma_l]$ (`(12)`), pairwise coprime product divisibility (`(10)`, `(16)`), deviation identity (`(14)`), uniqueness of the constrained integer minimizer and exact sample reconstruction (`thm:1`, `(13)`–`(17)`), dynamic-range monotonicity under channel addition (`R1`), quantized-measurement robustness (`R3`), and pairwise look-up congruence (`R4`).
- [`Interpolation.lean`](Papers/arxiv_2606_21012/Interpolation.lean): end-to-end band-limited sample recovery theorems (`thm:1`), sampling-period $T$ invariance (`R2`), Section 3 two-stage multi-coset high-resolution linear interpolation with quadratic $C^2$ and $\Omega$-band-limited error bounds, and a concrete joint non-vacuity and genuine modulo-folding witness on $g(t) = 9\,\mathrm{sinc}(t)$.

## Reusable Library Modules

- [`PaperLib/Analysis/Fourier/BernsteinInequality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Fourier/BernsteinInequality.lean): Riesz trigonometric interpolation formula and sharp Bernstein derivative inequalities $|f^{(N)}(x)| \le \sigma^N \|f\|_{L_\infty}$ for continuous $\sigma$-band-limited functions.
