# Improved Lattice-Packing Bounds in Small Dimensions (`arXiv:2610.35830v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nina Zubrilina, *Improved lattice-packing bounds in small dimensions* (`arXiv:2610.35830v1`).

## Source & Attribution

- **Title**: *Improved lattice-packing bounds in small dimensions*
- **Author(s)**: Nina Zubrilina
- **Copyright**: Copyright © 2026 Nina Zubrilina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.35830 (`arXiv:2610.35830v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, inequalities, and theorems in Sections 1–3 of `arXiv:2610.35830v1` (`main.tex`), together with the exact rational polynomial certificate verification pipeline, even/odd parity reductions, Machin's rational bounds for $\pi$, concrete certificate instantiations in every dimension $n \ge 2$, and the dimension-$10$ Mordell comparison inequality from Section 4 ($\pi^5 / (120 \cdot 2^{35/8}) < 0.122903$). All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **External certificate data**: The 82 floating-point-seeded rational certificate files referenced via an external GitHub link in Section 3 and summarized in Table 1 (Section 4) are not included in the arXiv LaTeX source bundle; accordingly, Table 1's per-dimension floating-point numerical entries are not re-evaluated from external data files, while the exact rational verifier `LaguerreCertificate.IsValid` and its end-to-end packing-density theorems are proved in full generality and instantiated on the explicit family `linearLaguerreCertificate n` for all $n \ge 2$.

## Module Overview

All paper-specific declarations live under the namespace `Papers.arxiv_2610_35830`:

- [`Papers/arxiv_2610_35830.lean`](Papers/arxiv_2610_35830/): Top-level entry point re-exporting all modules below.
- [`Papers/arxiv_2610_35830/Defs.lean`](Papers/arxiv_2610_35830/Defs.lean): Lattice point density $\rho(\Lambda)$, optimal Euclidean lattice packing density $\Delta_n^{\mathrm{lat}}$, modulo-$2$ quotient classes $\Lambda / 2\Lambda$ and opposite-pair counts $N_C(t)$, unconditional and conditional Welch pair-counting functions $B(s)$ and $A(a, s)$, and admissible step-weight functions $G$ with class budgets $\kappa(G)$ (Sections 1–2).
- [`Papers/arxiv_2610_35830/ClassBound.lean`](Papers/arxiv_2610_35830/ClassBound.lean): Coset inner-product inequality, Martinet's $\sqrt{2}$ short-pair bound, cross-coherence monotonicity, opposite-pair bounds $N_C(s) \le B(s)$ and $N_C(s) - 1 \le A(a, s)$, uniform class budget bound $\frac{1}{2} \sum_{v \in C} G(|v|) \le \kappa(G)$, and the main modified Cohn–Elkies linear-programming density bound (Section 2, Theorem 1).
- [`Papers/arxiv_2610_35830/MachinPi.lean`](Papers/arxiv_2610_35830/MachinPi.lean): Quadratic and degree-$512$ truncated exponential Taylor bounds, half-integer Gamma parity reductions for $\Delta_n^{\mathrm{lat}}$, and Machin's formula $\pi = 16 \arctan(1/5) - 4 \arctan(1/239)$ with alternating Taylor rational bounds (Section 3).
- [`Papers/arxiv_2610_35830/Certificates.lean`](Papers/arxiv_2610_35830/Certificates.lean): Rational Laguerre certificate structure `LaguerreCertificate`, exact rational coherence and budget arithmetic from squared partition points, radial Laguerre–Gaussian Schwartz scaling and validity bridges, and the concrete valid certificate family `linearLaguerreCertificate` for all $n \ge 2$ (Section 3).
- [`Papers/arxiv_2610_35830/Results.lean`](Papers/arxiv_2610_35830/Results.lean): End-to-end certificate packing-density theorems, even- and odd-dimension rational verification rules, concrete instantiations in dimensions $n \ge 2$, and the dimension-$10$ Mordell comparison bound (Sections 3–4).

Supporting general-purpose theorems on projective and relative Welch coherence bounds, real-part lattice Poisson summation, and radial Laguerre–Gaussian Fourier eigenfunctions are placed in `PaperLib/Geometry/CohnElkies/{WelchBound,PoissonBound,RadialLaguerre}.lean`.
