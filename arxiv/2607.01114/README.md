# Lanczos Method for QRPA Strength Functions in Atomic Nuclei

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Lanczos Method for QRPA Strength Functions in Atomic Nuclei*
- **Author(s)**: Dong Min Roh, Chao Yang, Jonathan Engel, Matthew L. Dai
- **Copyright**: Copyright © 2026 Dong Min Roh, Chao Yang, Jonathan Engel, Matthew L. Dai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01114 (`arXiv:2607.01114v1`); arXiv physics.comp-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the mathematical framework and theorems of Dong Min Roh, Chao Yang, Jonathan Engel, and Matthew L. Dai in `arXiv:2607.01114v1` (`main.tex`, compiled sections; `%`-commented draft blocks in lines 831–1196 and 1454–1826 are excluded):

1. **FAM Equations, Linear Response, and GMRES Preconditioning (Sections 2.1–2.2, 3.1, 4.1.2)**:
   - Ordered two-quasiparticle index type `QuasiparticlePair ι` ($\mu < \nu$) of cardinality $\binom{|\iota|}{2}$.
   - Equivalence between the componentwise finite-amplitude-method (FAM) equations and the $2n \times 2n$ complex particle-hole linear-response system, fixed-point characterization of iterative FAM updates off bare poles, and invertibility and operator identity of the diagonally preconditioned GMRES linear-response matvec.
2. **Complex Particle-Hole Eigendecomposition and Distributional Dirac-Delta Limit (Section 2.3)**:
   - Complete proof of Theorem 1 (`thm_eigen`): pseudo-unitary spectral decomposition of positive-definite complex particle-hole matrices $H(A, B) \mathcal{U} = \Sigma \mathcal{U} \mathrm{diag}(\Omega, -\Omega)$ with $\Omega_i > 0$, $\mathcal{U}^* \Sigma \mathcal{U} = \Sigma$, $\mathcal{U} \Sigma \mathcal{U}^* = \Sigma$, and $\mathcal{U}^{-1} = \Sigma \mathcal{U}^* \Sigma$.
   - Spectral resolvent factorization $(H(A, B) - \omega_\gamma \Sigma)^{-1}$ for $\gamma \neq 0$, Lorentzian-smeared strength expansion, off-pole pointwise vanishing as $\gamma \to 0^+$, and weak distributional convergence against continuous compactly supported test functions to the signed Dirac measure $\sum_i (|T_i|^2 \delta_{\Omega_i} - |\tilde{T}_i|^2 \delta_{-\Omega_i})$.
3. **Real Casida Dimension Reduction and $K$-Metric Lanczos Method (Sections 2.4, 3.2, 4.1.2)**:
   - Orthogonal involution reduction via $\mathcal{T} = \frac{1}{\sqrt{2}}\bigl(\begin{smallmatrix} I & I \\ I & -I \end{smallmatrix}\bigr)$, positive-definiteness equivalence $H(A, B) > 0 \iff A + B > 0 \wedge A - B > 0$, symplectic and biorthogonality identities, reduced $n \times n$ eigenproblems for $MK$ and $KM$ ($M = A + B$, $K = A - B$), and reduced transition amplitudes via $J$-insertion.
   - $K$-self-adjointness and $K$-positive definiteness of $MK$, $K$-metric Lanczos decomposition initialized at $q_1 = (F^{20} + F^{02}) / \|F^{20} + F^{02}\|_K$, positivity of Ritz values, normalization bridge $X - Y = Z \Theta^{1/4}$ and $X + Y = K Z \Theta^{-1/4}$, full-dimension recovery of the exact Casida eigendecomposition and Lorentzian strength function, axial symmetry-sector Krylov invariance, and exact equivalence of the 5-step matrix-free $MK$ matvec ($6m$ total matvecs for $m$ steps).
4. **Regularization Kernels, Axial Gamow--Teller Sum, and KL Divergence (Sections 4.1.1, 4.2, 4.2.2)**:
   - Nonnegativity, strict positivity, evenness, peak asymptotics, and unit Lebesgue integrals of the Gaussian and Lorentzian regularization kernels; axial Gamow--Teller intrinsic projection reduction $S_0 + 2 S_1$; Gibbs' inequality for discrete KL divergence; vanishing KL divergence on any finite frequency grid when full-dimension Lanczos strength matches the exact linear-response strength; and concrete non-commuting `Fin 2` and `Fin 3` witnesses (including truncated $m = 2 < 3$ Lanczos).

**Scope boundary**: The empirical nuclear-physics simulations, wall-clock runtime measurements, plots, and numerical tables for $^{112}\mathrm{Sn}$ and $^{150}\mathrm{Nd}$ in Section 4.2 (`Figures 2–6`, `Table 1`) are empirical numerical computations outside the formal scope and are represented via abstract finite quasiparticle bases, positive-definite particle-hole matrices, and concrete `Fin 2` and `Fin 3` witnesses.

## Module Organization

### Reusable Library Foundations
- `PaperLib.Analysis.Matrix.ParticleHolePencil` — Complex particle-hole block matrices, signature involution, Hermiticity equivalence, pseudo-unitary spectral decomposition, and resolvent factorization.
- `PaperLib.Analysis.Matrix.ParticleHoleReduction` — Real symmetric Casida reduction, positive-definiteness equivalence, reduced $n \times n$ symplectic/biorthogonality/factorization identities, and `Fin 2` sharpness witnesses.
- `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.MetricLanczos` — $K$-self-adjoint and $K$-positive definite matrices, square and rectangular $K$-metric Lanczos decompositions, Galerkin projection, Ritz-value positivity, happy breakdown, full-dimension eigendecomposition, and existence via $K^{1/2}$-similarity.
- `PaperLib.InformationTheory.Entropy.Shannon` — Canonical discrete Kullback--Leibler divergence `InformationTheory.discreteKLDiv` and Gibbs' inequality reused for spectral grid divergence.

### Paper Formalization (`namespace Papers.arxiv_2607_01114`)
- `Papers.arxiv_2607_01114` — Top-level entry module re-exporting all paper modules.
- `Papers.arxiv_2607_01114.KLDivergence` — Gaussian/Lorentzian kernels, axial Gamow--Teller sum, grid normalization, Gibbs' inequality, and KL divergence characterization.
- `Papers.arxiv_2607_01114.FAMAndLinearResponse` — `QuasiparticlePair`, FAM equations and fixed-point iteration, block linear-response equivalence, GMRES diagonal preconditioner, and spectral/Lorentzian expansions.
- `Papers.arxiv_2607_01114.CasidaReduction` — Real reduced matrices $M = A + B$ and $K = A - B$, Casida reduction, reduced amplitudes, $K$-metric self-adjointness/positivity, and $f_+$-initialized Lanczos Ritz system.
- `Papers.arxiv_2607_01114.LanczosBridge` — Normalization bridge, full-dimension Casida and Lorentzian strength recovery, symmetry-sector Krylov invariance, 5-step $MK$ matvec, $6m$ complexity count, and `Fin 2` witness.
- `Papers.arxiv_2607_01114.ComplexSpectralStrength` — Theorem 1 (`thm_eigen`), resolvent factorization, complex response/strength, distributional Dirac-delta limit, and off-pole decay.
- `Papers.arxiv_2607_01114.LanczosStrengthConvergence` — Real-to-complex amplitude bridge, full-dimension Lanczos strength and KL divergence recovery, and concrete `Fin 3` full and truncated Lanczos witnesses.
