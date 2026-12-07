# Symplectic $\mathcal{H}_2$ Model Reduction for High-Dimensional Linear Quantum Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alfio Borzì and Guofeng Zhang, *Symplectic $\mathcal{H}_2$ Model Reduction for High-Dimensional Linear Quantum Systems* (`arXiv:2605.07152v1`, `QIRKAv11.tex`).

## Formalization Notes

The notes below record two minor mathematical discrepancies identified in the compiled LaTeX source of Alfio Borzì and Guofeng Zhang, *Symplectic $\mathcal{H}_2$ Model Reduction for High-Dimensional Linear Quantum Systems* (`arXiv:2605.07152v1`, `QIRKAv11.tex`), together with executable Lean counterexamples and amended statements in [`Errata.lean`](Papers/arxiv_2605_07152/Errata.lean).

### 1. Sign in the Transpose Intertwining Identity (Section 3.1, Eq. 15)

- **Source location**: `QIRKAv11.tex`, Section 3.1 (`\label{eq:useful_identity}`, line 518), `arXiv:2605.07152v1`.
- **Note**: With $U := J_r^{-1} V^\top J_n$, the preprint states
  $$V J_r = J_n^\top U^\top.$$
  Because $J_n^\top = -J_n$, $J_r^\top = -J_r$, and $J_r^{-1} = -J_r$, transposing $U$ gives
  $$U^\top = J_n^\top V (J_r^{-1})^\top = (-J_n) V J_r,$$
  and multiplying on the left by $J_n^\top = -J_n$ yields
  $$J_n^\top U^\top = (-J_n)(-J_n V J_r) = J_n^2 V J_r = -V J_r.$$
  Thus the exact identity is $V J_r = J_n U^\top = -J_n^\top U^\top$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2605_07152.erratum1_counterexample` constructs $V = I_2 \in \mathbb{R}^{2 \times 2}$ ($n = r = 1$), which satisfies $V^\top J_1 V = J_1$ and $U = I_2$, and proves $V J_1 \ne J_1^\top U^\top$.
  - `Papers.arxiv_2605_07152.erratum1_repaired` (and `self_mul_sympJ_eq`, `self_mul_sympJ_eq_neg_transpose` in `SymplecticStructure.lean`) proves $V J_r = J_n U^\top = -J_n^\top U^\top$ for all $n, r \in \mathbb{N}$ and all $V \in \mathbb{R}^{2n \times 2r}$.

### 2. Full Column Rank of $W$ vs. Nonsingularity of $W^\top J_n W$ (Section 3.1, lines 611 and 621)

- **Source location**: `QIRKAv11.tex`, Section 3.1 (lines 611 and 621), `arXiv:2605.07152v1`.
- **Note**: For $W \in \mathbb{R}^{2n \times 2r}$, line 611 states that "$W^\top J_n W$ is nonsingular; equivalently, $W$ is of full column rank," and line 621 states "Assume that $W$ has full column rank. Then $S = W^\top J_n W$ is nonsingular." While nonsingularity of $S = W^\top J_n W$ always implies that $W$ has full column rank, the converse holds only when $r = n$ (or $r = 0$). Whenever $1 \le r < n$, $\mathbb{R}^{2n}$ admits $2r$-dimensional isotropic subspaces on which the symplectic form vanishes identically, so a basis matrix $W \in \mathbb{R}^{2n \times 2r}$ of full column rank $2r$ can satisfy $W^\top J_n W = 0$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2605_07152.erratum2_counterexample` constructs $W_{\mathrm{iso}} = [e_1, e_3] \in \mathbb{R}^{4 \times 2}$ ($n = 2, r = 1$) with orthonormal columns ($W_{\mathrm{iso}}^\top W_{\mathrm{iso}} = I_2$, hence full column rank) and proves $W_{\mathrm{iso}}^\top J_2 W_{\mathrm{iso}} = 0$ is singular.
  - `Papers.arxiv_2605_07152.erratum2_converse` proves the sharp unconditional implication: for all $n, r \in \mathbb{N}$, nonsingularity of $W^\top J_n W$ implies full column rank of $W$.
  - `Papers.arxiv_2605_07152.erratum2_square_iff` proves that the equivalence holds when $r = n$.

## Source & Attribution

- **Title**: *Symplectic $\mathcal{H}_2$ Model Reduction for High-Dimensional Linear Quantum Systems*
- **Author(s)**: Alfo Borzi, Guofeng Zhang
- **Copyright**: Copyright © 2026 Alfo Borzi, Guofeng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07152 (`arXiv:2605.07152v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical vs. empirical scope**: The formalization covers all mathematical definitions, algebraic identities, structural properties, interpolation conditions, algorithm invariants, and analytical benchmark constructions in Sections 1–6 of `arXiv:2605.07152v1`. Floating-point numerical experiments, plots, and runtime benchmarks in Sections 4–6 are empirical computational studies and are not formalized as symbolic claims, while the analytical full-port dilation theorems and a concrete non-degenerate $(n = 2, m = 1, r = 1)$ joint witness are formally proved.

## Module Overview

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`SymplecticStructure.lean`](Papers/arxiv_2605_07152/SymplecticStructure.lean) | Sections 1, 2.1, 3.1, 4 (Details 1–2) | Canonical symplectic matrices $J_k = I_k \otimes J_2$, symplectic trial/test bases ($V^\top J_n V = J_r$, $U = J_r^{-1} V^\top J_n$, $U V = I_{2r}$), skew-symmetric Schur block-diagonalization, symplectic normalization $T^\top S T = J_r$, and symplectic Gram–Schmidt conjugate pairing |
| [`H2NormAndKrylov.lean`](Papers/arxiv_2605_07152/H2NormAndKrylov.lean) | Sections 2, 3, 4 | Quantum transfer matrices $\Xi_G(s) = C(sI - A)^{-1}B + D$, feedthrough cancellation ($D_r = D$), continuous Lyapunov Gramians, $\mathcal{H}_2$ norms and Plancherel–Lyapunov trace identities, Petrov–Galerkin tangential and Hermite interpolation, cyclic tangential pools, and complex-shift real-basis simultaneous interpolation |
| [`PhysicalRealizability.lean`](Papers/arxiv_2605_07152/PhysicalRealizability.lean) | Sections 2.2, 3.1, 4 | Physical realizability (PR) identities and residuals $\mathcal{R}_1, \mathcal{R}_2, \mathcal{R}_3$, structural defects $\Delta_{\mathrm{symp}}, \Delta_{\mathrm{left}}, \Delta_{\mathrm{PR},j}$, feedthrough invertibility, $(J_m, J_m)$-allpass unitarity on $i\mathbb{R}$, Hamiltonian-dissipative drift parametrization, PR quadrature template, and Lemma 3.1 (PR preservation under symplectic projection) |
| [`Errata.lean`](Papers/arxiv_2605_07152/Errata.lean) | Section 3.1 (Eq. 15; lines 611 & 621) | Executable counterexamples and sharp amended theorems for two sign/rank discrepancies in `arXiv:2605.07152v1` (see `## Formalization Notes`) |
| [`QIRKA.lean`](Papers/arxiv_2605_07152/QIRKA.lean) | Section 4 (Algorithm 1, Details 1–5) | Hurwitz eigenvalue negativity and mirror-shift invertibility, lexicographic upper-half-plane pole sorting ($\mathrm{Im}(\lambda_i) \ge 0$), $J_n$-re-orthogonalization pass, relative shift change stopping criterion, and single-step and multi-step structure/interpolation preservation for Q-IRKA |
| [`Benchmarks.lean`](Papers/arxiv_2605_07152/Benchmarks.lean) | Sections 5, 6 | Low-channel port-Hamiltonian full-port dilation, algebraic drift simplification, Bosonic Kitaev–Majorana chain Hamiltonian and PR realization, and a concrete $(n = 2, m = 1, r = 1)$ joint non-vacuity witness |
