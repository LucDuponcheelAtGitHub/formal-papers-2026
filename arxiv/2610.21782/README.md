# Quantum-Compatible Riemannian Conjugate Gradient for Ground-State Preparation (`arXiv:2610.21782v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quantum-compatible Riemannian conjugate gradient for ground-state preparation*
- **Author(s)**: Andres Arcia-Lopez, Marek Gluza, Yudai Suzuki, Cyrus Mostajeran
- **Copyright**: Copyright © 2026 Andres Arcia-Lopez, Marek Gluza, Yudai Suzuki, Cyrus Mostajeran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21782 (`arXiv:2610.21782v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

This directory formalizes the mathematical definitions, geometric derivations, algorithmic
properties, product-formula error estimates, and primitive-query complexity bounds from
`main.tex` (`arXiv:2610.21782v1`). All declarations live in
`namespace Papers.arxiv_2610_21782` and are proved with zero `sorry`s entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two minor discrepancies in the preprint are documented with standard-Lean-axiom witnesses and
repaired formulations in [Formalization Notes](#formalization-notes):
1. The $j = k$ branch of Eq. (30) (`main.tex`, line 290) after relabeling
   $\gamma_k \mapsto \gamma_k / \sqrt{\mu_k}$.
2. The asymptotic error order of the Trotterized higher-order QCGD product formula in Appendix B.2
   (`main.tex`, lines 562 and 591–608), which is $O(\mu)$ in general (verified via a 2D Hadamard
   counterexample including a non-degenerate Pauli-$X$ witness), $O(\mu^2)$ when prepared projectors
   commute, and unconditionally repaired to $O(\mu^{3/2})$ via symmetric Strang splitting and
   $O(\mu^2)$ via a four-stage third-order Strang composition.

Empirical Qrisp state-vector simulation tables, plots, and gate-count benchmarks on $L \in \{10,
\dots, 20\}$ qubits (Section 3.2–3.3 tables/figures and Section 4 discussion) are numerical
experiments rather than mathematical theorems; the underlying Heisenberg Hamiltonian, singlet/HVA
initializations, 20-point $[0, 0.5]$ / 400-pair parameter grids, normalized excess-energy metrics,
ground-state fidelity, and Algorithm 1 & 2 monotonicity/dominance properties are formalized in full.

## Module Map

- [`../arxiv_2610_21782.lean`](Papers/arxiv_2610_21782/): Root umbrella importing all leaf modules.
- [`Defs.lean`](Papers/arxiv_2610_21782/Defs.lean): Unitary manifold $\mathcal{U}(N)$, Hilbert--Schmidt inner product,
  Riemannian energy gradient, group-commutator and golden-ratio product formulas, DB-QITE and QCGD
  recursions, Strang/third-order Strang repairs, 1D Heisenberg Hamiltonian, singlet and HVA states,
  and excess-energy/fidelity metrics.
- [`RiemannianGradient.lean`](Papers/arxiv_2610_21782/RiemannianGradient.lean): Lie-algebra and tangent-space bridges
  (`Matrix.matrixLieSubmodule`, `Matrix.matrixTangentSpace`), global-phase invariance, Appendix A
  Riemannian gradient and uniqueness proof, geodesic retraction and exact-line-search orthogonality,
  parallel transport, variational ground-state bound, ITE convergence, and Heisenberg model
  Hermiticity/commutation/normalization properties.
- [`AlgorithmProperties.lean`](Papers/arxiv_2610_21782/AlgorithmProperties.lean): CGD search-direction expansion $W_k =
  -[H, \phi_k]$, phase relabeling and Eq. (30) discrepancy witness, global-phase omission
  identities, $k=0$ / $\mu=0$ / $\gamma_k=0$ reductions, finite-grid energy dominance, and iterative
  grid-argmin monotonicity for Algorithms 1 and 2.
- [`QueryComplexity.lean`](Papers/arxiv_2610_21782/QueryComplexity.lean): `CircuitExpr` syntax tree and evaluation bridges to
  DB-QITE and QCGD recursions, affine and cumulative-sum recurrences, all 12 closed-form primitive
  query counts, `Asymptotics.IsTheta` / `Asymptotics.IsBigO` growth rates ($3^k$, $5^k$,
  $(2+\sqrt{5})^k$, $(3+\sqrt{10})^k$), and strict ordering of growth bases.
- [`ExponentialTaylor.lean`](Papers/arxiv_2610_21782/ExponentialTaylor.lean): Operator-norm Taylor remainder estimates for
  `NormedSpace.exp` and third-/fourth-order list-product exponential expansions.
- [`ProductFormulas.lean`](Papers/arxiv_2610_21782/ProductFormulas.lean): $O(\mu^{3/2})$ error bounds for the group
  commutator, DB-QITE, and leading-order Trotterized QCGD, plus $O(\mu^2)$ error bounds for the
  un-Trotterized golden-ratio commutator formula.
- [`HigherOrderQCGD.lean`](Papers/arxiv_2610_21782/HigherOrderQCGD.lean): $O(\mu)$ unconditional bound and $O(\mu^2)$
  commuting bound for Appendix B.2 Trotterized QCGD, plus the 2D Hadamard counterexample refuting
  $o(\mu)$ and $O(\mu^p)$ ($p > 1$) for arbitrary Hermitian $H$ (and Pauli-$X$ spectral-gap
  witness).
- [`ProductFormulaRepairs.lean`](Papers/arxiv_2610_21782/ProductFormulaRepairs.lean): Unconditional $O(\mu^{3/2})$ symmetric
  Strang and $O(\mu^2)$ four-stage third-order Strang repairs of Appendix B.2.
- [Formalization Notes](#formalization-notes): Detailed comparison, disproofs, and repairs for
  Eq. (30) and the Appendix B.2 Trotterized higher-order QCGD product formula.

## Formalization Notes

This document records statement discrepancies identified between the compiled LaTeX source
`main.tex` (`arXiv:2610.21782v1`) and exact mathematical
statements in the Lean 4 formalization, together with standard-Lean-axiom counterexamples and
repaired formulations.

---

### 1. Eq. (30): $j = k$ branch of the relabeled phase coefficient $\theta_j$

- **Source location**: Section 3.1, Eq. (30) (`main.tex`, line 290; `arXiv:2610.21782v1`).
- **Source statement**: After relabeling $\gamma_k \mapsto \gamma_k / \sqrt{\mu_k}$, Eq. (30) writes
  $$\theta_j = \sqrt{\mu_k} c_j = \begin{cases} \prod_{i=j+1}^k \gamma_i & 0 \le j \le k - 1, \\ 1 & j = k, \end{cases}$$
  with the convention $\theta_j = 0$ at $\mu_k = 0$ for $0 \le j \le k$.
- **Discrepancy**: Because $c_k = 1$ in Eq. (25) (`main.tex`, line 270), the un-relabeled angle
  $\sqrt{\mu_k} c_k$ evaluates to $\sqrt{\mu_k}$ rather than $1$. Indeed, Eq. (31) (`main.tex`,
  line 295) immediately uses $e^{i\sqrt{\mu_k}\psi_k}$ for the $j = k$ factor while writing
  $\theta_{k-1}, \dots, \theta_0$ for $0 \le j \le k - 1$.
- **Formal witness**: `Papers.arxiv_2610_21782.literal_eq290_branch_discrepancy`
  (`Papers/arxiv_2610_21782/AlgorithmProperties.lean`) exhibits $\mu_k = 4$, $k = 1$, $j = 1$ where
  `qcgdThetaRaw 4 γ 1 1 = 2 ≠ 1` under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- **Repair**: `Papers.arxiv_2610_21782.qcgdTheta` (`Papers/arxiv_2610_21782/Defs.lean`) sets
  $\theta_k = \sqrt{\mu_k}$ for $\mu_k \neq 0$ (and $0$ at $\mu_k = 0$). Exact equivalence with
  `qcgdThetaRaw` under $\gamma_k \mapsto \gamma_k / \sqrt{\mu_k}$ is proved for all $\mu_k \ge 0$ in
  `qcgdTheta_relabel` and `qcgdTheta_relabel_nonneg`, and applied in
  `qcgdStepWithParams_eq_qcgdStepUnitary_qcgdThetaRaw`
  (`Papers/arxiv_2610_21782/AlgorithmProperties.lean`).

---

### 2. Appendix B.2: Approximation order of Trotterized higher-order QCGD

- **Source location**: Appendix B.2 ("Higher-Order QCGD", `main.tex`, lines 562 and 591–608;
  `arXiv:2610.21782v1`).
- **Source statement**: Appendix B.2 first writes the six-factor golden-ratio commutator expansion
  with $\phi = (\sqrt{5} - 1)/2$ for $e^{-\mu [H, \phi_k]}$ at order $O(\mu^2)$ (`main.tex`,
  lines 591–597), and then applies first-order Trotterization to each exponential of
  $\phi_k = \sum_{j=0}^k c_j \psi_j$ using descending/ascending reflection products
  $\prod_{j=k}^0 e^{i\alpha c_j \psi_j}$ and $\prod_{j=0}^k e^{-i\alpha c_j \psi_j}$, asserting the
  resulting Trotterized step reduces the error to $O(\mu^2)$ (`main.tex`, lines 562 and 602–608).
- **Discrepancy**: While the un-Trotterized six-factor formula (`higherOrderCommutator_qcgdPhi_isBigO`
  in `Papers/arxiv_2610_21782/ProductFormulas.lean`) holds unconditionally to $O(\mu^2)$, the
  asymmetric first-order Trotterization of noncommuting projectors $\psi_j$ introduces a linear-in-$\mu$
  commutator residual proportional to $(1 + \phi)[\psi_0, \psi_1]$ at order $O(\alpha^2) = O(\mu)$.
  Consequently:
  1. Unconditionally, `higherOrderQcgdFullStep` approximates $e^{-\mu [H, \phi_k]}$ to order
     $O(\mu)$ (`higherOrderQcgdFullStep_isBigO_mu` in `Papers/arxiv_2610_21782/HigherOrderQCGD.lean`).
  2. When the prepared projectors pairwise commute, it equals `higherOrderCommutator` identically
     and achieves $O(\mu^2)$ (`higherOrderQcgdFullStep_eq_higherOrderCommutator_of_commute` and
     `higherOrderQcgdFullStep_isBigO_mu_sq_of_commute`).
  3. On noncommuting projectors, $o(\mu)$, $O(\mu^{3/2})$, and $O(\mu^2)$ all fail.
- **Formal counterexample (standard Lean axioms only)**: In
  `Papers/arxiv_2610_21782/HigherOrderQCGD.lean`, for **any** $2 \times 2$ Hermitian Hamiltonian $H$,
  $\rho_0 = |0\rangle\langle 0|$, $U_0 = I$, $U_1 = H_2$ (the $2 \times 2$ Hadamard matrix), and
  $\gamma \equiv 1$, the $(0, 1)$ entry of the step difference equals $-\frac{1+\phi}{2}\mu +
  O(\mu^{3/2})$ (`higherOrderQcgdFullStep_counterexample_entry`), refuting $o(\mu)$
  (`higherOrderQcgdFullStep_not_isLittleO_mu`), $O(\mu^p)$ for every $p > 1$
  (`higherOrderQcgdFullStep_not_isBigO_rpow`), $O(\mu^{3/2})$
  (`higherOrderQcgdFullStep_not_isBigO_mu_rpow_three_halves`), and $O(\mu^2)$
  (`higherOrderQcgdFullStep_not_isBigO_mu_sq`). An explicit non-degenerate physical witness with
  Pauli-$X$ Hamiltonian $H$ (`H ≠ 0`, `groundStateEnergy H hH = -1`, unique ground state, nonzero
  overlap with $|0\rangle$) is verified in `higherOrderQcgdFullStep_nondegenerate_counterexample`.
- **Repairs**: Two time-reversible reflection-product replacements are constructed in
  `Papers/arxiv_2610_21782/Defs.lean` and proved unconditionally in
  `Papers/arxiv_2610_21782/ProductFormulaRepairs.lean`:
  1. **Symmetric Strang splitting (`O(μ^{3/2})`)**: `strangReflectionProd` approximates
     $e^{i\alpha\phi_k}$ to $O(\alpha^3)$ (`strangReflectionProd_sub_exp_isBigO`), yielding an
     unconditional $O(\mu^{3/2})$ step error (`strangHigherOrderQcgdStepUnitary_isBigO`,
     `strangHigherOrderQcgdStepUnitary_qcgdPhi_isBigO`).
  2. **Four-stage third-order Strang composition (`O(μ^2)`)**: `thirdOrderReflectionProd` composes
     four symmetric Strang stages with rational weights $(-1, 1/2, 2/3, 5/6)$ satisfying
     $\sum w_m = 1$ and $\sum w_m^3 = 0$, approximating $e^{i\alpha\phi_k}$ to $O(\alpha^4)$
     (`thirdOrderReflectionProd_sub_exp_isBigO`) and unconditionally restoring the claimed
     $O(\mu^2)$ order (`thirdOrderQcgdStepUnitary_isBigO`,
     `thirdOrderQcgdStepUnitary_qcgdPhi_isBigO`).
