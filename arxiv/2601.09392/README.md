# The Wanted Extension of Fujii and Tsurumaru's Formula for the Spectral Radius of the Bell–CHSH Operator

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source file: `Fujii-Tsurumaru-v3-aXv.tex` (`arXiv:2601.09392v3`).

### 1. Missing Factor of `2` in the $3 \times 3$ Involution Example (Section 2, lines 329–333)

- **Source location**: `Fujii-Tsurumaru-v3-aXv.tex`, Section 2, lines 329–333.
- **Note**: The source defines
  $$A = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & -1 \end{pmatrix}, \qquad B = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 2x - 1 & \sqrt{x(1-x)} \\ 0 & \sqrt{x(1-x)} & 1 - 2x \end{pmatrix}$$
  and states that $B$ is involutive and $\sigma(A + B) = \{-2\sqrt{x}, 2\sqrt{x}, 2\}$ for $x = 0.01$. With off-diagonal entries $\sqrt{x(1-x)}$, however, the $(2,2)$ and $(3,3)$ entries of $B^2$ equal $(2x-1)^2 + x(1-x) = 1 - 3x(1-x) \ne 1$ for $x \in (0, 1)$, so $B^2 \ne I$. Replacing the off-diagonal entries $\sqrt{x(1-x)}$ by $2\sqrt{x(1-x)}$ yields $(2x-1)^2 + 4x(1-x) = 1$, making $B$ a selfadjoint involution with $\sigma(A + B) = \{-2\sqrt{x}, 2\sqrt{x}, 2\}$ (at $x = 0.01 = 1/100$, $\sigma(A + B) = \{-1/5, 1/5, 2\}$, where $2$ is closer to $\sqrt{2}$ than $\pm 1/5$, whereas $(\pm 1/5)^2 = 1/25$ is closer to $2$ than $2^2 = 4$).
- **Lean formalization (`Papers.arxiv_2601_09392.BellChsh`)**:
  - Counterexample to the literal matrix being an involution: `not_closenessSubtletyLiteralB_mul_self`.
  - Repaired involution and spectrum: `closenessSubtletyB_mul_self`, `spectrum_real_closenessSubtlety_add`, `closenessSubtlety_two_closer_to_sqrt_two`, and `closenessSubtlety_one_fifth_sq_closer_to_two`.

### 2. Sign of the Angle-Difference Condition for $\sqrt{2} \in (0, \lambda_1)$ (Section 4, line 795)

- **Source location**: `Fujii-Tsurumaru-v3-aXv.tex`, Section 4, line 795.
- **Note**: For $\omega, \theta \in (0, \pi)$ and $\lambda_1 = 2|\sin((\theta - \omega)/2)|$, the remark on line 795 writes
  $$\sqrt{2} \in (0, \lambda_1) \iff \theta - \omega \in (-\pi/2, \pi/2).$$
  Since $2|\sin((\theta - \omega)/2)| > \sqrt{2} \iff |\sin((\theta - \omega)/2)| > \sqrt{2}/2$, for $\theta - \omega \in (-\pi, \pi)$ this inequality holds when $|\theta - \omega| > \pi/2$, i.e.,
  $$\sqrt{2} \in (0, \lambda_1) \iff \theta - \omega \in (-\pi, -\pi/2) \cup (\pi/2, \pi).$$
  For example, at $\omega = \theta = \pi/2$, $\theta - \omega = 0 \in (-\pi/2, \pi/2)$, whereas $\lambda_1 = 0 < \sqrt{2}$.
- **Lean formalization (`Papers.arxiv_2601_09392.TwoAngleFiniteSection`)**:
  - Counterexample at $\omega = \theta = \pi/2$: `not_sqrt_two_mem_Ioo_zero_blockGapInner_pi_div_two`.
  - Repaired equivalence: `sqrt_two_mem_Ioo_zero_blockGapInner_iff`.

### 3. Interval Orientation and Boundary Inequality in the Section 5 Remark (Section 5, lines 902–905)

- **Source location**: `Fujii-Tsurumaru-v3-aXv.tex`, Section 5, lines 902–905.
- **Note**: For $\omega, \theta \in (0, \pi)$, $s = \sin\theta$, $\delta = \sin\omega$, $c = \cos\theta$, and $\gamma = \cos\omega$, lines 902–905 write
  $$s \le \delta \iff \theta \in (0, \omega] \cup [\pi - \omega, \pi) \iff c - \gamma \notin \sigma(T(\tilde{a})),$$
  $$s > \delta \iff \theta \in (\omega, \pi - \omega) \iff c - \gamma \in \sigma(T(\tilde{a})).$$
  Two minor boundary issues arise:
  1. When $\omega \in (\pi/2, \pi)$, $\pi - \omega < \omega$, so $(\omega, \pi - \omega) = \emptyset$ and $(0, \omega] \cup [\pi - \omega, \pi) = (0, \pi)$. For example, at $\omega = 3\pi/4$ and $\theta = \pi/2$, $s = 1 > \sqrt{2}/2 = \delta$, yet $\theta \in (0, \omega] \cup [\pi - \omega, \pi)$ and $\theta \notin (\omega, \pi - \omega)$. In general, $\omega$ and $\pi - \omega$ must be replaced by $\min(\omega, \pi - \omega)$ and $\max(\omega, \pi - \omega)$.
  2. At the boundary $s = \delta$ ($\theta \in \{\omega, \pi - \omega\}$), $\lambda_1 = \sqrt{(c - \gamma)^2 + (s - \delta)^2} = |c - \gamma|$, so $c - \gamma = \pm\lambda_1 \in [-\lambda_2, -\lambda_1] \cup [\lambda_1, \lambda_2] = \sigma(T(\tilde{a}))$. For example, at $\omega = \theta = \pi/4$, $s = \delta$ yet $c - \gamma = 0 \in \sigma(T(\tilde{a}))$. Thus $c - \gamma \notin \sigma(T(\tilde{a})) \iff s < \delta$, and $c - \gamma \in \sigma(T(\tilde{a})) \iff s \ge \delta$ (while Theorem 9 remains valid for $s \le \delta$ vs. $s > \delta$ because at $s = \delta$, $c - \gamma = \pm\lambda_1 \in \sigma(A + B)$ as well).
- **Lean formalization (`Papers.arxiv_2601_09392.TwoConstantAngles`)**:
  - Counterexamples: `not_sin_le_sin_of_three_pi_div_four_pi_div_two` ($\omega = 3\pi/4, \theta = \pi/2$) and `cos_sub_cos_mem_spectrum_real_blockToeplitzTildeA_pi_div_four` ($\omega = \theta = \pi/4$).
  - Repaired equivalences: `sin_le_sin_iff_mem_Ioc_union_Ico`, `sin_lt_sin_iff_not_mem_spectrum_real_blockToeplitzTildeA`, and `sin_le_sin_iff_mem_spectrum_real_blockToeplitzTildeA`.

### 4. Missing Absolute Value on $\sin(\theta + \omega)$ in Theorem 10 for $\pi/2 \le \omega < \pi$ (Section 5, line 933)

- **Source location**: `Fujii-Tsurumaru-v3-aXv.tex`, Section 5, Theorem 10, line 933.
- **Note**: For $\pi/2 \le \omega < \pi$ and $3\pi/2 - \omega \le \theta < \pi$, line 933 writes
  $$\varrho([A, B]) = 2\sin(\theta + \omega).$$
  In this regime $\theta + \omega \in [3\pi/2, 2\pi)$, so $\sin(\theta + \omega) < 0$, whereas the spectral radius $\varrho([A, B])$ is nonnegative. Specifically, $\varrho([A, B]) = 2|\sin(\theta + \omega)| = -2\sin(\theta + \omega)$. For example, at $\omega = \theta = 3\pi/4$, $\theta + \omega = 3\pi/2$, so $2\sin(\theta + \omega) = -2$ whereas $\varrho([A, B]) = 2$.
- **Lean formalization (`Papers.arxiv_2601_09392.TwoConstantAngles`)**:
  - Counterexample at $\omega = \theta = 3\pi/4$: `not_spectralRadius_commutator_constTwoAngle_eq_two_sin_of_ge_pi_div_two`.
  - Repaired piecewise formula: `spectralRadius_commutator_constTwoAngle_of_ge_pi_div_two`.

## Source & Attribution

- **Title**: *The wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH operator*
- **Authors**: Albrecht Böttcher, Ilya M. Spitkovsky
- **Copyright**: Copyright (c) 2026 Albrecht Böttcher, Ilya M. Spitkovsky
- **Source**: `arXiv:2601.09392v3` (<https://arxiv.org/abs/2601.09392>, primary LaTeX source `Fujii-Tsurumaru-v3-aXv.tex`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (see Section 5 of the legal code).
- **Adaptation & non-endorsement**: This Lean 4 formalization is an AI-generated adaptation translating the mathematical definitions, theorem statements, and proofs of the source paper into Lean 4; no endorsement by the original authors is implied.
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

This formalization covers Sections 1–5 of `arXiv:2601.09392v3` unconditionally under standard Lean axioms on canonical Hilbert-space and Toeplitz carriers (`HilbertTensor`, `ℓ²(ℕ, ℂ)`, `TauCeti.HardySpace`, `TauCeti.continuousToeplitz`, `ContinuousLinearMap.blockOp`), with all declarations scoped inside `namespace Papers.arxiv_2601_09392`.

## Module Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2601_09392.OneShiftedOperators` | Preliminaries & §3–§4 setup | Angle reflections, one-shifted involution pairs $A, B$ on `ℓ²(ℕ, ℂ)`, finite sections $P_n T P_n$, tridiagonal cosine Toeplitz operator $T(2s\cos\phi)$ |
| `Papers.arxiv_2601_09392.FiniteSectionConvergence` | §3–§4 finite-section tool | Self-adjoint finite-section Hausdorff spectral convergence for compact perturbations $T = T_0 + K$ on `ℓ²(ℕ, ℂ)` with involutive section reversal and boundary spillover control |
| `Papers.arxiv_2601_09392.BellChsh` | §1–§2 | Dimension-independent Bell–CHSH spectral radius formula, Tsirelson's $2\sqrt{2}$ bound, commutator spectral radius formula, $3 \times 3$ closeness-to-$\sqrt{2}$ vs. closeness-to-$2$ counterexample |
| `Papers.arxiv_2601_09392.SingleAngleOneShifted` | §3 | Outlier eigenvalue equation, spectrum of constant-angle one-shifted pairs, Fujii–Tsurumaru commutator spectral radius formula, finite-section Hausdorff convergence for convergent angles, rational outlier example $(\omega, \theta) = (\pi/2, \arccos(-4/5))$, $\omega = \pi/2$ outlier regime |
| `Papers.arxiv_2601_09392.BlockToeplitzSymbol` | §4 (, lines 648–696) | Gap endpoints $\lambda_1, \lambda_2$ and strict ordering, $2 \times 2$ block Toeplitz operators $T(a)$ and $T(\tilde{a})$, compact perturbation decomposition $A + B = T(a) + K$ |
| `Papers.arxiv_2601_09392.BlockToeplitzSpectrum` | §4 (, lines 697–765) | Essential and full spectra of $T(a)$ and $T(\tilde{a})$ |
| `Papers.arxiv_2601_09392.TwoAngleFiniteSection` | §4 (, lines 684–845) | Finite-section limit spectrum $\Lambda = \sigma(A+B) \cup \sigma(T(\tilde{a}))$ and Hausdorff convergence (, Eq. 8), commutator spectral radius bounds and exact formulas |
| `Papers.arxiv_2601_09392.TwoConstantAngles` | §5 (, lines 846–967) | Non-membership $c - \gamma \notin \sigma(A(\omega) + B(\theta))$, exact spectrum $\sigma(A(\omega) + B(\theta))$, discrete eigenvalues $\{0, 2\}$, complete six-regime commutator spectral radius formula |
| `Papers.arxiv_2601_09392` | Root export | Re-exports all eight modules |
