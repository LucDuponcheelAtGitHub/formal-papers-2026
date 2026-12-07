# The Cycle $C_9$ Does Not Admit Uniform Mixing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alison Gray, Pransu Patel, and Isaiah Young**, *"The cycle $C_9$ does not admit uniform mixing"* (`arXiv:2607.28345v1`).

## Formalization Notes

The main theorem of `arXiv:2607.28345v1` — that the cycle graph $C_9$ does not admit uniform mixing at any time $t \in \mathbb{R}$ (`The_cycle_C9_does_not_admit_uniform_mixing.tex`, Section 2, Theorem 2.1, lines 190–192) — holds verbatim and is proved unconditionally in `SimpleGraph.not_hasUniformMixingAt_cycleGraph_nine` and `SimpleGraph.not_hasUniformMixing_cycleGraph_nine`.

Below we record minor typographical and intermediate proof-step discrepancies in Section 2 of `arXiv:2607.28345v1`, together with compiling Lean witnesses and the corresponding repaired intermediate statements.

### 1. Introductory Root-of-Unity Formulas (Section 2, line 158)

- **Source location**: `The_cycle_C9_does_not_admit_uniform_mixing.tex`, Section 2, line 158 (`arXiv:2607.28345v1`).
- **Source text**: *"In this section, $\zeta = \frac{1-3i}{2}$ is the primitive sixth root of unity, which is the same as $-\omega$ (where $\omega = \frac{-1+3i}{2}$ is the primitive third root of unity)."*
- **Note**: The radical $\sqrt{3}$ is omitted in both numerators ($\frac{-1 + \sqrt{3}\,i}{2}$ vs. $\frac{-1 + 3i}{2}$), and throughout the Fourier diagonalization in Section 2 (lines 256–290, where $\omega = \zeta^3$, $\omega^2 = \zeta^6$, $\zeta^{13} = \zeta^4$, and $\zeta^6 = e^{4\pi i/3}$), $\zeta$ denotes the primitive **ninth** root of unity $\exp(2\pi i / 9)$ rather than the primitive sixth root $-\omega = \exp(-i\pi/3)$.
- **Lean witnesses (`Papers.arxiv_2607_28345.SabetiIdeals`)**:
  - `Complex.literal_omega_pow_three_ne_one` proves $((-1 + 3i)/2)^3 \neq 1$.
  - `Complex.literal_zeta_pow_six_ne_one` proves $((1 - 3i)/2)^6 \neq 1$.
  - `Complex.neg_cubeRootUnity_pow_nine_ne_one` proves $(-\omega)^9 \neq 1$ for $\omega = \exp(2\pi i / 3)$.
- **Formalization**: `Complex.cubeRootUnity` defines $\omega = \exp(2\pi i / 3) = (-1 + \sqrt{3}\,i)/2$ (`Complex.cubeRootUnity_eq_alg`), and `Complex.ninthRootUnity` defines $\zeta = \exp(2\pi i / 9)$, satisfying $\zeta^3 = \omega$, $\zeta^6 = \omega^2$, and $\zeta^9 = 1$ (`Complex.ninthRootUnity_pow_three_eq_cubeRootUnity`, `Complex.ninthRootUnity_pow_six_eq_cubeRootUnity_sq`, `Complex.ninthRootUnity_pow_nine`).

### 2. Transposed Schur-Inverse Hadamard Product in the Prose Definition of Type-II Matrix (Section 2, lines 162–170)

- **Source location**: `The_cycle_C9_does_not_admit_uniform_mixing.tex`, Section 2, lines 162–170 (`arXiv:2607.28345v1`).
- **Source text**: Defines an $n \times n$ Type-II matrix $W$ with nonzero entries by $W \circ W^{(-)T} = J$ (line 164) and $W W^{(-)T} = n I$ (line 168), where $W^{(-)}$ is the entrywise Schur inverse $(W^{(-)})_{i, j} = W_{i, j}^{-1}$ and $\circ$ is the entrywise Schur (Hadamard) product.
- **Note**: Because $(W \circ W^{(-)T})_{i, j} = W_{i, j} W_{j, i}^{-1}$, the entrywise identity $W \circ W^{(-)T} = J$ holds only when $W$ is symmetric ($W^T = W$), whereas the standard definition of a Type-II matrix (and the cyclic-$9$-root conversion cited on line 225) satisfies $W \circ W^{(-)} = J$ together with $W W^{(-)T} = n I$. In particular, the non-symmetric $9 \times 9$ circulant complex Hadamard matrices constructed from Sabeti's ideals $C_2^{9,1}, C_2^{9,2}, C_2^{9,4}, C_2^{9,5}$ in Table 2 (lines 229–239) satisfy $W \circ W^{(-)} = J$ and $W W^{(-)T} = 9 I$, but do not satisfy $W \circ W^{(-)T} = J$.
- **Lean witness (`Papers.arxiv_2607_28345.SabetiIdeals`)**:
  - `Matrix.sabeti_c291_witness_isHadamard_and_not_hadamard_schurInv_transpose` constructs the $9 \times 9$ row-circulant matrix $W$ from the unit-modulus cyclic $9$-root in $C_2^{9,1}$ at $(u, v) = (1, \omega^2)$ (Table 2, column $C_2^{9,1}$) and proves `W.IsHadamard`, `W.IsTypeII`, and `W ⊙ W.schurInv = Matrix.of 1`, while `W ⊙ W.schurInvᵀ ≠ Matrix.of 1`.
- **Formalization**: `Matrix.IsTypeII` requires nonzero entries (`W ⊙ W.schurInv = Matrix.of 1` via `Matrix.IsTypeII.hadamard_schurInv`) and `W * W.schurInvᵀ = (Fintype.card n : R) • 1`, with `Matrix.hadamard_schurInv_transpose_of_isSymm` recovering $W \circ W^{(-)T} = J$ whenever $W$ is symmetric.

### 3. Conjugate Symmetric Branch $\sigma = \omega^2$ in the $C_9$ Symmetry Reduction and Global Phase Normalization (Section 2, lines 246–297)

- **Source location**: `The_cycle_C9_does_not_admit_uniform_mixing.tex`, Section 2, lines 246–297 (`arXiv:2607.28345v1`).
- **Source text**:
  1. Line 248: For $\rho \in \{1, \omega, \omega^2\}$ and $\sigma \in \{\omega, \omega^2\}$, from $a_6 = a_3$ ($\rho = 1$), $a_7 = a_2$ ($v = \sigma^2$), and $a_8 = a_1$ ($\sigma v = 1 \implies \sigma^3 = 1$), the proof writes $\sigma^3 = 1 \implies \sigma = \omega$ and substitutes only the $C_2^{9,6}$ branch $(\sigma, v) = (\omega, \omega^2)$.
  2. Lines 252–264: Normalizing the $(0, 0)$-entry of the cyclic-$9$-root Type-II matrix $U_2(\tau)$ to $1$ relates $3 U(\tau)$ to $U_2(\tau)$ up to the unit-modulus scalar phase $\alpha = 3 U(\tau)_{0, 0}$ ($3 U(\tau) = \alpha U_2(\tau)$ rather than $3 U(\tau) = U_2(\tau)$).
  3. Lines 288–290: The right-hand side of $\frac{u\zeta^8}{u\zeta^2}$ writes $\frac{3e^{2i\tau\cos(4\pi/9)}}{3e^{2i\tau\cos(2\pi/9)}}$ in place of $\frac{3e^{2i\tau\cos(2\pi/9)}}{3e^{2i\tau\cos(4\pi/9)}}$, and then replaces $\cos(4\pi/9) - \cos(2\pi/9) = -\sqrt{3}\sin(\pi/9)$ by $+\sqrt{3}\sin(\pi/9)$, so the two sign reversals cancel in line 290 ($e^{4\pi i/3} = e^{2\sqrt{3}i\tau\sin(\pi/9)}$).
- **Lean witness (`Papers.arxiv_2607_28345.SabetiIdeals`)**:
  - `Matrix.sabeti_c293_symmetric_witness` exhibits the unit-modulus cyclic $9$-root in $C_2^{9,3}$ at $(u, v) = (1, \omega)$, proving that its row-circulant matrix is complex Hadamard and symmetric ($a_8 = a_1$, $a_7 = a_2$, $a_6 = a_3$, $a_5 = a_4$) with $\sigma = \omega^2 \neq \omega$.
- **Formalization**: `Matrix.sabetiGenFirstRow_eq_of_isSymm` and `SimpleGraph.normalizedRow_quantumWalk_cycleGraph_nine_cases` retain both symmetric branches $(\sigma = \omega, C_2^{9,6})$ and $(\sigma = \omega^2, C_2^{9,3})$; `SimpleGraph.three_mul_exp_eigenvalue_eq_mul_eval_circulantPoly` tracks $\alpha = 3 U(\tau)_{0,0}$ across modes $k = 0$ and $k = 3$ to deduce $e^{3i\tau} = 1$ ($3\tau \in 2\pi\mathbb{Z}$); and `SimpleGraph.not_hasUniformMixingAt_cycleGraph_nine_of_inSabetiZeroLocus` rules out both branches ($e^{2\sqrt{3}i\tau\sin(\pi/9)} = \zeta^6$ and $\zeta^3$) via `Real.not_exists_int_mul_two_sqrt_three_sin_pi_div_nine_eq_of_not_dvd`.

## Source & Attribution

- **Title**: *The cycle $C_9$ does not admit uniform mixing*
- **Authors**: Alison Gray, Pransu Patel, and Isaiah Young
- **Copyright**: Copyright © 2026 Alison Gray, Pransu Patel, and Isaiah Young (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2607.28345 (`arXiv:2607.28345v1`, `math.CO`, July 30, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source preprint is licensed without warranties of any kind; see Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2607_28345/`, together with this `README.md`, are an AI-generated formalization adapted from `arXiv:2607.28345v1`, translating and formalizing the paper's mathematical definitions, intermediate reductions, and main theorem in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, intermediate proposition, and main theorem of `arXiv:2607.28345v1` is proved unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero conditional or open-conjecture hypotheses:

- **Main Theorem (`SimpleGraph.not_hasUniformMixingAt_cycleGraph_nine`, `SimpleGraph.not_hasUniformMixing_cycleGraph_nine`)**: For every $t \in \mathbb{R}$, the continuous-time quantum walk transition matrix $U(t) = \exp(i t A(C_9))$ on `SimpleGraph.cycleGraph 9` does not satisfy $|U(t)_{u, v}|^2 = 1 / 9$ for all $u, v \in \mathrm{Fin}\, 9$.
- **Self-contained elimination of isolated cyclic $9$-roots (`SimpleGraph.normalizedRow_quantumWalk_cycleGraph_nine_cases`)**: Rather than relying on an external computer-algebra enumeration of the $6{,}642$ isolated cyclic $9$-roots, the formalization proves directly from Fourier Plancherel autocorrelation of the unitary spectrum of $U(t)$ on $C_9$ and an explicit integer polynomial certificate that any uniformly mixing transition matrix on $C_9$ must normalize to one of the two conjugate symmetric candidate rows arising from Sabeti's two-dimensional cyclic $9$-root ideals $C_2^{9,6}$ and $C_2^{9,3}$.
- **Positive benchmark checks (`PaperLib.Combinatorics.SpectralGraph.UniformMixing`)**: The same `SimpleGraph.HasUniformMixing` predicate is verified positively on $K_2$ at $t = \pi/4$, $C_3$ at $t = 2\pi/9$, and $C_4$ at $t = \pi/4$ (and classified on all complete graphs $K_n$ as holding if and only if $1 \le n \le 4$), matching the examples cited in Section 1 of the paper.

## Section-to-Module Mapping

| Paper Section (`arXiv:2607.28345v1`) | Mathematical Content | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (lines 143–156) & Section 2 preliminaries (lines 158–176) | Continuous-time quantum walk uniform mixing, Schur inverse, Jones Type-II matrices, complex Hadamard equivalence, Björck cyclic $n$-roots, Mullin's Lemmas 4.5.2 & 4.7.1, and positive witnesses on $K_2$, $C_3$, $C_4$ | `PaperLib.Combinatorics.SpectralGraph.UniformMixing` | `SimpleGraph.HasUniformMixingAt`, `SimpleGraph.HasUniformMixing`, `Matrix.schurInv`, `Matrix.IsTypeII`, `Matrix.isHadamard_iff_isTypeII_and_norm_eq_one`, `Matrix.IsCyclicRoot`, `Matrix.IsCyclicRoot.isHadamard_rowCirculant`, `Matrix.isCyclicRoot_of_isHadamard_rowCirculant`, `SimpleGraph.hasUniformMixing_cycleGraph_three`, `SimpleGraph.hasUniformMixing_cycleGraph_four` |
| Section 2 (lines 177–255) | Primitive cube root $\omega = e^{2\pi i/3}$, Sabeti's six 2D cyclic $9$-root ideals $C_2^{9,1},\dots,C_2^{9,6}$, $(u,v)$-parameterization, $(\rho,\sigma)$ Type-II first-row table, and $C_9$ symmetry reduction | `Papers.arxiv_2607_28345.SabetiIdeals` | `Complex.cubeRootUnity`, `MvPolynomial.sabetiIdeal`, `MvPolynomial.InSabetiZeroLocus`, `Matrix.sabetiRootVec`, `Matrix.inSabetiZeroLocus_iff_eq_sabetiRootVec`, `Matrix.isCyclicRoot_nine_of_inSabetiZeroLocus`, `Matrix.sabetiGenFirstRow`, `Matrix.sabetiGenFirstRow_eq_of_isSymm`, `Matrix.cyclicRootFirstRow_eq_of_inSabetiZeroLocus_of_isSymm` |
| Section 2 (lines 256–291) | Primitive ninth root $\zeta = e^{2\pi i/9}$, Fourier eigenbasis and eigenvalues $\lambda_k = 2\cos(2\pi k/9)$ of $A(C_9)$, spectral flatness reduction, and representer-polynomial evaluations at $k = 0, 3, 1, 2$ | `Papers.arxiv_2607_28345.FourierSpectrum` | `Complex.ninthRootUnity`, `SimpleGraph.cycleNineEigenvalue`, `SimpleGraph.cycleNineFourierVec`, `SimpleGraph.quantumWalk_cycleGraph_nine_mulVec_cycleNineFourierVec`, `SimpleGraph.three_mul_exp_eigenvalue_eq_mul_eval_circulantPoly`, `SimpleGraph.normalizedRow_quantumWalk_cycleGraph_nine_cases` |
| Section 2 (lines 292–325) | Triple-angle identity at $\pi/9$, integer cubic $8X^3 - 18X + 9$, Rational Root Theorem verification, irrationality of $\sqrt{3}\sin(\pi/9)$, and integer phase-congruence impossibility | `Papers.arxiv_2607_28345.CubicIrrationality` | `Real.sin_pi_div_nine_triple_angle`, `Real.sqrtThreeSinPiDivNine_cubic`, `Polynomial.c9CubicPoly`, `Polynomial.num_dvd_nine_and_den_dvd_eight_of_aeval_c9CubicPoly_eq_zero`, `Polynomial.aeval_rat_c9CubicPoly_ne_zero`, `Real.irrational_sqrt_three_mul_sin_pi_div_nine` |
| Section 2 (Theorem 2.1, lines 190–325) & umbrella | End-to-end assembly of the contradiction and non-existence of uniform mixing on $C_9$ | `Papers.arxiv_2607_28345.UniformMixingNine`, `Papers.arxiv_2607_28345` | `SimpleGraph.exists_inSabetiZeroLocus_of_hasUniformMixingAt_cycleGraph_nine`, `SimpleGraph.not_hasUniformMixingAt_cycleGraph_nine_of_inSabetiZeroLocus`, `SimpleGraph.not_hasUniformMixingAt_cycleGraph_nine`, `SimpleGraph.not_hasUniformMixing_cycleGraph_nine` |
