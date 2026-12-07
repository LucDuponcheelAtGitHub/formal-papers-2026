# Quaternionic Kittaneh Numerical Radius Inequalities (`arXiv:2608.00020v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Mahesh Krishna, *Quaternionic Kittaneh Numerical Radius Inequalities* (`arXiv:2608.00020v4`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All formalizable theorem, proposition, and corollary statements in `arXiv:2608.00020v4` (`KITTANEH.tex`) hold as stated, with the following benign convention clarifications made explicit in Lean 4:

- **Complex inner-product linearity convention (`KITTANEH.tex:95-103`, `ComplexPreliminaries.lean`)**:
  `KITTANEH.tex:95` takes the inner product on $\mathbb{C}^n$ to be linear in the first variable ($\langle x, y \rangle_{\mathrm{first}} = \sum_{r=1}^n x_r \overline{y_r}$), whereas Mathlib's `⟪x, y⟫_ℂ` is conjugate-linear in the first slot and linear in the second. `ComplexPreliminaries.lean` defines `complexInnerFirstLinear x y := ⟪y, x⟫_ℂ` and `complexRayleighFirstLinear T h := complexInnerFirstLinear (T.toEuclideanLin h) h = ⟪h, T.toEuclideanLin h⟫_ℂ`, matching the paper's first-variable-linear Rayleigh quotient $\langle Th, h \rangle$ directly (and coinciding with `Matrix.numericalRange` and `Matrix.numericalRadius`).
- **Left $\mathbb{H}$-action and component regularity (`Theorem 2.4`, `KITTANEH.tex:297-312`, `QuaternionicKittaneh.lean`)**:
  In `quaternionic_kittaneh_hilbert_space`, the compatible left $\mathbb{H}$-module structure (`[Module ℍ Q] [IsScalarTower ℝ ℍ Q] [NormSMulClass ℍ Q]`) on the right $\mathbb{H}$-Hilbert space `Q` is made explicit so that left multiplication by $i, j, k$ (`Quaternion.leftMulCLM`) is defined. Right $\mathbb{H}$-linearity (`IsQuatRightLinear`) is assumed only for `T`, omitting redundant right-linearity hypotheses on the individual components `A, B, C, D`.
- **Quaternification and automatic commutation (`Corollary 2.5`, `KITTANEH.tex:313-328`, `QuaternionicKittaneh.lean`)**:
  In `quaternionic_kittaneh_real_hilbert_space`, the quaternification of the real Hilbert space $\mathcal{H}$ is made explicit as `Quaternion.Extension H`, with `A, B, C, D : H →L[ℝ] H` lifted via `ContinuousLinearMap.quatExtend`. The paper's commutation condition `(ii)` ($iB = Bi, jC = Cj, Dk = kD$) is omitted because it holds automatically for every `quatExtend` (`ContinuousLinearMap.quatExtend_comp_leftMulCLM`).
- **Explicit `0 ≤ R`, `d = 0`, and left-coefficient polynomials (`Problem 4.2`, `KITTANEH.tex:353-360`, `QuaternionicCrouzeix.lean`)**:
  `QuaternionicCrouzeixProblem` explicitly records `0 ≤ R`, includes `d = 0` in `d : ℕ`, and evaluates $\mathbb{H}[z]$ as left-coefficient polynomials `Matrix.quatPolyEval A p = ∑ c_k A^k`. Theorems `quaternionicCrouzeixProblem_iff_pos_dim`, `quaternionicCrouzeixConjectureFour_iff_pos_dim`, `one_le_of_quaternionicCrouzeixBound`, and `quatOpNorm_quatPolyEval_le_of_d_eq_zero` verify that both `0 ≤ R` and `d = 0` are equivalent to the unguarded positive-dimension (`0 < d`) formulation.

### Proof Presentation Notes

- **Noncommutativity in the intermediate matrix Rayleigh expansion (`KITTANEH.tex:225-232`)**:
  In the proof of the main quaternionic Kittaneh inequality (`Theorem 2.1`, `KITTANEH.tex:196`), line 227 writes
  $$\langle h, (A + iB + jC + kD)h \rangle = \langle h, Ah \rangle + i\langle h, Bh \rangle + j\langle h, Ch \rangle + k\langle h, Dh \rangle$$
  for $h = (z_r)_{r=1}^n \in \mathbb{H}^n$. Because quaternion multiplication is noncommutative, $\langle h, iBh \rangle = \sum_{r=1}^n \overline{z_r}\,i\,(Bh)_r$ does not in general equal $i\sum_{r=1}^n \overline{z_r}\,(Bh)_r = i\langle h, Bh \rangle$ when the coordinates $z_r$ do not commute with $i$. The theorem statement itself remains completely valid—indeed, applying the Cartesian decomposition $T = \frac{1}{2}(T + T^*) + \frac{1}{2}(T - T^*)$ into self-adjoint and skew-adjoint right $\mathbb{H}$-linear parts establishes the sharper two-sided bound $\frac{1}{2}\sqrt{\|T^* T + T T^*\|} \le w_{\mathbb{H}}(T) \le \frac{1}{\sqrt{2}}\sqrt{\|T^* T + T T^*\|}$ unconditionally, from which the paper's bound with factor $\frac{1}{2\sqrt{2}}$ follows immediately.

- **Anticommutator vs. commutator in the real symmetric matrix corollary (`Corollary 2.3`, `KITTANEH.tex:281-295`)**:
  In `Corollary 2.3` (`KITTANEH.tex:285`), the source paper assumes $\{B, C\} + \{B, D\} + \{C, D\} = 0$ in order to deduce $\{iB, jC\} + \{iB, kD\} + \{jC, kD\} = 0$. Since $i, j, k$ anticommute ($ij = -ji$), one actually has $\{iB, jC\} = ijBC + jiCB = k[B, C]$ (involving the commutator rather than the anticommutator). Nevertheless, the corollary's conclusion $\frac{1}{2\sqrt{2}}\sqrt{\|T^* T + T T^*\|} \le w_{\mathbb{H}}(T) \le \frac{1}{\sqrt{2}}\sqrt{\|T^* T + T T^*\|}$ holds unconditionally for every $T = A + iB + jC + kD \in M_n(\mathbb{H})$.

## Source & Attribution

- **Title**: *Quaternionic Kittaneh Numerical Radius Inequalities*
- **Author(s)**: K. Mahesh Krishna
- **Copyright**: Copyright © 2026 K. Mahesh Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00020 (`arXiv:2608.00020v4`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, inequalities, theorems, corollaries, and open problems in `arXiv:2608.00020v4` (`KITTANEH.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Complex Numerical Radius & Kittaneh's Norm Chain** (`Papers/arxiv_2608_00020/ComplexPreliminaries.lean`):
   - Reconciles the paper's first-variable-linear inner product (`complexInnerFirstLinear`) and Rayleigh quotient $\langle Th, h \rangle$ (`complexRayleighFirstLinear`) with the canonical `Matrix.numericalRange` and `Matrix.numericalRadius` carriers.
   - Proves Halmos's norm equivalence $\|T\| / 2 \le w_{\mathbb{C}}(T) \le \|T\|$, Kittaneh's 2005 two-sided bounds $\frac{1}{2}\sqrt{\|T^* T + T T^*\|} \le w_{\mathbb{C}}(T) \le \frac{1}{\sqrt{2}}\sqrt{\|T^* T + T T^*\|}$, and Kittaneh's five-term operator-norm refinement chain for all $T \in M_d(\mathbb{C})$.

2. **Quaternionic Kittaneh Numerical Radius Inequalities** (`Papers/arxiv_2608_00020/QuaternionicKittaneh.lean`):
   - Establishes the self-adjoint operator-norm identity $\|T\| = w_{\mathbb{H}}(T)$ and Hermitian polarization bound on $\mathbb{H}^n$, as well as non-convexity of the quaternionic numerical range $W_{\mathbb{H}}(T)$.
   - Proves the symmetrized-square anticommutator identity $T^* T + T T^* = 2(A^2 + B^2 + C^2 + D^2)$ for decompositions $T = A + iB + jC + kD$ satisfying the Hermitian, commutation, and anticommutator conditions, and proves the quaternionic Kittaneh two-sided inequalities
     $$\frac{1}{2\sqrt{2}}\sqrt{\|T^* T + T T^*\|} \le w_{\mathbb{H}}(T) \le \frac{1}{\sqrt{2}}\sqrt{\|T^* T + T T^*\|}$$
     (in fact, the Cartesian decomposition $T = \frac{1}{2}(T + T^*) + \frac{1}{2}(T - T^*)$ yields the sharper unconditional lower constant $\frac{1}{2}$ for all right $\mathbb{H}$-linear operators).
   - Proves the pairwise-anticommuting matrix corollary, the real symmetric matrix corollary via entrywise embedding $M_n(\mathbb{R}) \hookrightarrow M_n(\mathbb{H})$, the general right $\mathbb{H}$-Hilbert space theorem, and the real Hilbert space extension corollary on `Quaternion.Extension H`.

3. **Complex Crouzeix–Palencia Bound & Quaternionic Crouzeix Problem** (`Papers/arxiv_2608_00020/QuaternionicCrouzeix.lean`):
   - Proves the complex matrix Crouzeix–Palencia inequality $\|p(M)\| \le (1 + \sqrt{2}) \sup_{z \in W_{\mathbb{C}}(M)} |p(z)|$ unconditionally for all $d \in \mathbb{N}$, $M \in M_d(\mathbb{C})$, and $p \in \mathbb{C}[z]$.
   - Defines the open `QuaternionicCrouzeixProblem` and `QuaternionicCrouzeixConjectureFour` ($R = 4$) predicates for left-coefficient quaternionic polynomials $p \in \mathbb{H}[z]$, proves equivalence with the positive-dimension unguarded-$R$ formulation, and establishes the implication from $R = 4$, unconditional base cases in dimensions $d = 0$ and $d = 1$, and the lower bound $1 \le R$ for any admissible universal constant.

## Module Layout

- `Papers/arxiv_2608_00020/ComplexPreliminaries.lean`: Section 1 complex numerical radius and Kittaneh bounds.
- `Papers/arxiv_2608_00020/QuaternionicKittaneh.lean`: Section 2 quaternionic Kittaneh theorems and corollaries.
- `Papers/arxiv_2608_00020/QuaternionicCrouzeix.lean`: Section 4 Crouzeix–Palencia bound and Quaternionic Crouzeix Problem.
