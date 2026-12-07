# `arxiv-2606.26477`: Algebraic Structures of the Lindblad Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Algebraic structures of the Lindblad equation*
- **Author(s)**: Leonel Bixano, Guillermo López-Alvarez, Victor Alberto Cruz-Barriguete, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos Sandoval-Santana, Alejandro Kunold
- **Copyright**: Copyright © 2026 Leonel Bixano, Guillermo López-Alvarez, Victor Alberto Cruz-Barriguete, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos Sandoval-Santana, Alejandro Kunold (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.26477 (`arXiv:2606.26477v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algebraic identities, structural theorems,
dynamical-semigroup and Kraus-decomposition results, canonical Lie-group exponential and local
Wei--Norman product-of-exponentials parametrizations, Pauli-string recursion relations, and
one-qubit and multi-level transmon results in Sections 2--8 and Appendix A of `arXiv:2606.26477v1`
(`paper-one-002-arxiv.tex`). All results are proved inside
`namespace Papers.arxiv_2606_26477` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Where the source preprint contains minor sign, index, normalization, or truncation discrepancies,
the formalization proves explicit compiling counterexamples to the literal printed expressions
together with repaired versions of the affected theorems and all downstream derivations; see
[Formalization Notes](#formalization-notes) for the full list. The Section 5 product-of-exponentials factorizations are
formalized locally near `t = 0` (`(-ε, ε)`), matching the local validity of canonical coordinates
of the first kind (Wei--Norman) on non-solvable Lie groups. Software implementation remarks about
the external Mathematica notebook and memory-limit benchmarks (Abstract, Sections 1, 6, 8, and 9)
are outside the mathematical scope.

## Module Map

- [Papers/arxiv_2606_26477.lean](Papers/arxiv_2606_26477/): Top-level export module importing all
  formalization components.
- [LindbladSpace.lean](Papers/arxiv_2606_26477/LindbladSpace.lean): Sections 2--4 Liouvillian superoperators (`liouvilleH`,
  `liouvilleL`, `liouvillian`), finite orthonormal Hermitian operator bases (`HermitianBasis`) under
  the Hilbert--Schmidt inner product, matrix units (`matrixUnit`), and column-major Kronecker
  vectorization (`vec_liouvilleH`, repaired `vec_liouvilleL`).
- [StructureConstants.lean](Papers/arxiv_2606_26477/StructureConstants.lean): Sections 4 and 6 Lie (`cConst`, `CMat`),
  Jordan (`bConst`, `BMat`), and combined (`zConst`, `ZMat`) structure constants, four-trace
  factorization into `XMat`, and general Hilbert--Schmidt orthonormality (`trace_XMat_mul_XMat`,
  `XMatBasis`).
- [LiouvillianAlgebra.lean](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean): Section 4 projection of `liouvilleH`,
  `liouvilleL`, and `liouvillian` onto `CMat`, `BMat`, `ZMat`, and `XMat`, identity-element
  reduction, and the unified Hermitian contraction `lambdaMatrix`.
- [AlgebraicStructure.lean](Papers/arxiv_2606_26477/AlgebraicStructure.lean): Section 5 Lie and Jordan commutator relations
  for `CMat`, `BMat`, `ZMat`, `(ZMat).map star`, and `XMat`, quintuple-trace factorization,
  spanning property of `XMat`, and the `(n - 1)`-dimensional unitary Lie subalgebra
  `unitarySubmodule` when `γ = 0`.
- [PauliRecursion.lean](Papers/arxiv_2606_26477/PauliRecursion.lean): Section 6 and Appendix A Kronecker commutator and
  anticommutator identities, structure-constant recursion relations (`cConst_kronecker`,
  `bConst_kronecker`, `zConst_kronecker`, `CMat_kronecker`, `BMat_kronecker`, `ZMat_kronecker`,
  `XMat_kronecker`), one-qubit Pauli basis `pauliBasis1`, and inductive `nq`-qubit Pauli-string
  basis `pauliStringBasis` with base-4 indexing (`pauliDigitsEquiv`) and `XMat` orthonormality.
- [DynamicalMap.lean](Papers/arxiv_2606_26477/DynamicalMap.lean): Sections 2 and 7 exponential quantum dynamical map
  `dynamicalMap`, semigroup composition (`dynamicalMap_add`), Hermiticity and trace preservation,
  master differential equations (`dynamicalMap_apply_hasDerivAt`), and the linear ODE system for
  the `XMat`-basis coordinates `dynamicalMapXCoord` (`dynamicalMapXCoord_hasDerivAt`).
- [QuantumSemigroup.lean](Papers/arxiv_2606_26477/QuantumSemigroup.lean): Sections 2 and 5 bridge to
  `PaperLib.Analysis.OperatorSpace.LindbladGenerator`: identification `dynamicalMap_eq_superopExp`,
  GKLS spectral diagonalization `liouvillian_eq_gklsGenerator` and `isQDSGenerator_liouvillian`,
  complete positivity and trace preservation `isCPTP_dynamicalMap`, Kraus decomposition
  `dynamicalMap_exists_kraus` with at most `m^2` operators, global single-exponential Lie-group
  parametrizations (`dynamicalMapMatrix_eq_exp_sum_XMat`,
  `dynamicalMapMatrix_zero_rates_eq_exp_sum_CMat`), and local Wei--Norman product-of-exponentials
  parametrizations near `t = 0` (`dynamicalMapMatrix_eq_prod_exp_XMat`,
  `dynamicalMapMatrix_zero_rates_eq_prod_exp_CMat_of_isHermitian`,
  `dynamicalMapMatrix_zero_rates_eq_prod_exp_CMat`).
- [TransmonExample.lean](Papers/arxiv_2606_26477/TransmonExample.lean): Section 8 multi-level transmon operators built on
  `PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder`, rotating-frame unitary transformation
  and dissipator invariance, explicit `4 × 4` one-qubit Pauli structure constants, repaired
  one-qubit transmon matrices `transmonQubitLambda_eq` and `transmonQubitL_eq_explicit`, and
  equivalence `transmonQubitL_algebraic_eq_direct` between the algebraic and direct methods.
- [Formalization Notes](#formalization-notes): Detailed inventory of the 8 verified source discrepancies with compiling
  counterexamples and repaired theorems.

## Formalization Notes

This file documents minor mathematical discrepancies identified while formalizing Leonel Bixano,
Guillermo López-Alvarez, Victor Alberto Cruz-Barriguete, V. G. Ibarra-Sierra, José Luis Cardoso,
Juan Carlos Sandoval-Santana, and Alejandro Kunold, *Algebraic structures of the Lindblad equation*,
`arXiv:2606.26477v1` (`paper-one-002-arxiv.tex`). In every case,
the printed statement is refuted by an explicit compiling counterexample in
`namespace Papers.arxiv_2606_26477` and replaced by the sharp repaired theorem under standard
Lean axioms.

1. **Section 4, Eq. `eq:LLelementary` (`paper-one-002-arxiv.tex:454`) — reversed Kronecker product order**
   - **Printed statement**: $(L_L)_{i,j} = \frac{1}{2}\sum_{k,l} \gamma_{k,l}(2 A_k^* \otimes A_l - I \otimes A_k^\dagger A_l - A_k^* A_l^\top \otimes I)_{i,j}$ under column-major vectorization `vec(X B Y) = (Y^\top \otimes X) vec(B)`.
   - **Discrepancy**: For $\mathrm{vec}(\rho A_k^\dagger A_l) = ((A_k^\dagger A_l)^\top \otimes I)\mathrm{vec}(\rho)$, the transpose identity gives $(A_k^\dagger A_l)^\top = A_l^\top (A_k^\dagger)^\top = A_l^\top A_k^*$, which does not equal $A_k^* A_l^\top$ in general when $A_k^*$ and $A_l^\top$ do not commute.
   - **Counterexample**: [`Papers.arxiv_2606_26477.erratum_vec_liouvilleL_paper_counterexample`](Papers/arxiv_2606_26477/LindbladSpace.lean) exhibits a $2 \times 2$ intended-domain witness ($\gamma = I_1 \succeq 0$, orthonormal jump operator $A_0 = E_{01}$, and density matrix $\rho = \frac{1}{2} I_2$).
   - **Repaired theorem**: [`Papers.arxiv_2606_26477.vec_liouvilleL`](Papers/arxiv_2606_26477/LindbladSpace.lean) (and [`Papers.arxiv_2606_26477.vec_liouvillian`](Papers/arxiv_2606_26477/LindbladSpace.lean)) with $A_l^\top A_k^* \otimes I$.

2. **Section 4, lines 547, 558, `eq:liouvillefull00` (`line 730`), and `eq:liouville02` (`line 770`) — sign of $L_H$ in the Lie basis**
   - **Printed statement**: $(L_H)_{i,j} = \frac{1}{\hbar} \sum_k H_k c_{k,i,j}$, $L_H = \frac{1}{\hbar} \sum_k H_k C_k$, and the corresponding $+\frac{1}{\hbar} H_p C_p$ and $+\frac{i\sqrt{m}}{\hbar}\sum_p H_p(X_{1,p}-X_{p,1})$ terms in $L$.
   - **Discrepancy**: From $L_H \rho = -\frac{i}{\hbar}[H, \rho]$ (`eq:liouvilleHpart00`), $[h_j, h_k] = i \sum_i c_{j,k,i} h_i$ (`eq:struconst00`), and $(-i)(i) = +1$, projecting $(h_i, L_H h_j)$ gives $c_{i,k,j} = -c_{k,i,j} = -(C_k)_{i,j}$, so $L_H = -\frac{1}{\hbar}\sum_k H_k C_k$ and the $X$-basis term carries $-\frac{i\sqrt{m}}{\hbar}\sum_p H_p(X_{1,p}-X_{p,1})$.
   - **Counterexample**: [`Papers.arxiv_2606_26477.erratum_superopMatrix_liouvilleH_paper_counterexample`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean) on $2 \times 2$ Pauli basis `qubitBasis` with $H = \sigma_x$ and $\hbar = 1$.
   - **Repaired theorems**: [`Papers.arxiv_2606_26477.superopMatrix_liouvilleH_apply`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean), [`Papers.arxiv_2606_26477.superopMatrix_liouvilleH`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean), [`Papers.arxiv_2606_26477.superopMatrix_liouvillian_eq_CMat_BMat_ZMat`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean), and [`Papers.arxiv_2606_26477.superopMatrix_liouvillian_eq_XMat_sum`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean).

3. **Section 4, Eq. `eq:liouvilleLpart01` (`paper-one-002-arxiv.tex:604`) — dummy index typo on $\rho$**
   - **Printed statement**: $L_L \rho(t) = \frac{1}{2}\sum_{j,k,l} \Gamma_{k,l}[2 h_l h_j h_k - \{h_k h_l, h_j\}] \rho_k(t)$.
   - **Discrepancy**: Expanding $\rho(t) = \sum_j \rho_j(t) h_j$, $A_a = \sum_k w_{a,k} h_k$, and $A_b = \sum_l w_{b,l} h_l$ attaches coordinate $\rho_j(t)$ (not $\rho_k(t)$) to $h_j$. Subsequent Eq. `eq:liouvilleLpart03` is derived from the corrected $\rho_j(t)$ expression.
   - **Counterexample**: [`Papers.arxiv_2606_26477.erratum_liouvilleL_dummy_index_paper_counterexample`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean) on the $2 \times 2$ density matrix $\rho = \frac{1}{2}(I + \sigma_y)$.
   - **Repaired theorem**: [`Papers.arxiv_2606_26477.liouvilleL_eq_sum_basis`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean).

4. **Section 4, lines 757 and 761 (`paper-one-002-arxiv.tex:757,761`) — factor of $4$ in $Z_k$ vs. $X_{k,1}$**
   - **Printed statement**: $Z_k = \frac{\sqrt{m}}{2} Z_k Z_1^* = \frac{\sqrt{m}}{2} X_{k,1}$ and $Z_l^* = \frac{\sqrt{m}}{2} Z_1 Z_l^* = \frac{\sqrt{m}}{2} X_{1,l}$.
   - **Discrepancy**: Because $X_{k,l} = \frac{1}{4} Z_k Z_l^*$ (`eq:xdef`), substituting $Z_k Z_1^* = 4 X_{k,1}$ multiplies $\frac{\sqrt{m}}{2}$ by $4$, yielding $Z_k = 2\sqrt{m}\,X_{k,1}$ and $Z_l^* = 2\sqrt{m}\,X_{1,l}$ (which agrees with the coefficients in `eq:liouville02`).
   - **Counterexample**: [`Papers.arxiv_2606_26477.erratum_ZMat_eq_XMat_coeff_paper_counterexample`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean) on the $2 \times 2$ Pauli basis.
   - **Repaired theorems**: [`Papers.arxiv_2606_26477.ZMat_eq_smul_XMat`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean) and [`Papers.arxiv_2606_26477.ZMat_map_star_eq_smul_XMat`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean) (together with [`Papers.arxiv_2606_26477.ZMat_eq_mul_ZMat_star_one`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean)).

5. **Section 4, Eq. `eq:Lambdadef00` (`paper-one-002-arxiv.tex:786-795`) — missing $1/\hbar$ and inverted $i\boldsymbol{H}$ signs in $\boldsymbol{\Lambda}$**
   - **Printed statement**: $\boldsymbol{\Lambda} = \boldsymbol{\Gamma} + \sqrt{m}\bigl[\boldsymbol{e} \otimes (i\boldsymbol{H} - \frac{1}{4}\mathrm{tr}[\boldsymbol{\Gamma}\boldsymbol{Z}]) - (i\boldsymbol{H} + \frac{1}{4}\mathrm{tr}[\boldsymbol{\Gamma}\boldsymbol{Z}]) \otimes \boldsymbol{e}\bigr]$.
   - **Discrepancy**: Matching $L = \sum_{k,l} \Lambda_{k,l} X_{k,l}$ against the corrected Eq. `eq:liouville02` requires dividing $\boldsymbol{H}$ by $\hbar$ and negating both $i\boldsymbol{H}$ terms, giving $\Lambda_{k,l} = \Gamma_{k,l} + \sqrt{m}\bigl[\delta_{k,i_0}(-i H_l/\hbar - \frac{1}{4}\mathrm{tr}[\Gamma Z]_l) + \delta_{l,i_0}(i H_k/\hbar - \frac{1}{4}\mathrm{tr}[\Gamma Z]_k)\bigr]$.
   - **Counterexample**: [`Papers.arxiv_2606_26477.erratum_lambdaMatrix_paper_counterexample`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean) on $2 \times 2$ `qubitBasis` with $\hbar = 2$ and $H = \sigma_x$.
   - **Repaired definition and theorem**: [`Papers.arxiv_2606_26477.lambdaMatrix`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean) and [`Papers.arxiv_2606_26477.superopMatrix_liouvillian_eq_lambdaMatrix`](Papers/arxiv_2606_26477/LiouvillianAlgebra.lean).

6. **Section 5, second Eq. `eq:zdef00` (`paper-one-002-arxiv.tex:1022`) — swap identity for triple traces**
   - **Printed statement**: $\mathrm{tr}[h_i h_{i'} h_k] = -\mathrm{tr}[h_{i'} h_i h_k]$.
   - **Discrepancy**: Taking Hermitian conjugates of $h_i, h_{i'}, h_k$ gives $\mathrm{tr}[h_i h_{i'} h_k] = \overline{\mathrm{tr}[h_{i'} h_i h_k]}$ (conjugate symmetry under swapping the first two indices, not negation; for example, diagonal or identity terms satisfy $\mathrm{tr}[h_0^3] > 0$).
   - **Counterexample**: [`Papers.arxiv_2606_26477.erratum_triple_trace_swap_paper_counterexample`](Papers/arxiv_2606_26477/AlgebraicStructure.lean) for both $1 \times 1$ and $2 \times 2$ Hermitian bases with $h_0 = I / \sqrt{m}$.
   - **Repaired theorem**: [`Papers.arxiv_2606_26477.trace_three_basis_swap12`](Papers/arxiv_2606_26477/AlgebraicStructure.lean) (`(b i * b i' * b k).trace = star (b i' * b i * b k).trace`).

7. **Section 6 (`paper-one-002-arxiv.tex:1201-1216`) — binary vs. base-4 indexing for $n_q$-qubit Pauli strings**
   - **Printed statement**: Writes $i = 1 + \sum_{n=1}^{n_q} 2^{n-1} i_n$ with $i_n \in \{0, 1\}$, $i = 1, \dots, 2^{n_q}$, and $n = 2^{n_q}$ while simultaneously describing $n_q$-qubit operator bases built from the four single-qubit matrices $\{h_1^1, h_2^1, h_3^1, h_4^1\}$.
   - **Discrepancy**: An $n_q$-qubit Hilbert space has dimension $m = 2^{n_q}$, so its Liouville operator space has dimension $n = m^2 = 4^{n_q}$, indexed by base-4 digits $d_r \in \{0, 1, 2, 3\}$ via $i = 1 + \sum_{r=0}^{n_q - 1} 4^r d_r \in \{1, \dots, 4^{n_q}\}$.
   - **Counterexample**: [`Papers.arxiv_2606_26477.erratum_pauli_index_bound_paper_counterexample`](Papers/arxiv_2606_26477/PauliRecursion.lean) already at $n_q = 1$.
   - **Repaired definitions and theorems**: [`Papers.arxiv_2606_26477.pauliDigitsEquiv`](Papers/arxiv_2606_26477/PauliRecursion.lean), [`Papers.arxiv_2606_26477.pauliDigitsEquiv_val`](Papers/arxiv_2606_26477/PauliRecursion.lean), [`Papers.arxiv_2606_26477.pauliDigits_oneBased_bounds`](Papers/arxiv_2606_26477/PauliRecursion.lean), and [`Papers.arxiv_2606_26477.pauliDigits_oneBased_existsUnique`](Papers/arxiv_2606_26477/PauliRecursion.lean).

8. **Section 8 (`paper-one-002-arxiv.tex:1522,1544,1654,1685-1705`) — transmon rotating-frame signs, anharmonicity truncation, and $\Omega/\sqrt{2}$ normalization**
   - **Printed statements**:
     1. Rotating-frame density convention $\rho(t) = U_0 \rho_S(t) U_0^\dagger$ (`line 1544`) together with $U_0 = \exp(i t G)$ where $G = -(\omega_0+\frac{\alpha}{2})a^\dagger a + \frac{\alpha}{2}(a^\dagger a)^2$ (`line 1522`) and $H_R = \frac{\hbar\Omega}{2}(a e^{i\Delta t} + a^\dagger e^{-i\Delta t})$ (`line 1537`, with prose $\Delta = \omega - \omega_0 + \alpha n$ at `line 1547`).
     2. One-qubit Hamiltonian vector $\boldsymbol{H} = (0, \frac{\Omega}{2}\cos(\Delta t), -\frac{\Omega}{2}\sin(\Delta t), 0)^\top$ (`line 1654`, working in $\hbar = 1$ units).
     3. One-qubit $\boldsymbol{\Lambda}$ matrix (`lines 1685-1694`) and Liouville matrix $L$ (`lines 1697-1705`), whose $\Omega$-dependent off-diagonal entries have inverted signs relative to `transmonQubitH` (`line 1643`).
   - **Discrepancies**:
     - Under $\rho(t) = U_0 \rho_S(t) U_0^\dagger$ with $U_0 = \exp(i t G)$, the effective Hamiltonian is $U_0 H U_0^\dagger - \hbar G$, which does not match $H_R$; `H_R` for $N = 2$ levels (where $(a^\dagger)^2 a^2 = 0$ and $\Delta = \omega - \omega_0$) comes from $\rho(t) = U_0^\dagger \rho_S(t) U_0$ ($U_0^\dagger H U_0 + \hbar G$). For $N \ge 3$ levels, $U_0$ as printed fails to cancel the diagonal anharmonicity $\frac{\hbar\alpha}{2} (a^\dagger)^2 a^2$.
     - Projecting $H_i$ onto $h_k = \frac{1}{\sqrt{2}}\sigma_k$ introduces an extra $\sqrt{2}$ factor, so $\mathrm{tr}(H_i h_k)$ yields $\frac{\Omega}{\sqrt{2}}\cos(\Delta t)$ and $-\frac{\Omega}{\sqrt{2}}\sin(\Delta t)$ rather than $\pm\frac{\Omega}{2}$.
     - Propagating the Section 4 sign errors in `eq:Lambdadef00` and $L_H$ (while effectively reintroducing $\sqrt{2}$ via $\sqrt{m} = \sqrt{2}$) flips the sign of every $\Omega$-dependent entry in both $\boldsymbol{\Lambda}$ and $L$.
   - **Counterexamples**: [`Papers.arxiv_2606_26477.erratum_transmon_rot_frame_sign_counterexample`](Papers/arxiv_2606_26477/TransmonExample.lean), [`Papers.arxiv_2606_26477.erratum_transmon_rot_anharmonicity_counterexample`](Papers/arxiv_2606_26477/TransmonExample.lean), [`Papers.arxiv_2606_26477.erratum_transmon_H_vec_paper_counterexample`](Papers/arxiv_2606_26477/TransmonExample.lean), [`Papers.arxiv_2606_26477.erratum_transmon_lambda_paper_counterexample`](Papers/arxiv_2606_26477/TransmonExample.lean), and [`Papers.arxiv_2606_26477.erratum_transmon_L_paper_counterexample`](Papers/arxiv_2606_26477/TransmonExample.lean).
   - **Repaired theorems**: [`Papers.arxiv_2606_26477.transmonFullH_conj_transmonRotUnitary_two`](Papers/arxiv_2606_26477/TransmonExample.lean), [`Papers.arxiv_2606_26477.transmonQubitH_coord`](Papers/arxiv_2606_26477/TransmonExample.lean), [`Papers.arxiv_2606_26477.transmonQubitLambda_eq`](Papers/arxiv_2606_26477/TransmonExample.lean), [`Papers.arxiv_2606_26477.transmonQubitL_eq_explicit`](Papers/arxiv_2606_26477/TransmonExample.lean), and [`Papers.arxiv_2606_26477.transmonQubitL_algebraic_eq_direct`](Papers/arxiv_2606_26477/TransmonExample.lean).
