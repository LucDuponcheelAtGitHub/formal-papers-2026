# Stability of the $\mathbb{P}_2$ Semi-Lagrangian Scheme (`arXiv:2610.19806`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roberto Ferretti and Michel Mehrenberger, *"Stability of the $\mathbb{P}_2$ semi-Lagrangian scheme"*, `arXiv:2610.19806` (compiled TeX source `SL_P2_v6.tex`).

## Formalization Notes

Source: Roberto Ferretti, Michel Mehrenberger, *"Stability of the $\mathbb{P}_2$ Semi-Lagrangian scheme"*, `arXiv:2610.19806` (compiled TeX source `SL_P2_v6.tex`).

None.

## Source & Attribution

- **Title**: *Stability of the $\mathbb{P}_2$ semi-Lagrangian scheme*
- **Author(s)**: Roberto Ferretti, Michel Mehrenberger
- **Copyright**: Copyright © 2026 Roberto Ferretti, Michel Mehrenberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.19806 (`arXiv:2610.19806v1`, compiled TeX source `SL_P2_v6.tex`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, and remark counterexamples from `SL_P2_v6.tex` (`arXiv:2610.19806`) are formalized in `namespace Papers.arxiv_2610_19806` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 & Section 3.3 (`Papers.arxiv_2610_19806.SemiLagrangianStability`)**:
  - Exact periodic characteristic solution $u(x, t) = u_0(x - at)$ of the 1D advection problem $u_t + au_x = 0$ on $[0, 1) \times (0, T]$ (`advectionCharacteristicSol`, `advectionCharacteristicSol_pde`, `advectionCharacteristicSol_boundary`).
  - Piecewise quadratic ($\mathbb{P}_2$) periodic Lagrange interpolation operator $I[V](x)$ on uniform $2N$-node grids (`piecewiseP2Interp`, `piecewiseP2Interp_periodic`, `piecewiseP2Interp_gridNode`).
  - Decomposition of the discrete evolution operator $S_{a,\Delta t}$ for arbitrary speed $a \in \mathbb{R}$ and arbitrary Courant number $a \Delta t / \Delta x \in \mathbb{R}$ into $A(\lambda) R(k)$ or $B(\lambda) R(k)$ with $\lambda \in [0, 1]$ (`slEvolutionMatrix_eq_evenShift_decomp`, `slEvolutionMatrix_example_pos_3_4`, `slEvolutionMatrix_example_neg_5_6`).
  - **Theorem 3.2** (`theorem2_sl_p2_unconditional_stability`): unconditional $L^2$ stability $\|(S_{a,\Delta t})^n\|_2 \le 100$ and $\|V^n\|_2 \le 100 \|V^0\|_2$ for all $N \ge 1$, $a \in \mathbb{R}$, $\Delta t \in \mathbb{R}$, and $n \in \mathbb{N}$.
- **Section 2 (`Papers.arxiv_2610_19806.BlockCirculant`)**:
  - Block circulant matrices in $\mathcal{M}_{dN}(\mathbb{C})$ (`blockCirculant`), discrete vector Fourier transform (`blockDftMatrix`, `blockDftInvMatrix`, `unitaryBlockDftMatrix`), unitary block diagonalization (`blockCirculant_pow_eq_conj_blockDiag`), and von Neumann $L^2$ operator-norm bound (`l2_opNorm_blockCirculant_pow_le`).
- **Section 3.1 (`Papers.arxiv_2610_19806.SymbolSpectrum` & `Papers.arxiv_2610_19806.SymbolDiagonalization`)**:
  - Local $\mathbb{P}_2$ Lagrange basis $L_0, L_1, L_2$ (`lagrangeP2_0`, `lagrangeP2_1`, `lagrangeP2_2`), circulant blocks $A_0(\lambda), A_1(\lambda)$ (`blockA0`, `blockA1`), and symbol matrix $\mathcal{A}_\omega(\lambda)$ (`symbolMatrix`).
  - **Lemma 1** (`lemma1_discriminant_bounds`): $4\lambda^2 \le |\Delta(\lambda, \omega)| \le 7\lambda^2$ for $\lambda \in [0, 1]$ and $\omega \in \mathbb{R}$.
  - **Lemma 2** (`lemma2_eigenvalues_simple_and_bound`): simplicity of $\rho_1, \rho_2$ for $\lambda \in (0, 1]$ and $|\rho_j - 1| \le \frac{2 + \sqrt{7}}{2}\lambda$.
  - **Lemma 3** (`lemma3_eigenvalues_modulus_le_one`): quadratic Schur–Cohn criterion and $|\rho_j| \le 1$ ($j = 1, 2$) for all $\lambda \in [0, 1]$ and $\omega \in \mathbb{R}$.
  - **Theorem 3.1** (`theorem1_symbol_diagonalization_and_stability`): similarity diagonalization $\mathcal{A}_\omega(\lambda) = M_\omega(\lambda) \mathrm{diag}(\rho_1, \rho_2) M_\omega(\lambda)^{-1}$, uniform $L^2$ condition number bound $\kappa_2(M_\omega(\lambda)) \le 100$ (`l2CondNumber_eigenvectorMatrix_le`), and $\|(\mathcal{A}_\omega(\lambda))^n\|_2 \le 100$.
  - **Remark 3.1** (`remark1_counterexample_matrix`): explicit upper-triangular counterexample showing diagonalizability with eigenvalues in $[-1, 1]$ does not imply uniform power boundedness.
- **Sections 3.1–3.3 (`Papers.arxiv_2610_19806.SchemeOperators`)**:
  - Negative-speed block-circulant matrix $A(\lambda)$ (`negSpeedMatrix`, `l2_opNorm_negSpeedMatrix_pow_le`), positive-speed evolution matrix $B(\lambda)$ (`posSpeedMatrix`), node-reversal unitary involution $Q$ (`reverseRestMatrix`), similarity $B(\lambda) = Q^{-1} A(\lambda) Q$ (`posSpeedMatrix_eq_conj`, `l2_opNorm_posSpeedMatrix_pow_le`), even-position circular shifts $R(k)$ (`evenShiftMatrix`), **Lemma 4** commutativity of $A(\lambda)$ and $B(\lambda)$ with $R(k)$ (`lemma4_commute_evenShift`), and non-commutativity of $A(1/2)$ with odd shifts (`not_commute_negSpeed_oddUnitShift`).
