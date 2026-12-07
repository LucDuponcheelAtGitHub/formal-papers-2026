# Quantum Eigenvalue Transformations for Arbitrary Matrices (`arxiv-2604.19688`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of *Quantum Eigenvalue Transformations for Arbitrary Matrices* by Xabier Gutiérrez, Lorenzo Laneve, and Mikel Sanz (`arXiv:2604.19688v1`), covering block-encodings, Generalized Quantum Signal Processing (GQSP), Fejér–Riesz polynomial complementation, block-encoding regularization by dumping branches, explicit elementary `{NOT, CNOT, Toffoli}` quantum circuits, Theorem 6 (Quantum Eigenvalue Transformation) with asymptotic resource complexity, polynomial transformations of Jordan blocks, Theorem 7 (Taylor series convergence), and the shifted-inverse and matrix-exponential applications.

## Source & Attribution

- **Title**: *Quantum Eigenvalue Transformations for Arbitrary Matrices*
- **Author(s)**: Xabier Gutiérrez, Lorenzo Laneve, Mikel Sanz
- **Copyright**: Copyright © 2026 Xabier Gutiérrez, Lorenzo Laneve, Mikel Sanz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19688v1 (`arXiv:2604.19688v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2604_19688` and are re-exported by `Papers/arxiv_2604_19688.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_19688/BlockEncoding.lean` | Definitions 1 & 3 (`IsBlockEncoding`, `IsNRegularBlockEncoding`), operator-norm bounds, Parseval identity on $\mathbb{T}$, repaired Lemma 4 (eigenvalue transformation robustness), and counterexamples to the asymptotic display bound and `ε > 0` norm remark |
| `Papers/arxiv_2604_19688/FejerRiesz.lean` | Maximum-modulus theorem on the unit disk (`norm_le_one_on_disk_of_circle`) and full proof of the Fejér–Riesz polynomial complement theorem (`exists_fejerRiesz_complement`) |
| `Papers/arxiv_2604_19688/GQSP.lean` | Theorem 2 (`gqsp_theorem`), two-Pauli-rotation (`X`/`Z`) normal form (`gqsp_theorem_two_pauli_rotations`), lifted controlled-unitary GQSP circuit (`gqspUnitary`), and composition with `n`-regular block-encodings (`gqspComposedUnitary`) |
| `Papers/arxiv_2604_19688/Regularization.lean` | Little-endian counter encoding, cyclic quantum incrementer `Q_{2^b}`, Theorem 5 (`block_encoding_regularization_exact`, `block_encoding_regularization`), counterexample without `‖A‖ ≤ 1`, non-`(n + 1)`-regularity sharpness witness, and the worked `2`-regular `4 × 4` block example |
| `Papers/arxiv_2604_19688/ElementaryCircuits.lean` | Explicit `3b`-gate `{CNOT, Toffoli}` circuits (`ctrlIncCircuit`, `ctrlDecCircuit`) in `Cslib.Quantum.Circuit` implementing `C(Q_{2^b})` and `C(Q_{2^b}†)` with `b` clean ancillas restored to `|0⟩^{⊗ b}` |
| `Papers/arxiv_2604_19688/QuantumCircuit.lean` | Explicit `(6b + 4a + 2)`-gate `{NOT, CNOT, Toffoli}` circuit `ctrlRegQCircuit` for Figure 1, Theorem 6 (`quantum_eigenvalue_transformation_exact`, `quantum_eigenvalue_transformation`), and `O(log n)` ancilla / `O(n log n)` gate-count `Asymptotics.IsBigO` bounds |
| `Papers/arxiv_2604_19688/JordanAndAnalysis.lean` | Polynomial transformation of Jordan blocks (`aeval_elemJordanBlock_apply`, `exists_jordan_poly_transform_complex`, `aeval_diagonalizable`), Theorem 7 (`taylor_series_convergence`), Examples 1 & 2 (shifted inverse and matrix exponential), and joint non-vacuity witness `nonDiagBlockEncoding_qet_witness` on a non-diagonalizable `2 × 2` matrix |

## Correspondence with Source Paper (`main.tex`)

| Paper Item (`main.tex` line) | Lean Declaration (`Papers.arxiv_2604_19688.*`) |
| :--- | :--- |
| Definition 1: $(a, \epsilon)$-block-encoding (`365–379`) | `IsBlockEncoding`, `topLeftBlock`, `IsBlockEncoding.norm_le_one_of_zero`, `IsBlockEncoding.norm_le_one_add` |
| Remark: unitaries block-encode themselves (`380`, `506`) | `isBlockEncoding_self_zero`, `isNRegularBlockEncoding_self_zero` |
| Theorem 2: Generalized QSP (`384–398`) | `gqsp_theorem`, `gqsp_theorem_two_pauli_rotations`, `poly_norm_le_one_on_disk_iff_circle`, `gqspUnitary_topLeftBlock`, `gqspUnitary_isBlockEncoding` |
| Definition 3: $n$-regular block-encoding (`406–408`) | `IsNRegularBlockEncoding`, `isNRegularBlockEncoding_iff` |
| Lemma 4: Eigenvalue transformation robustness (`411–414`, `525–536`) | `parseval_polynomial_circle`, `eigenvalue_transformation_robustness`, `eigenvalue_transformation_robustness_exact`, `gqspComposedUnitary_isBlockEncoding_of_isNRegular` |
| Theorem 5: Block-encoding regularization (`416–438`, `541–572`) | `quantumIncrementer`, `quantumIncrementer_eval_ket`, `regUnitarySplit_eq_regQOp_mul`, `regularizedUnitary_pow_topLeftBlock`, `block_encoding_regularization_exact`, `block_encoding_regularization`, `regularizedUnitary_not_succ_regular` |
| Incrementer complexity (`440`) | `ctrlIncCircuit`, `ctrlIncCircuit_length`, `ctrlIncCircuit_elementary`, `ctrlIncCircuit_eval_ket`, `ctrlDecCircuit_eval_ket` |
| Theorem 6 & Figure 1: Quantum eigenvalue transformation (`443–458`) | `ctrlRegQCircuit`, `ctrlRegQCircuit_length`, `ctrlRegQCircuit_elementary`, `ctrlRegQCircuit_eval_ket`, `quantum_eigenvalue_transformation_exact`, `quantum_eigenvalue_transformation`, `qetExtraAncillas_isBigO_log`, `qetElementaryOps_isBigO_mul_log` |
| Jordan block polynomial transformation (`460`, `589–613`) | `aeval_conj_of_isUnit`, `aeval_elemJordanBlock_apply`, `aeval_jordanBlockMatrix_apply_block_eq`, `aeval_jordanBlockMatrix_apply_block_ne`, `exists_jordan_poly_transform_complex`, `aeval_diagonalizable` |
| Example 1: Shifted inverse $(cI - A)^{-1}$ (`462–472`) | `shiftedInversePoly`, `shiftedInverse_norm_le`, `shiftedInverse_hasSum`, `shiftedInverse_truncation_le`, `shiftedInverse_truncation_le_eps`, `shiftedInverse_matrix_identity` |
| Example 2: Matrix exponential $e^A$ / $e^A / 3$ (`474–482`) | `expTaylorPoly`, `exp_div_three_norm_lt_one`, `exp_truncation_le`, `exp_truncation_le_eps` |
| Theorem 7: Taylor series convergence (`487–498`, `577–587`) | `taylorCoeff`, `taylorPoly`, `taylorCoeff_norm_le`, `taylor_series_hasSum_on_ball`, `taylor_series_truncation_le`, `taylor_series_convergence` |
| Worked $2$-regular example (`616–659`) | `topLeftBlock_sq_one_ancilla`, `regularizedUnitary_two_blocks`, `regularizedUnitary_two_sq_blocks`, `regularizedUnitary_two_cube_topLeftBlock`, `regularizedUnitary_two_quad_poly` |
| Joint non-vacuity on a non-diagonalizable $2 \times 2$ matrix | `nonDiagBlockEncoding_qet_witness` |

## Upstream Reuse

This formalization builds directly on canonical upstream libraries without duplicating definitions:

- **`Mathlib`**: `Matrix.unitaryGroup`, `Matrix.Norms.L2Operator` (`Matrix.toEuclideanCLM`, `Matrix.cstar_norm_def`, `Matrix.l2_opNorm_diagonal`), `Polynomial.hasseDeriv`, `Complex.hasSum_taylorSeries_on_ball`, `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`, `Complex.exp_bound`, `Asymptotics.IsBigO`.
- **`TauCeti`**: `TauCeti.SU2`, `TauCeti.SU2.torusExp`, `TauCeti.Analysis.Matrix.L2OpNorm` (`Matrix.l2_opNorm_one_le`, `Matrix.norm_apply_le_l2_opNorm`), `TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift`.
- **`CslibFrontier`**: `Cslib.Quantum.ket`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate` (`Gate.ofPerm`, `Gate.not`, `Gate.cnot`, `Gate.toffoli`, `Gate.hadamard`), `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`, `norm_pow_sub_pow_le_of_norm_le_one`.
- **`PaperLib`**: `PaperLib.LinearAlgebra.Matrix.JordanForm.Basic` (`Matrix.elemJordanBlock`, `Matrix.jordanBlockMatrix`, `Matrix.jordanBlockIndexEquiv`) and `PaperLib.LinearAlgebra.Matrix.JordanForm.Canonical` (`Matrix.exists_jordanBlockMatrix_complex`).

## Formalization Notes

Three minor technical points in `arXiv:2604.19688v1` required sharpening during formalization; in each case, the underlying construction and all downstream conclusions hold cleanly, and we provide both compiling counterexamples to the literal phrasing (under standard Lean axioms) and the repaired theorems:

1. **Exact vs. asymptotic error factor in Lemma 4 (`main.tex:411-414`, proof `main.tex:525-536`, `arXiv:2604.19688v1`)**:
   - The proof at `main.tex:533` correctly derives the bound $\sqrt{\frac{n(n+1)(2n+1)}{6}}\,\epsilon$ and notes its leading asymptotic $\sim \sqrt{n^3 / 3}\,\epsilon$, while the lemma statement at `main.tex:413` prints the smaller asymptotic factor $\sqrt{n^3 / 3}\,\epsilon$. Because $n(n+1)(2n+1)/6 > n^3/3$ for all $n \ge 1$, the literal inequality with $\sqrt{n^3 / 3}\,\epsilon$ does not hold in general; this is witnessed at $n = 1$ by `Papers.arxiv_2604_19688.eigenvalue_transformation_robustness_literal_bound_false` ($P(z) = z$, $U = I$, $A = \frac{1}{2}I$, $\epsilon = \frac{1}{2}$) and at $n = 2$ by `Papers.arxiv_2604_19688.eigenvalue_transformation_robustness_literal_bound_false_deg_two`.
   - Furthermore, $P(U)$ itself need not be unitary (e.g. $P = 0$, witnessed by `Papers.arxiv_2604_19688.aeval_not_mem_unitaryGroup_witness`); the genuine unitary block-encoding of $P(A)$ is the $(1 + a)$-ancilla GQSP circuit `gqspComposedUnitary R U` (`Papers.arxiv_2604_19688.gqspComposedUnitary_isBlockEncoding_of_isNRegular`).
   - We formalize the sharp bound $\sqrt{\frac{n(n+1)(2n+1)}{6}}\,\epsilon$ in `Papers.arxiv_2604_19688.eigenvalue_transformation_robustness` (and exact $\epsilon = 0$ equality in `Papers.arxiv_2604_19688.eigenvalue_transformation_robustness_exact`), matching `main.tex:533` and propagating cleanly into Theorem 6.

2. **Operator-norm hypothesis `‖A‖ ≤ 1` when `ε > 0` (`main.tex:380, 416-430`, `arXiv:2604.19688v1`)**:
   - The remark at `main.tex:380` states that any block-encoded matrix $A$ satisfies $\|A\| \le 1$. This holds for exact block-encodings ($\epsilon = 0$, `Papers.arxiv_2604_19688.IsBlockEncoding.norm_le_one_of_zero`), while for $\epsilon > 0$ an $(a, \epsilon)$-block-encoded matrix only satisfies $\|A\| \le 1 + \epsilon$ (`Papers.arxiv_2604_19688.IsBlockEncoding.norm_le_one_add`), as witnessed by $U = I$, $A = (1 + \epsilon)I$ in `Papers.arxiv_2604_19688.exists_isBlockEncoding_norm_gt_one`.
   - In Theorem 5 (block-encoding regularization, `main.tex:416-430`), the exact algebraic power identity $\mathrm{topLeftBlock}(U_{\mathrm{reg}}^k) = (\mathrm{topLeftBlock}(U_A))^k$ ($0 \le k \le 2^b$, `Papers.arxiv_2604_19688.regularizedUnitary_pow_topLeftBlock`) and the exact $\epsilon = 0$ theorem (`Papers.arxiv_2604_19688.block_encoding_regularization_exact`) hold with no extra hypothesis. For $\epsilon > 0$ and $b \ge 1$, the approximate $2^b$-regularity error bound $\| \tilde{A}^k - A^k \| \le k \epsilon$ requires the explicit hypothesis $\|A\| \le 1$; without it, $U = I$, $A = (1 + \epsilon)I$ at $k = 2$ has error $2\epsilon + \epsilon^2 > 2\epsilon$, witnessed by `Papers.arxiv_2604_19688.block_encoding_regularization_without_norm_le_one_false`. We prove the repaired approximate Theorem 5 with `‖A‖ ≤ 1` in `Papers.arxiv_2604_19688.block_encoding_regularization`.

3. **Exponent typo in the shifted-inverse intermediate truncation display (`main.tex:468-472`, `arXiv:2604.19688v1`)**:
   - At `main.tex:470`, the geometric tail $\frac{1}{|c|} \sum_{k = N+1}^\infty \frac{1}{|c|^k}$ is printed as $\le \frac{1}{\eta}\frac{1}{|c|^{N+2}}$; evaluating the geometric sum with $|c| = 1 + \eta$ gives $\frac{1}{|c|} \cdot \frac{|c|^{-(N+1)}}{1 - |c|^{-1}} = \frac{1}{\eta |c|^{N+1}}$. Since $|c| > 1$, the literal display with exponent $N + 2$ fails (witnessed at $c = 2, \eta = 1, N = 0, z = \frac{3}{4} \in \mathbb{D}$ with error $\frac{3}{10} > \frac{1}{4}$ by `Papers.arxiv_2604_19688.shiftedInverse_literal_exponent_false`).
   - We prove the sharp bound $\frac{1}{\eta |c|^{N+1}}$ in `Papers.arxiv_2604_19688.shiftedInverse_truncation_le`, from which the paper's degree threshold $N \ge \log_{|c|}\frac{1}{\eta \epsilon}$ at `main.tex:472` holds verbatim (`Papers.arxiv_2604_19688.shiftedInverse_truncation_le_eps`).
