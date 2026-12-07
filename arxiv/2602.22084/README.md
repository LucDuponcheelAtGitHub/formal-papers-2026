# Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices (`arXiv:2602.22084`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices* by Francesco Hrobat and Yuji Nakatsukasa.

## Formalization Notes

The notes below record twelve statement discrepancies between the compiled LaTeX source of Francesco Hrobat and Yuji Nakatsukasa, *Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices* (`arXiv:2602.22084`, `main.tex`, version submitted 2026-02-25) and the corresponding Lean 4 theorems in `Papers.arxiv_2602_22084`. Each item includes the exact source location, a compiling counterexample witness on genuine real or complex matrices satisfying all standing assumptions of the preprint, and a pointer to the repaired formal statement.

### 1. Missing `|Δ(t)|` Bars in First-Order Eigenvector Bound (Sec. 3.2, `thm:boundeigenvec`, `main.tex:435, 460`)

- **Compiled statement**: In the second inequality of `thm:boundeigenvec` (`main.tex:435`), the denominator writes `1 - (\Delta(t) + t \|E\|) / \eta_i` without absolute value bars around `\Delta(t)` (whereas the proof display `eq:boundeigvec2` at line 460 writes `|\Delta(t)|` in the denominator and prints `=` in place of `\le`).
- **Note**: When `\Delta(t) < 0` over `\R`, `1 - (\Delta(t) + t \|E\|) / \eta_i` is strictly larger than `1 - (|\Delta(t)| + t \|E\|) / \eta_i`, so the printed bound can fall strictly below `\|r_i^{(1)}(t)\|`. Over `\C`, `\Delta(t)` need not even be real.
- **Counterexample witnesses**:
  - `thm_boundeigenvec_abs_delta_counterexample` (`ErrataWitnesses.lean`): `3 × 3` real diagonal matrix `D = diag(0, -1, -5/4)` with off-diagonal `E` (`‖E‖ ≤ 7/10`), `t = 1`, and eigenpair `(-1/4, [1, 1/2, 1/2])`, where `1 - (\Delta(1) + ‖E‖) / \eta_0 > 0` yet the printed bound falls strictly below `‖r_0^{(1)}(1)‖`.
  - `thm_boundeigenvec_complex_nonreal_delta` (`ErrataWitnesses.lean`): `2 × 2` complex matrix with `D = diag(0, 1)` and `E = [[0, i/10], [1/10, 0]]` inside `3‖E‖ < \eta_0`, where `\Delta(1)` has nonzero imaginary part.
- **Amended formalization**: `norm_eigResidual1_le_sharp` and `thm_boundeigenvec` in `AsymptoticAndEigenvectorBounds.lean` use `‖\Delta(t)‖` in the denominator.

### 2. Denominator `(1 - \rho_i)` vs. `(1 - 2\rho_i)` in Eigenvalue Bound (Sec. 3.2, `thm:boundeige2`, `main.tex:702`)

- **Compiled statement**: The second inequality of `thm:boundeige2` (`main.tex:702`) prints
  `\frac{t^2 \|E\| (\rho_i + \frac{t}{3} \frac{\rho_i^2}{1 - \rho_i})}{1 - 2\rho_i - \frac{\rho_i^2}{1 - 2\rho_i}}`.
- **Note**: Because `(1 - \rho_i)^{-1} < (1 - 2\rho_i)^{-1}` for `0 < \rho_i < 1/3`, the printed right-hand side is strictly smaller than the preceding middle bound when `\|B(i, :)\| = \|B(:, i)\| = \rho_i > 0` and `t > 0`.
- **Counterexample witness**: `thm_boundeige2_rhs_counterexample` (`ErrataWitnesses.lean`): `2 × 2` real matrix `D = diag(0, 1)` with off-diagonal `E` of entry `1/5` (`\rho_0 = 1/5 < 1/3`, `t = 1`), where the middle bound equals `1/12` and the printed right-hand side equals `13/160 < 1/12`.
- **Amended formalization**: `thm_boundeige2` in `EigenvalueBounds.lean` uses `1 - 2\rho_i` in the numerator subterm, giving `1/12`.

### 3. Omitted `\Pi_i` and Inverted Signs in Generic Zeroth-Order Residual Equation (Sec. 4, `main.tex:767`)

- **Compiled statement**: For a generic perturbation `E` with possibly nonzero diagonal, line 767 prints
  `(D - \lambda_i I) r_i^{(0)}(t) = \Delta(t) r_i^{(0)}(t) + t E r_i^{(0)}(t) + t (E - E(i,i)I) e_i`.
- **Note**: The projection `\Pi_i` is omitted on `E r_i^{(0)}(t)` and both `t`-terms have `+` signs instead of `-` signs (conflicting with `eq:eigeneq` at line 447 and with line 768).
- **Counterexample witness**: `sec_gener_residual_errata_counterexample` (`ErrataWitnesses.lean`): `2 × 2` real matrix `D = diag(0, 1)` and `E = [[1, 1], [1, 0]]`, where the printed line-767 equality fails in its zeroth coordinate at `t = 1/10`.
- **Amended formalization**: `diagonal_sub_mulVec_eigResidual0_gener` in `GenericPerturbation.lean` proves `(D - d_i I) r_i^{(0)}(t) = (\lambda - d_i) r_i^{(0)}(t) - t \Pi_i[E r_i^{(0)}(t)] - t(E - E(i,i)I) e_i`.

### 4. Sign discrepancy on `t^2 E(i,i) (D - \lambda_i I)^{-1} B(:,i)` in Generic Expansion (Sec. 4, `main.tex:775`)

- **Compiled statement**: Line 775 prints
  `x_i(t) \approx e_i - t B(:,i) + t^2 (D - \lambda_i I)^{-1} E B(:,i) + t^2 E(i,i) (D - \lambda_i I)^{-1} B(:,i)`.
- **Note**: Expanding `(D - \lambda_i I) r_i^{(2)}(t) = (\Delta(t) - t E(i,i)) r_i^{(0)}(t) - t \Pi_i[(E - E(i,i)I) r_i^{(1)}(t)]` (line 769) yields `- t^2 E(i,i) (D - \lambda_i I)^{\dagger} B(:,i)`. Retaining `+` leaves an `O(t^2)` error whenever `E(i,i) \neq 0` and `B(:,i) \neq 0`.
- **Counterexample witness**: `sec_gener_residual_errata_counterexample` (`ErrataWitnesses.lean`): on `D = diag(0, 1)`, `E = [[1, 1], [1, 0]]`, the `+`-sign residual differs from the exact branch by `O(t^2)` and is not `O(t^3)` as `t \to 0`.
- **Amended formalization**: `genEigResidual2` and `isBigO_genEigResidual2_gener` / `isBigO_genEigResidual2_genEigBranchRightVec` in `GenericPerturbation.lean` use the corrected `-` sign and establish `O((|t| \|E\|)^3)`.

### 5. Static Subspace, Missing `t^2`, and Omitted Separation in Block-Diagonal Bound (Sec. 5, `thm:blkdiag`, `main.tex:849–878`)

- **Compiled statement**: `thm:blkdiag` defines `\mathcal{X} = \mathrm{span}[I; -B_2]` without `t`, omits `t^2` from the numerator of the projection bound `\|\Pi_{\mathcal{X}^\perp} x_i(t)\| \le \frac{\|B_2\| \|E\|}{\mathrm{gap} - \|E\|}`, and does not state a spectral-separation bound (`\|E\| < \mathrm{gap}`) isolating the perturbed upper-left eigenvalues.
- **Note**: At `t = 0` (or small `t > 0`), the exact eigenvector lies in `\mathrm{span}[I; -t B_2]`, whose distance to `\mathrm{span}[I; -B_2]` is `\Theta(\|B_2\|)` rather than `O(t^2 \|B_2\| \|E\|)`.
- **Counterexample witness**: `thm_blkdiag_static_subspace_counterexample` (`ErrataWitnesses.lean`): `2 × 2` real block matrix with `\lambda_1 = 0`, `D_2 = [1]`, `E_2 = B_2 = [1/10]`, `\|E\| = 1/10 < \mathrm{gap}/2`, and `t = 0`, where the upper-left eigenvector `x = [1, 0]` has distance `> 1/90` to `approxSubspace B₂ 1` while `approxSubspace B₂ 0` has distance `0`.
- **Amended formalization**: `norm_blockResidual_le_of_scalar_diag`, `norm_sub_starProjection_approxSubspace_cluster`, and `norm_sub_starProjection_approxSubspace_one` in `BlockDiagonalBounds.lean` use `approxSubspace B₂ (t : 𝕜)`, include `t^2`, and require explicit gap/cluster separation.

### 6. Denominator `gap - \|E\|` and Unimprovable `\Delta` Remark for Non-Scalar `D_1` (Sec. 5.1, `sub:d1notidentity`, `main.tex:881–894`)

- **Compiled statement**: When `D_1` has eigenvalues in `\bar{B}(\lambda_1; \Delta/2)`, line 890 writes `\|r_i(t)\| \le \frac{t^2 \|B_2\| (\|E\| + \Delta)}{\mathrm{gap} - \|E\|}`, and lines 892–894 state that `t^2 \|B_2\| \Delta` in the numerator cannot be improved.
- **Note**: By Bauer–Fike around `D_1 \subset \bar{B}(\lambda_1; \Delta/2)`, `|\lambda_i(t) - \lambda_1| \le t\|E\| + \Delta/2`, so the lower bound on `\|(D_2 - \lambda_i(t) I) r_i(t)\|` uses denominator `\mathrm{gap} - \|E\| - \Delta/2` rather than `\mathrm{gap} - \|E\|`; the `t^2 \|B_2\| \|E\|` numerator bound also holds with `t^2 \|B_2\| \|E\| / (\mathrm{gap} - \|E\| - \Delta/2)` since `(D_1 - \lambda_i(t) I) x_i^{(top)}(t) = -t E_1 x_i^{(bot)}(t)`.
- **Counterexample witness**: `sub_d1notidentity_denominator_counterexample` (`ErrataWitnesses.lean`): `3 × 3` real matrix with `\lambda_1 = 0`, `d_1 = [1/2, -1/2]` (`\Delta = 1`), `d_2 = [1]` (`\mathrm{gap} = 1`), `\|E\| = 41/100`, and `\mu = 9/10`, where `\|r\|^2 = 1024/3281 > (1128/2419)^2`.
- **Amended formalization**: `norm_blockResidual_le_of_diag_ball` in `BlockDiagonalBounds.lean` proves both `t^2 \|B_2\| \|E\| / (\mathrm{gap} - \|E\| - \Delta/2)` and `t^2 \|B_2\| (\|E\| + \Delta) / (\mathrm{gap} - \|E\| - \Delta/2)` under `\|E\| + \Delta/2 < \mathrm{gap}`.

### 7. Complex Skew-Hermitian Matrices Outside the Isospectral Tangent Space (Sec. 6.1, `main.tex:953–955`)

- **Compiled statement**: Lines 953–955 state that if `A \in \C^{n \times n}` is Hermitian and `E \in \C^{n \times n}` is skew-Hermitian, then `x^* E x = 0` for all `x \in \C^n`, so `E` belongs to the isospectral tangent space of `A`.
- **Note**: For a complex skew-Hermitian matrix `E^* = -E`, `x^* E x` is purely imaginary (`\mathscr{Re}(x^* E x) = 0`), not necessarily `0`. In contrast, over `\R`, every skew-symmetric matrix satisfies `x^T E x = 0` for all `x \in \R^n`.
- **Counterexample witness**: `hermitian_skewHermitian_tangent_counterexample` (`SVDJordanErrataWitnesses.lean`): `A = \mathrm{diag}(0, 1)` and `E = \mathrm{diag}(i, -i)` over `\C` satisfy `A^* = A`, `E^* = -E`, `\mathrm{tr}(E) = 0`, and eigenvector `x = (1, 0)` has `x^* E x = i \neq 0` and `E \notin T_A`, whereas `\mathscr{Re}(x^* E x) = 0` and every real `2 × 2` skew-symmetric matrix lies in `T_{\mathrm{diag}(0, 1)}`.
- **Amended formalization**: `re_inner_skewHermitian_self` and `inner_skewSymmetric_self` in `HermitianPerturbation.lean`.

### 8. Missing Complex Conjugation in Explicit SVD Tangent Partners (Sec. 7 Remark, `main.tex:1090–1091`)

- **Compiled statement**: For diagonal `A` with top singular values `\sigma_i`, the formulas for `S_1(i, j)` and `S_2(i, j)` (`i \neq j \le n`) write `E(j, i)` without complex conjugation.
- **Note**: Without conjugating `E(j, i)`, neither `S_1` nor `S_2` is skew-Hermitian when `E` has non-real entries.
- **Counterexample witness**: `svdTangentPartner_unconjugated_counterexample` (`SVDJordanErrataWitnesses.lean`): `\sigma = [2, 1]`, `E_1 = [[0, i], [0, 0]]` over `\C`, showing both unconjugated matrices fail `S^* = -S`, whereas `svdTangentLeftPartner` and `svdTangentRightPartner` are skew-Hermitian and satisfy `S_1 D_0 + D_0 S_2 = E`.
- **Amended formalization**: `svdTangentLeftPartner`, `svdTangentRightPartner`, `svdTangentLeftPartner_conjTranspose`, `svdTangentRightPartner_conjTranspose`, and `svdTangentPartner_mul_add_mul` in `SingularValueTangent.lean`.

### 9. Middle Term in Non-Asymptotic SVD Tangent Bound (Sec. 7, `main.tex:1114`)

- **Compiled statement**: Line 1114 prints
  `|\sigma(1) - \sigma(0)| \le \frac{1}{2} \|S_1^2 A + S_1 A S_2 + S_2 A S_1 + A S_2^2\|_2 \le \frac{1}{2}\|E\|(\|S_1\|+\|S_2\|)`.
- **Note**: In the line-1109 integrand `S_1(S_1 A + A S_2) + (S_1 A + A S_2) S_2 = S_1^2 A + 2 S_1 A S_2 + A S_2^2`, the second `S_1 A S_2` was printed as `S_2 A S_1`. The product `S_2 A S_1` is ill-typed for rectangular `A \in \C^{m \times n}` (`m \neq n`) and makes the middle bound fail even for `2 × 2` complex matrices.
- **Counterexample witness**: `svdTangent_bound_printed_counterexample` (`SVDJordanErrataWitnesses.lean`): `A = [[0, 1], [0, 0]]`, `S_1 = \mathrm{diag}(i, i)`, `S_2 = \mathrm{diag}(-3i, i)`, where `S_1^2 A + S_1 A S_2 + S_2 A S_1 + A S_2^2 = 0` while `|\sigma_0(A + E) - \sigma_0(A)| > 0`.
- **Amended formalization**: `abs_singularValues_sub_svdTangent_le` in `SingularValueTangent.lean` proves the bound with `S_1^2 A + 2 S_1 A S_2 + A S_2^2`.

### 10. Block Signs and `B_3` Adjoint in Jordan–Wielandt Commutator Partner (Sec. 7, `main.tex:1175–1182`)

- **Compiled statement**: The block matrix `B` in lines 1175–1180 prints `+B_2^*` in block `(2, 1)` and `+B_3^*` in blocks `(3, 1)` and `(3, 2)`, and line 1182 prints `B_3(i, j) = \frac{1}{\sqrt{2}} \frac{E(n+1+i, j)}{\sigma_i}`.
- **Note**: For `B` to be skew-Hermitian and satisfy `D_{JW} B - B D_{JW} = Q^* M_E Q`, the `(2, 1)` block must be `-B_2^*`, the `(3, 1)` and `(3, 2)` blocks must be `-B_3^*`, and `B_3` (`n \times p`) must use `E_2^*` (`B_3(i, k) = \overline{E_2(k, i)} / (\sqrt{2}\sigma_i)`).
- **Counterexample witness**: `jwCommutatorPartner_printed_counterexample` (`SVDJordanErrataWitnesses.lean`): `3 × 2` complex rectangular and `2 × 2` square witnesses demonstrating failure of both skew-Hermiticity and the commutator identity for the printed formulas, and verifying `jwCommutatorPartner`.
- **Amended formalization**: `jwPartnerB3`, `jwCommutatorPartner`, `jwCommutatorPartner_conjTranspose`, and `jwDiagDilation_mul_jwCommutatorPartner_sub` in `SingularValueAsymptotics.lean`.

### 11. Swapped Indices in Second-Order Singular Value Expansion (Sec. 7, `eq:asympsingular`, `main.tex:1195`)

- **Compiled statement**: Line 1195 prints `(\sigma_i E(j,i) + \sigma_j E(i,j))^2 / (\sigma_i^2 - \sigma_j^2)` inside the second-order singular value expansion.
- **Note**: Expanding the `(1, 1)` and `(1, 2)` Jordan–Wielandt blocks gives `(\sigma_i E(i,j) + \sigma_j E(j,i))^2 / (\sigma_i^2 - \sigma_j^2)` (matching the symmetric and antisymmetric reductions on lines 1200–1215).
- **Counterexample witness**: `asympSingular_swap_counterexample` (`SVDJordanErrataWitnesses.lean`): `\sigma = [2, 1]`, `E = [[0, 0], [1, 0]]`, where the printed formula yields coefficient `7/12` (failing the `O(t^3)` remainder) whereas the true coefficient is `1/3`.
- **Amended formalization**: `isBigO_singularValues_secondOrder` and `isBigO_singularValues_secondOrder_fromRows` in `SingularValueAsymptotics.lean`.

### 12. Alternating Sign `(-1)^r` in Jordan-Block Quadratic Determinant Coefficient (Sec. 8, `eq:condjordan`, `main.tex:1239, 1259`)

- **Compiled statement**: Lines 1239 and 1259 print the eigenvalue-splitting condition `\sum_{r=1}^{n-1} (-1)^r E(n, r+1) E(r, 1) \neq 0`.
- **Note**: The permutation `\sigma` sending `r \mapsto 1`, `n \mapsto r + 1` (1-indexed), and `k \mapsto k + 1` otherwise decomposes into two disjoint cycles `(1, 2, \dots, r)` and `(r+1, \dots, n)` of lengths `r` and `n - r`, whose sign is `(-1)^{r-1} (-1)^{n-r-1} = (-1)^n` independent of `r`. Thus the `\varepsilon^2 t^0` determinant coefficient is `(-1)^n \sum_{r=1}^{n-1} E(n, r+1) E(r, 1)`, and the unweighted sum `\sum_{r=1}^{n-1} E(n, r+1) E(r, 1) \neq 0` governs the `(0, 2)` support entry in `fig:newton`.
- **Counterexample witnesses**:
  - `jordanBlock_quad_coeff_counterexample` (`SVDJordanErrataWitnesses.lean`): `2 × 2` nilpotent Jordan block with `E = \mathrm{diag}(1, -1)`, where `\det(J + \varepsilon E) = -\varepsilon^2` has coefficient `-1` rather than `+1`.
  - `jordanBlock_alternating_sign_3x3_counterexample` (`SVDJordanErrataWitnesses.lean`): `3 × 3` commutator perturbations `E_A` (false positive: printed sum `2 \neq 0` while unweighted sum is `0` and all eigenvalues satisfy `\|\lambda\| \le 2\|\varepsilon\|`) and `E_B` (false negative: printed sum `0` while unweighted sum is `2 \neq 0` and genuine `\Theta(\|\varepsilon\|^{2/3})` splitting occurs).
- **Amended formalization**: `det_jordanBlock_add_smul_quad_coeff` in `JordanBlockCharpoly.lean` and `mem_newtonSupport_zero_two_iff`, `newtonPolygon_lower_hull_slope_eq`, `repaired_jordanBlock_eigenvalue_splitting` in `JordanBlockSplitting.lean`.

## Source & Attribution

- **Title**: *Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices*
- **Author(s)**: Francesco Hrobat, Yuji Nakatsukasa
- **Copyright**: Copyright © 2026 Francesco Hrobat, Yuji Nakatsukasa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.22084 (`arXiv:2602.22084v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source file**: `main.tex` (up to `\end{document}` at line 1338; `ex_shared.tex` provides shared template declarations, and the numerical experiment tables in `experiments/` and empirical figures `fig:unif`, `fig:sqrroot`, `fig:sqr`, the plot on lines 1044–1065, and `fig:jordan` are outside mathematical theorem scope, while the Newton diagram `fig:newton` on lines 1264–1299 is formalized in `JordanBlockSplitting.lean`).
- **Statement discrepancies**: Twelve statement discrepancies in the compiled preprint (missing absolute values, reversed signs, missing complex conjugation, static-versus-parameterized subspace definitions, omitted spectral separation hypotheses, swapped indices, and an alternating permutation sign in the Jordan-block condition) are resolved in the formal theorems and accompanied by thirteen compiling counterexample witnesses; see `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2602_22084.lean`](Papers/arxiv_2602_22084/) | Root umbrella | Public re-export of all 14 modules |
| [`TangentSpace.lean`](Papers/arxiv_2602_22084/TangentSpace.lean) | Sec. 2 (`sec:descrtang`, `thm:chartang`) | `IsIsospectralTangent`, `aeval_mul_sub_mul_aeval`, eigenvector tangent characterization, block Sylvester reduction (`existsUnique_blockOffDiag_commutator_complex`), similarity reduction & `ℓ₂` condition bounds |
| [`SmoothEigenpairBranch.lean`](Papers/arxiv_2602_22084/SmoothEigenpairBranch.lean) | Sec. 3.1 (`sub:preli`, `lem:zerodiag`–`lem:groupinv`, `def:t`, `lem:derivative`) | `canonicalCommutatorPartner`, `exists_diagonal_commutator_iff`, pseudoinverse & group-inverse column formulas, smooth contraction/implicit-function branch `(eigBranchVal, eigBranchRightVec, eigBranchLeftVec)`, eigenvalue derivative |
| [`AsymptoticAndEigenvectorBounds.lean`](Papers/arxiv_2602_22084/AsymptoticAndEigenvectorBounds.lean) | Sec. 3.1–3.2 (`lem:asympvec`, `eq:x_ir_i`, `eq:eigeneq`, `thm:boundeigenvec`) | Non-asymptotic eigenvector residual bounds (`norm_eigResidual0_le`–`norm_eigResidual2_le`, `thm_boundeigenvec`), `O((|t| ‖E‖)^3)` eigenvector and `O((|t| ‖E‖)^4)` eigenvalue expansions, trace conservation |
| [`EigenvalueBounds.lean`](Papers/arxiv_2602_22084/EigenvalueBounds.lean) | Sec. 3.2 (`thm:boundeige2`) | Biorthogonal denominator decomposition, derivative norm bound, repaired integrated eigenvalue bound `thm_boundeige2` |
| [`HigherOrderEigenvalueBounds.lean`](Papers/arxiv_2602_22084/HigherOrderEigenvalueBounds.lean) | Sec. 3.3 | Cubic (`C₁ = 56/9`) and quartic (`C₂ = 3379/243`) non-asymptotic eigenvalue bounds under `4 * ‖E‖ ≤ eigGap d i`, including commutator-partner and universe-polymorphic formulations |
| [`GenericPerturbation.lean`](Papers/arxiv_2602_22084/GenericPerturbation.lean) | Sec. 4 (`sec:gener`) | `offDiagPart` / `Matrix.diagPart` orthogonal decomposition, generic residual identities, non-asymptotic cubic bounds, shifted eigenpair branch `genEigBranch*`, `O(t^3)` expansions |
| [`BlockDiagonalBounds.lean`](Papers/arxiv_2602_22084/BlockDiagonalBounds.lean) | Sec. 5 (`sec:2x2`, `thm:blkdiag`, `sub:d1notidentity`) | `blockSpectralGap`, `approxSubspace`, scalar-block eigenspace bounds (`norm_blockResidual_le_of_scalar_diag`, `norm_sub_starProjection_approxSubspace_cluster`), non-scalar cluster bound (`norm_blockResidual_le_of_diag_ball`) |
| [`HermitianPerturbation.lean`](Papers/arxiv_2602_22084/HermitianPerturbation.lean) | Sec. 6 (`sec:hermi`, `thm:blkeigen`, `thm:blkvecherm`) | Exponential-flow commutator bound `abs_eigenvalues₀_add_commutator_le`, `re_inner_skewHermitian_self`, Rademacher/Weyl block Hermitian eigenvalue bound (`eigenvalues₀_block_hermitian_sub_le`), cubic eigenvector bound (`norm_blockResidual_hermitian_le`) |
| [`SingularValueTangent.lean`](Papers/arxiv_2602_22084/SingularValueTangent.lean) | Sec. 7.1–7.4 (`sec:svd`) | `IsSVDTangent`, `re_inner_svdTangent_eq_zero`, conjugated `svdTangentLeftPartner` / `svdTangentRightPartner`, unitary-flow bound `abs_singularValues_sub_svdTangent_le`, Jordan–Wielandt unitary reduction `jordanWielandtUnitary_conj_blockDilation` |
| [`SingularValueAsymptotics.lean`](Papers/arxiv_2602_22084/SingularValueAsymptotics.lean) | Sec. 7.5–7.6 (`eq:asympsingular`) | Zero-padding invariance, lower-block bound `abs_singularValues_sub_of_lowerBlock_le`, `jwCommutatorPartner`, repaired second-order expansion `isBigO_singularValues_secondOrder`, symmetric/antisymmetric simplifications |
| [`JordanBlockCharpoly.lean`](Papers/arxiv_2602_22084/JordanBlockCharpoly.lean) | Sec. 8.1 (`sec:jordan`) | Subdiagonal zero-sum characterization, upper-triangular Toeplitz kernel uniqueness, bivariate characteristic polynomial, linear vanishing, exact `ε^2 t^0` coefficient `det_jordanBlock_add_smul_quad_coeff` |
| [`JordanBlockSplitting.lean`](Papers/arxiv_2602_22084/JordanBlockSplitting.lean) | Sec. 8.2 (`fig:newton`, `eq:condjordan`) | `newtonSupport`, lower-hull slope `2/n` (`newtonPolygon_lower_hull_ineq`, `newtonPolygon_lower_hull_slope_eq`), `O(‖ε‖^(2/n))` upper bound, repaired two-sided `Θ(‖ε‖^(2/n))` splitting theorem |
| [`ErrataWitnesses.lean`](Papers/arxiv_2602_22084/ErrataWitnesses.lean) | Sec. 3–5 formalization notes | Six compiling matrix counterexample witnesses and repaired-bound verifications |
| [`SVDJordanErrataWitnesses.lean`](Papers/arxiv_2602_22084/SVDJordanErrataWitnesses.lean) | Sec. 6–8 formalization notes | Seven compiling matrix counterexample witnesses and repaired-statement verifications |

## Upstream Libraries Reused

The formalization builds directly on canonical matrix, spectral, and operator-norm types and results from `Mathlib`, `TauCeti` (`TauCeti.Analysis.Matrix.{L2OpNorm, SingularValues, Eigenvalues.Basic, Eigenvalues.Interlacing}`, `TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung`), and `PaperLib` (`PaperLib.Analysis.Matrix.{Perturbation, BlockPerturbation, JordanWielandtSpectrum, Keldysh}`, `PaperLib.NumericalAnalysis.LinearAlgebra.{CoupledSylvester, Splitting}`, `PaperLib.LinearAlgebra.Matrix.{GeneralizedInverse, GroupInverse}`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2602_22084'
lake exe axioms --module 'Papers.arxiv_2602_22084'
```
