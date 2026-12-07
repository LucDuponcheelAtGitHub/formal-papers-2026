# Exact Solution of the (2+1)-Dimensional Damping Forcing Coupled Burgers Equation (`arXiv:2601.13634v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Prasanta Chatterjee, Nanda Kanan Pal, Dipan Saha, and Santanu Raut, *"Exact solution of the (2+1)-dimensional damping forcing coupled Burgers equation by using Darboux transformation"* (`arXiv:2601.13634v1`, arXiv `math.AP`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`).

## Scope

- All mathematical definitions, compatibility/zero-curvature integrability equivalences, one-fold and $N$-fold Wronskian Darboux covariance theorems, and closed-form one-fold and two-fold wave solutions in Sections 1–4 of `arXiv:2601.13634v1` (`Damping_FC_Burger..tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The abstract mentions graphical demonstration of damping and forcing effects on wave profiles, and the compiled arXiv TeX source contains no figure environments or image files; no formal mathematical claims are omitted.
- Four typographical discrepancies in the closed-form wave envelopes of Sections 4.1–4.2 (`\Theta_1`, `\Theta_4`, `\Theta_6`, and `v[2]`/`\Gamma`) are documented with repaired expressions and compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2601_13634.SliceCalculus` | Section 1 (Eq. (1)), Section 4.1 | Three-variable slice calculus (`partialX`, `partialY`, `partialT`), variable coefficients `P(t), R(t), S(t), T(t)`, DFCB residuals (`dfcbEq1Residual`, `dfcbEq2Residual`), solution predicates (`IsDfcbSolutionAt`, `IsDfcbSolution`), and homogeneous seed `u = v = H(t)`. |
| `Papers.arxiv_2601_13634.LaxPair` | Section 2 (Eqs. (2)–(3)) | Third-order scalar Lax operators `L` and `M` (`laxL`, `laxM`), Lax pair solution predicates (`IsLaxPairSolutionAt`, `IsLaxPairSolution`), zero-curvature operator `(L_t - M_y + LM - ML)\psi`, and two-way zero-curvature integrability equivalence. |
| `Papers.arxiv_2601_13634.Darboux` | Section 3, Theorem 1 (Eq. (4)) | One-fold Darboux transformation (`darbouxCoeff`, `oneFoldDarbouxEigen`, `oneFoldDarbouxU`, `oneFoldDarbouxV`), gauge normalization `(w - H(t))/\Lambda(t)`, Lax residual intertwining, Lax covariance, and DFCB solution invariance. |
| `Papers.arxiv_2601_13634.SpatialWronskian` | Section 3, Theorem 2 (Eq. (15)), Section 4.2 (Eq. (34)) | Spatial `x`-derivative Wronskians (`spatialWronskian`), `N`-fold Wronskian Darboux maps (`nFoldDarbouxEigen`, `nFoldDarbouxU`, `nFoldDarbouxV`), `N = 0, 1, 2` explicit reductions, `K \to K + 1` recurrences, and smoothness preservation. |
| `Papers.arxiv_2601_13634.NFoldDarboux` | Section 3, Theorem 2 (Eq. (15)) | Inductive proof of `N`-fold Lax pair covariance (`isLaxPairSolution_nFoldDarboux`), `N`-fold DFCB solution invariance (`isDfcbSolution_nFoldDarboux`), and a globally smooth nowhere-singular two-soliton witness (`twoSolitonWitness_spec`). |
| `Papers.arxiv_2601_13634.OneFoldWave` | Section 4.1 (Eqs. (31)–(32)) | Three-wave exponential-trigonometric seed Lax eigenfunction (`seedWaveEigen`), closed-form one-fold wave solution (`oneFoldWaveU`, `oneFoldWaveV`), regular-domain and global classical DFCB verification (`isDfcbSolutionAt_oneFoldWave`, `isDfcbSolution_oneFoldWave`, `oneFoldWave_periodic_witness`), and disproof witness for printed `\Theta_1` (`oneFoldWaveUPrinted_counterexample`). |
| `Papers.arxiv_2601_13634.TwoFoldWave` | Section 4.2 (Eqs. (33)–(37)) | Closed-form two-fold wave envelopes (`twoFoldTheta3`, `twoFoldTheta4`, `twoFoldTheta5`, `twoFoldTheta6`, `twoFoldGamma`) and potentials (`twoFoldWaveU`, `twoFoldWaveV`), regular-domain and global classical DFCB verification (`isDfcbSolutionAt_twoFoldWave`, `isDfcbSolution_twoFoldWave`, `twoFoldWave_witness`), and disproof witnesses for printed `\Theta_4`, `\Theta_6`, and `v[2]`/`\Gamma` (`twoFoldWave_printed_counterexamples`). |

## Key Declarations

- `Papers.arxiv_2601_13634.IsDfcbSolutionAt`, `Papers.arxiv_2601_13634.IsDfcbSolution` (`SliceCalculus.lean`)
- `Papers.arxiv_2601_13634.zeroCurvatureOp_eq_zero_iff_isDfcbSolutionAt`, `Papers.arxiv_2601_13634.zeroCurvatureOp_eq_zero_iff_isDfcbSolution` (`LaxPair.lean`)
- `Papers.arxiv_2601_13634.isLaxPairSolution_oneFoldDarboux`, `Papers.arxiv_2601_13634.isDfcbSolution_oneFoldDarboux` (`Darboux.lean`)
- `Papers.arxiv_2601_13634.nFoldDarbouxEigen`, `Papers.arxiv_2601_13634.nFoldDarbouxU`, `Papers.arxiv_2601_13634.nFoldDarbouxV` (`SpatialWronskian.lean`)
- `Papers.arxiv_2601_13634.isLaxPairSolution_nFoldDarboux`, `Papers.arxiv_2601_13634.isDfcbSolution_nFoldDarboux`, `Papers.arxiv_2601_13634.twoSolitonWitness_spec` (`NFoldDarboux.lean`)
- `Papers.arxiv_2601_13634.oneFoldWaveU_eq_oneFoldDarbouxU`, `Papers.arxiv_2601_13634.oneFoldWaveV_eq_oneFoldDarbouxV`, `Papers.arxiv_2601_13634.isDfcbSolutionAt_oneFoldWave`, `Papers.arxiv_2601_13634.oneFoldWave_periodic_witness`, `Papers.arxiv_2601_13634.oneFoldWaveUPrinted_counterexample` (`OneFoldWave.lean`)
- `Papers.arxiv_2601_13634.twoFoldWaveU_eq_nFoldDarbouxU`, `Papers.arxiv_2601_13634.twoFoldWaveV_eq_nFoldDarbouxV`, `Papers.arxiv_2601_13634.isDfcbSolutionAt_twoFoldWave`, `Papers.arxiv_2601_13634.twoFoldWave_witness`, `Papers.arxiv_2601_13634.twoFoldWave_printed_counterexamples` (`TwoFoldWave.lean`)

## Formalization Notes

The following typographical discrepancies were identified in `Damping_FC_Burger..tex` (`arXiv:2601.13634v1`) when verifying the closed-form one-fold and two-fold Darboux wave formulas in Section 4 against the Darboux transformation formulas in Section 3 (Theorems 1 and 2, Eqs. (4) and (15)).

### 1. Section 4.1 (`\Theta_1` in `u[1]`, line 294)

- **Source location**: `Damping_FC_Burger..tex`, Section 4.1, unnumbered display at lines 294–295:
  $$\Theta_1 = k_1^2 e^{d_2}\Big[(c_2^2 + c_3^2) e^{d_2} + c_1 c_3 e^{d_1} \cos\xi_3 + c_1 c_2 e^{d_1} \cos\xi_3\Big].$$
- **Note**: The last term repeats $\cos\xi_3$ instead of $\sin\xi_3$. Evaluating $u[1] = H(t) + 3\Lambda(t)\partial_x^2 \log \psi_1$ directly from $\psi_1 = e^{k_1 x}\Theta$ yields
  $$\Theta_1 = k_1^2 e^{d_2}\Big[(c_2^2 + c_3^2) e^{d_2} + c_1 c_3 e^{d_1} \cos\xi_3 + c_1 c_2 e^{d_1} \sin\xi_3\Big].$$
- **Formalization & Counterexample**:
  - Amended formula: `Papers.arxiv_2601_13634.waveTheta1` and `Papers.arxiv_2601_13634.oneFoldWaveU` (`OneFoldWave.lean`), proved equal to `oneFoldDarbouxU` in `oneFoldWaveU_eq_oneFoldDarbouxU` and shown to solve the DFCB system in `isDfcbSolutionAt_oneFoldWave`.
  - Verbatim printed formula & counterexample: `Papers.arxiv_2601_13634.waveTheta1Printed`, `Papers.arxiv_2601_13634.oneFoldWaveUPrinted`, and `Papers.arxiv_2601_13634.oneFoldWaveUPrinted_counterexample` (`OneFoldWave.lean`). For $H \equiv 0$, $\Lambda \equiv 1$, and $(c_1, c_2, c_3, k_1) = (1, 1, 0, 1)$ at $(x, y, t) = (0, 0, 0)$, all standing hypotheses hold ($\Theta(0,0,0) = 1 \ne 0$), while `oneFoldWaveUPrinted` evaluates to $-6$ (versus $-3$ for `oneFoldDarbouxU`) and fails the first DFCB equation with residual $-9 \ne 0$.

### 2. Section 4.2 (`\Theta_6`, line 343)

- **Source location**: `Damping_FC_Burger..tex`, Section 4.2, Eq. (37), line 343:
  $$\Theta_6 = -k_1 \Theta_7^{(1)} \Theta^{(2)} + k_2 \Theta^{(1)} \Big(p_1 e^{r_1} + (p_2 + p_3) e^{r_2} \cos\xi_3 + (p_2 - p_3) e^{r_2} \sin\xi_3\Big).$$
- **Note**: The final factor prints $\cos\xi_3$ and $\sin\xi_3$ (phases of $\psi_1$) instead of $\cos\delta_3$ and $\sin\delta_3$ (phases of $\psi_2$), whereas the identical factor in $\Theta_3$ (Eq. (36), lines 328–329) uses $\delta_3$. Expanding $W(\psi_1, \psi_2) = \psi_1 \partial_x \psi_2 - (\partial_x \psi_1)\psi_2 = e^{(k_1 + k_2)x}\Theta_6$ gives $\cos\delta_3$ and $\sin\delta_3$.
- **Formalization & Counterexample**:
  - Amended formula: `Papers.arxiv_2601_13634.twoFoldTheta6` (`TwoFoldWave.lean`), proved to satisfy $W(\psi_1, \psi_2) = e^{(k_1 + k_2)x}\Theta_6$ in `spatialWronskian_twoFoldSeed`.
  - Verbatim printed formula & counterexample: `Papers.arxiv_2601_13634.twoFoldTheta6Printed` and the second conjunct of `Papers.arxiv_2601_13634.twoFoldWave_printed_counterexamples` (`TwoFoldWave.lean`). For $(c_1, c_2, c_3, k_1) = (1, 0, 0, 1)$ and $(p_1, p_2, p_3, k_2) = (0, 1, 0, 2)$ at $(\pi/2, 0, 0)$, $\Theta_6 = -2 \ne 0$ whereas `twoFoldTheta6Printed` evaluates to $2$.

### 3. Section 4.2 (`\Theta_4` in `u[2]`, line 339)

- **Source location**: `Damping_FC_Burger..tex`, Section 4.2, Eq. (37), lines 338–339:
  $$\Theta_4 = \Big[k_1 \Theta_7^{(1)} \Theta^{(2)} - k_2 \Theta^{(1)} \big(p_1 e^{r_1} + p_2 e^{r_2}(\cos\delta_3 + \sin\delta_3) + 2 p_3 e^{r_2}(\cos\delta_3 - \sin\delta_3)\big)\Big]^2.$$
- **Note**: The coefficient $2$ in $+2 p_3 e^{r_2}(\cos\delta_3 - \sin\delta_3)$ is extraneous; $\partial_x^2 \log W(\psi_1, \psi_2) = \Theta_3 / \Theta_4$ requires $\Theta_4 = \Theta_6^2$ with unit coefficient on $p_3$.
- **Formalization & Counterexample**:
  - Amended formula: `Papers.arxiv_2601_13634.twoFoldTheta4` and `Papers.arxiv_2601_13634.twoFoldWaveU` (`TwoFoldWave.lean`), proved equal to `nFoldDarbouxU` in `twoFoldWaveU_eq_nFoldDarbouxU`.
  - Verbatim printed formula & counterexample: `Papers.arxiv_2601_13634.twoFoldTheta4Printed`, `Papers.arxiv_2601_13634.twoFoldWaveUPrinted`, and the first conjunct of `Papers.arxiv_2601_13634.twoFoldWave_printed_counterexamples` (`TwoFoldWave.lean`). For $H \equiv 0$, $\Lambda \equiv 1$, $(c_1, c_2, c_3, k_1) = (1, 0, 0, 1)$, and $(p_1, p_2, p_3, k_2) = (0, 0, 1, 2)$ at $(0, 0, 0)$, $\Theta_4 = 1$ whereas `twoFoldTheta4Printed` evaluates to $9$, yielding `twoFoldWaveUPrinted` $= -20/3 \ne -60 =$ `nFoldDarbouxU`.

### 4. Section 4.2 (`v[2]` and `\Gamma`, lines 318 and 324)

- **Source location**: `Damping_FC_Burger..tex`, Section 4.2, Eqs. (35)–(36), lines 318 and 324:
  $$v[2] = H(t) + \frac{3\Lambda(t)\Gamma}{\Theta^3 \Theta_3 \Theta_4^2 \Theta_6},$$
  $$\Gamma = \Theta\Theta_3^2\Theta_4\Theta_5 - \Theta^2\Theta_3^2\Theta_4\Theta_6\Theta_7 + \Theta\Theta_1\Theta_3\Theta_4\Theta_4^2\Theta_5 - \Theta_1\Theta_3\Theta_4^2\Theta_6\Theta_7 - \Theta^3\Theta_2\Theta_4^2\Theta_6 + \Theta^3\Theta_3\Theta_4\Theta_6\Theta_{3,x} - \Theta^3\Theta_3^2\Theta_6\Theta_{4,x}.$$
- **Note**: Expanding Eq. (34) (lines 308–313) over the common denominator $\Theta^3 \Theta_4^2 \Theta_6$ (without an extra factor of $\Theta_3$ in the denominator) gives
  $$v[2] = H(t) + \frac{3\Lambda(t)\Gamma}{\Theta^3 \Theta_4^2 \Theta_6},$$
  $$\Gamma = \Theta^3 \Theta_3 \Theta_4 \Theta_5 - k_1 \Theta^2 \Theta_3 \Theta_4 \Theta_6 \Theta_7 + \Theta \Theta_1 \Theta_4^2 \Theta_5 - k_1 \Theta_1 \Theta_4^2 \Theta_6 \Theta_7 - \frac{1}{2}\Theta_2 \Theta_4^2 \Theta_6 + \Theta^3 \Theta_4 \Theta_6 \Theta_{3,x} - \Theta^3 \Theta_3 \Theta_6 \Theta_{4,x},$$
  accounting for $\partial_x \log \psi_1 = k_1 \Theta_7 / \Theta$ (factor $k_1$ on $\Theta_7$) and $(\partial_x \log \psi_1)(\partial_x^2 \log \psi_1) + \partial_x^3 \log \psi_1 = -\Theta_2 / (2\Theta^3)$ (factor $1/2$ on $\Theta_2$).
- **Formalization & Counterexample**:
  - Amended formula: `Papers.arxiv_2601_13634.twoFoldGamma` and `Papers.arxiv_2601_13634.twoFoldWaveV` (`TwoFoldWave.lean`), proved equal to `nFoldDarbouxV` in `twoFoldWaveV_eq_nFoldDarbouxV`.
  - Verbatim printed formula & counterexample: `Papers.arxiv_2601_13634.twoFoldGammaPrinted`, `Papers.arxiv_2601_13634.twoFoldWaveVPrinted`, and the third conjunct of `Papers.arxiv_2601_13634.twoFoldWave_printed_counterexamples` (`TwoFoldWave.lean`). For $H \equiv 0$, $\Lambda \equiv 1$, $(c_1, c_2, c_3, k_1) = (2, 0, 0, 1)$, and $(p_1, p_2, p_3, k_2) = (2, 1, 0, 2)$ at $(0, 0, 0)$, all standing hypotheses hold ($\Theta = 2 \ne 0$, $\Theta_6 = 8 \ne 0$) and the three earlier typos vanish ($\Theta_1 = \Theta_1^{\mathrm{printed}} = 0$, $\Theta_4^{\mathrm{printed}} = \Theta_4 = 64$, $\Theta_6^{\mathrm{printed}} = \Theta_6 = 8$), isolating the `v[2]`/`\Gamma` discrepancy where `twoFoldWaveVPrinted` evaluates to $147/32$ versus $-105/8$ for `nFoldDarbouxV`.

## Source & Attribution

- **Title**: *Exact solution of the (2+1)-dimensional damping forcing coupled Burgers equation by using Darboux transformation*
- **Author(s)**: Prasanta Chatterjee, Nanda Kanan Pal, Dipan Saha, Santanu Raut
- **Copyright**: Copyright © 2026 Prasanta Chatterjee, Nanda Kanan Pal, Dipan Saha, Santanu Raut (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.13634 (`arXiv:2601.13634v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
