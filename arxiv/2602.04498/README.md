# Painlevé Solitons of the AKNS System and Irrational Algebraic Solitons of NLS Equations

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Painlevé solitons of AKNS system and irrational algebraic solitons of NLS equations* by Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren Wang, and S. Y. Lou (`arXiv:2602.04498v3`).

## Formalization Notes

This document records typographical and algebraic discrepancies found in the compiled LaTeX source `NLSE.tex` of Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren Wang, and S. Y. Lou, *Painlevé solitons of AKNS system and irrational algebraic solitons of NLS equations* (`arXiv:2602.04498v3`), together with the corresponding Lean 4 counterexample theorems and formalizations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Items 1–11 below are minor repairable typographical or algebraic discrepancies in intermediate formulas or parameter signs: the adjusted expressions are formally proved along with every sound downstream theorem.
- Item 12 (`NLSE.tex:198`) is a refuted assertion stating that neither $\mathscr{P}(d\xi,\ g_2,\ g_3)$ nor $\mathrm{sn}(d\xi,\ k)$ is a permissible choice for $J$ in the NLS reduction; explicit counterexamples constructing genuine focusing NLS solutions for both choices are proved under standard Lean axioms and summarized below (`### 12.` and [Refuted Section 3.1 Exclusion](#refuted-section-31-exclusion)).

### Refuted Section 3.1 Exclusion

- **Section 3.1 elliptic-function exclusion for NLS (`NLSE.tex:198`, `arXiv:2602.04498v3`)**: Following `eq:rH`, the paper asserts: *"However, for the NLS equation, neither $\mathscr{P}(d\xi,\ g_2,\ g_3)$ nor $\mbox{sn}(d\xi,\ k)$ is a permissible choice for $J$."* Both exclusions are formally disproved under standard Lean axioms in `Papers.arxiv_2602_04498.ellipticWave_sn_nls_counterexample` (global smooth positive real `IsNLSSolutionAt 1` and `IsAKNSSolutionAt 1` on $\mathbb{R} \times \mathbb{R}$ from `TauCeti.Real.jacobiSn`) and `Papers.arxiv_2602_04498.ellipticWave_weierstrassP_nls_counterexample` (smooth positive real `IsNLSSolutionAt 1` and `IsAKNSSolutionAt 1` on a non-degenerate strip from `UpperHalfPlane.I.periodPair.weierstrassP` with real $g_2$ and $g_3 = 0$) in `EllipticPermissibility.lean`.
- **Downstream results not formalized (depend on refuted `NLSE.tex:198` exclusion)**: None (the subsequent Jacobi $\mathrm{cn}^2$ periodic-wave construction `eq:rc`–`eq:rcn` at `NLSE.tex:200–216` is independent and is fully formalized).

---

### 1. Missing factor `φ` in the `q`-relation (`eq:q`, `NLSE.tex:150`)

- **Source formula (`NLSE.tex:150`)**:
  $$q = -\frac{\phi^2}{\psi^2} p + \frac{2 b^{3/2}(2\lambda T + b X)}{T \psi} - \frac{2\sqrt{b} F}{T \psi^2}.$$
- **Note**: Solving $\sigma^f = F - X f_x - T f_t = 0$ with $f_x = \phi\psi$ and (`eq:ft`) yields a factor of $\phi$ in the middle term.
- **Formalized counterexample**: `Papers.arxiv_2602_04498.eq_q_literal_counterexample` (`LaxSymmetry.lean`) constructs a smooth global symmetry-invariant solution of the extended AKNS system on which the literal printed `eq:q` fails.
- **Formalization**:
  $$q = -\frac{\phi^2}{\psi^2} p + \frac{2 b^{3/2}(2\lambda T + b X)\phi}{T \psi} - \frac{2\sqrt{b} F}{T \psi^2},$$
  proved in `Papers.arxiv_2602_04498.dynSystem_of_symmetryInvariance`.

### 2. Denominator `4 T^2` instead of `2 T^2` in `φ_t` (`eq:tdyn`, `NLSE.tex:137`)

- **Source formula (`NLSE.tex:137–138`)**: Prints $-\frac{i \phi}{4 T^2}[4 b X^2 + T(2\sqrt{b} f m + 2 c \lambda x - 2 c i + n i - \phi_0 i + 6\lambda X)]$ in $\phi_t$.
- **Note**: Eliminating $\phi_x$ from $\sigma^\phi = \Phi - X \phi_x - T \phi_t = 0$ gives prefactor $-\frac{i \phi}{2 T^2}$ rather than $-\frac{i \phi}{4 T^2}$.
- **Formalized counterexample**: `Papers.arxiv_2602_04498.eq_tdyn_phi_t_literal_counterexample` (`LaxSymmetry.lean`).
- **Formalization**: Replace $\frac{i \phi}{4 T^2}$ by $\frac{i \phi}{2 T^2}$; proved in `Papers.arxiv_2602_04498.dynSystem_of_symmetryInvariance`.

### 3. Case 1 elliptic soliton fields `q`, `ζ`, and `f` (`eq:f`, `NLSE.tex:157–169`)

- **Source formulas**:
  1. `NLSE.tex:158` prints $q = \frac{b m}{x_0 A^2 H}[\frac{1}{2} b H_\xi - A b H^2 \tanh(\zeta) + i(2 b\lambda - x_0) + i x_0]\exp(\phi_0 t + K)$, omitting the factor $H$ on $i(2 b \lambda - x_0)$.
  2. `NLSE.tex:164` writes $\zeta = F_1 - x_0 t$ without the amplitude factor $A$, and `NLSE.tex:162` writes $f = \frac{x_0 A}{2\sqrt{-b} m}(2\tanh(\zeta) + n)$, multiplying $n$ by $x_0 A$.
- **Formalized counterexamples**: `Papers.arxiv_2602_04498.eq_f_q_literal_counterexample` and `Papers.arxiv_2602_04498.eq_f_zeta_and_f_literal_counterexample` (`EllipticSolitons.lean`).
- **Formalization**: $\zeta = A(F_1 - x_0 t)$, $i(2 b\lambda - x_0) H + i x_0$ inside $q$, and $f = \frac{2 x_0 A \tanh(\zeta) + n}{2\sqrt{-b} m}$. Proved in `Papers.arxiv_2602_04498.ellipticSoliton_isAKNSSolutionAt`, `ellipticSoliton_isAKNSLaxPairAt`, `ellipticSoliton_isAuxFieldAt`, `ellipticSoliton_f_tdyn`, `ellipticSoliton_symmetryInvariance`, `ellipticSoliton_dynSystem`, and `ellipticSoliton_isNLSSolutionAt`.

### 4. Sign of the `t`-exponent in Case 2 eigenfunction `ψ` (`eq:PIV`, `NLSE.tex:179`)

- **Source formula (`NLSE.tex:179`)**: In `v3`, the spurious $\pm\frac{1}{2}\ln t$ and $-\frac{1}{4}\ln t$ terms inside $\exp(\cdots)$ were removed and `p`, `q`, `φ` match, while `ψ` prints $\psi = \frac{2 A^2}{m \sqrt{-b}} \sqrt{F_{2,\eta}} t^{-\frac{\phi_0}{4}} \operatorname{sech}[A(\ln t + F_2)] \exp[-\frac{1}{2}\varphi]$.
- **Note**: Compatibility with $f_x = \phi \psi$ and $\phi \propto t^{-\frac{1}{2} - \frac{\phi_0}{4}}$ requires $\psi$ to carry $t^{+\frac{\phi_0}{4}}$ so that $\phi\psi \propto t^{-1/2} = \eta_x$ for all $\phi_0$ (the `v3` exponent agrees only at $\phi_0 = 0$).
- **Formalized counterexample**: `Papers.arxiv_2602_04498.eq_PIV_psi_literal_counterexample` (`PainleveIVSolitons.lean`) constructs an explicit exact Case 2 AKNS/Lax/auxiliary-field solution at $\phi_0 = -1$ and $(x, t) = (1, 16)$ on which the repaired `pivPsi` satisfies all equations while `v3`'s literal $t^{-\phi_0/4}$ fails `IsAuxFieldAt`.
- **Formalization**: Replace $t^{-\frac{\phi_0}{4}}$ by $t^{+\frac{\phi_0}{4}}$; proved in `Papers.arxiv_2602_04498.pivSoliton_isAuxFieldAt`, `pivSoliton_isAKNSLaxPairAt`, `pivSoliton_symmetryInvariance`, and `pivSoliton_dynSystem`.

### 5. Prefactor `√(-b)` vs. `i b` in `K_η` (`eq:F`, `NLSE.tex:184`)

- **Source formula (`NLSE.tex:184`)**: Prints $K_\eta = \sqrt{-b}(\frac{\eta}{2} - F_{2,\eta}^{-1})$.
- **Note**: For $b = 1$, $\sqrt{-b} = i = i b$, but for $b = -1$, $\sqrt{-b} = 1 \neq -i = i b$, which violates the AKNS PDE (and contradicts the paper's own formula $K(\eta) = \frac{1}{6} i b \eta^2 + i \varphi_0$ on `NLSE.tex:235`).
- **Formalized counterexample**: `Papers.arxiv_2602_04498.eq_F_K_eta_literal_counterexample` (`PainleveIVSolitons.lean`).
- **Formalization**: $K_\eta = i b (\frac{\eta}{2} - F_{2,\eta}^{-1})$, valid for both $b = \pm 1$; proved in `Papers.arxiv_2602_04498.pivSoliton_isAKNSSolutionAt` and `pivSoliton_of_exp_log`.

### 6. Denominator factors in the Jacobi `cn²` elliptic-wave parameters (`eq:rc`, `NLSE.tex:201–208`)

- **Source formulas (`NLSE.tex:201–208`)**:
  - $\phi_0$ prints $+\frac{a_0 - a_1}{a_0 + a_1} d^2$ instead of $+\frac{a_0 - a_1}{4(a_0 + a_1)} d^2$;
  - $c_1$ prints denominator $a_0 a_1 (a_0 + a_1)$ instead of $a_0 a_1 (a_0 + a_1)^2$ in its second term;
  - $\lambda$ prints denominator $a_0 a_1 (a_0 + a_1)$ instead of $4 a_0 a_1 (a_0 + a_1)$ in its third term.
- **Formalized counterexample**: `Papers.arxiv_2602_04498.eq_rc_literal_counterexample` (`EllipticWaves.lean`).
- **Formalization**: `rcPhi0`, `rcC1`, `rcLam` with the restored factors `4` and `(a₀ + a₁)`; proved in `Papers.arxiv_2602_04498.ellipticWaveH_satisfies_quarticODE`, `ellipticWaveH_isNLSSolutionAt`, and `ellipticWaveH_isNLSSolutionAt_witness`.

### 7. Rational Painlevé IV seed `w = z⁻¹` vs. `w = -(2/3) z` (`NLSE.tex:235`)

- **Source claim (`NLSE.tex:235`)**: States that $w = z^{-1}$ yields $F_2 = 6\ln(a\eta)$, $A = \frac{1}{12}$, $\phi_0 = -1$ (corresponding via `Fw` to $(\alpha, \beta) = (0, -2/9)$).
- **Note**: $w(z) = z^{-1}$ solves Painlevé IV with $(\alpha, \beta) = (2, -2)$, not $(0, -2/9)$, and under `Fw` gives $F_{2,\eta} \propto \eta$, not $6/\eta$.
- **Formalized counterexample**: `Papers.arxiv_2602_04498.piv_w_inv_counterexample` (`PainleveIVSpecial.lean`).
- **Formalization**: The seed yielding $F_{2,\eta} = 6/\eta$ with $(\alpha, \beta) = (0, -2/9)$ is the linear rational solution $w(z) = -\frac{2}{3} z$; proved in `Papers.arxiv_2602_04498.painleveIV_linear_sol`, `piv_linear_gives_six_div`, and `fEqn_linear_sol`.

### 8. Reality reduction sign `q = b p^*` at `b = -1` (`NLSE.tex:189, 239, 249, 256, 274`)

- **Source claims**: Although `v3` adds a Remark (`NLSE.tex:189`) noting that all Section 2 results hold for the AKNS system at both $b = 1$ and $b = -1$ while $q = p^*$ requires care with $\sqrt{b}/\sqrt{-b}$, Section 3.2 (`NLSE.tex:239, 249, 256, 274`) still literally writes $q = p^*$ / NLS alongside general $b$ and $m = \frac{\sqrt{b}}{72}$ for `pPIV` and $p = q^*$ alongside $m = \frac{9}{8}\sqrt{b}$ for `ratp` (and similarly presents `p1PIV`, `p2PIV` as NLS solutions for $b = \pm 1$).
- **Note**: In the Case 2 ansatz `eq:PIV`, $|m|^2 = 4 A^4 > 0$ implies $q = b p^*$ rather than $q = p^*$. Thus at $b = 1$ the solutions satisfy the focusing NLS equation `eq:nls` ($p_t + \frac{1}{2} i p_{xx} - i|p|^2 p = 0$), whereas at $b = -1$ they satisfy the defocusing signed NLS equation $p_t - \frac{1}{2} i p_{xx} + i|p|^2 p = 0$ (`IsSignedNLSSolutionAt (-1) (-1)`) and the AKNS system (`IsAKNSSolutionAt (-1)` with $q = -p^*$), not `IsNLSSolutionAt (-1)`.
- **Formalized counterexamples**: `Papers.arxiv_2602_04498.eq_pPIV_b_neg_one_nls_counterexample` and `Papers.arxiv_2602_04498.eq_ratp_b_neg_one_nls_counterexample` (`AlgebraicSolitons.lean`).
- **Formalization**: Formalized uniformly as `IsSignedNLSSolutionAt b b` and `IsAKNSSolutionAt b` ($q = b p^*$) for $b^2 = 1$, and `IsNLSSolutionAt 1` at $b = 1$, in `pivSoliton_isSignedNLSSolutionAt`, `pPIV_isSignedNLSSolutionAt`, `pPIV_isAKNSSolutionAt`, `p1PIV_isSignedNLSSolutionAt`, `p1PIV_isAKNSSolutionAt`, `p2PIV_isSignedNLSSolutionAt`, `p2PIV_isAKNSSolutionAt`, `ratp_isSignedNLSSolutionAt`, and `ratp_isAKNSSolutionAt` (with focusing corollaries `*_isNLSSolutionAt`).

### 9. Missing denominator factor `3` in `p1PIV` (`NLSE.tex:251`)

- **Source formula (`NLSE.tex:250–253`)**: Prints denominator $t(x^4 + 9 t^2)[a x(x^4 + 45 t^2) + 45 t^{5/3}]$, omitting a factor of $3$.
- **Formalized counterexample**: `Papers.arxiv_2602_04498.eq_p1PIV_literal_counterexample` (`AlgebraicSolitons.lean`).
- **Formalization**: Restore the factor $3$ in the denominator (`3 * t * (x^4 + 9 * t^2) * D`); proved in `Papers.arxiv_2602_04498.p1PIV_isSignedNLSSolutionAt`, `p1PIV_isAKNSSolutionAt`, and `p1PIV_isNLSSolutionAt`.

### 10. Omitted `-i` and `x` factors in `p2PIV` (`NLSE.tex:256`)

- **Source formula (`NLSE.tex:255–258`)**: Prints $x\mu(567 x t^{7/3} - a\nu)$ in the numerator and $a\beta + 567 t^{7/3}$ in the denominator.
- **Note**: Matching the rational seed $F_{2,\eta}(\eta) = 6(\eta^8 + 54\eta^4 + 81)/(\eta(\eta^8 + 126\eta^4 - 567))$ requires $-i \cdot 567 x t^{7/3} - a\nu$ in the numerator and $a\beta + 567 x t^{7/3}$ in the denominator.
- **Formalized counterexample**: `Papers.arxiv_2602_04498.eq_p2PIV_literal_counterexample` (`AlgebraicSolitons.lean`).
- **Formalization**: Proved in `Papers.arxiv_2602_04498.p2PIV_isSignedNLSSolutionAt`, `p2PIV_isAKNSSolutionAt`, and `p2PIV_isNLSSolutionAt`.

### 11. Parabolic cylinder Painlevé IV and `F`-equation formulas (`Dnu`, `DF`, `NLSE.tex:281, 286–290`)

- **Source formulas**:
  - `Dnu` (`NLSE.tex:280–282`) prints $w = \frac{(2\nu+1)\mathcal{D}_{\nu+1}(\sqrt{2} z)}{\sqrt{2}\mathcal{D}_\nu(\sqrt{2} z)}$ with $\alpha = (\nu - \frac{1}{2})\delta$, $\beta = -\frac{1}{2}(2\nu+1)^2$.
  - `DF` (`NLSE.tex:286–290`) prints $F_2 = \frac{4\delta}{2\nu+1} \ln[\mathcal{D}_{\nu+1}(\frac{\sqrt{2}\delta(\delta_1 + i\delta_2)}{2}\eta)]$ with $A = \frac{\delta_3}{8}(2\nu+1)$, $\phi_0 = \frac{1}{2} b \delta \delta_1 \delta_2 (2\nu - 1) - 1$.
- **Note**: Both printed formulas fail their respective ODEs (`eq:piv` and `eq:F`). For Weber's equation `cylinder` ($u'' = (\frac{1}{4}\zeta^2 - \nu - \frac{1}{2})u$) at general complex order $\nu \in \mathbb{C}$, the Riccati solutions of Painlevé IV are $w(z) = \pm\sqrt{2} u'(\sqrt{2} z)/u(\sqrt{2} z) - z$ (yielding $(\alpha, \beta) = (-\nu, -2(\nu+1)^2)$ and $(-(\nu+1), -2\nu^2)$, and corresponding `F`-equation solutions via `Fw`). For the complex-order parabolic cylinder function $D_\nu(\zeta)$ (`parabolicCylinderD`, defined via Mathlib's `Complex.regularizedHGFun`) satisfying $D_\nu'(\zeta) = \frac{\zeta}{2} D_\nu(\zeta) - D_{\nu+1}(\zeta)$ and $D_{\nu+1}'(\zeta) = -\frac{\zeta}{2} D_{\nu+1}(\zeta) + (\nu+1) D_\nu(\zeta)$, this gives $w(z) = -\sqrt{2} D_{\nu+1}(\sqrt{2} z)/D_\nu(\sqrt{2} z)$ with $(\alpha, \beta) = (-\nu, -2(\nu+1)^2)$ (and $i$-rotated partner $w_+(z) = i\sqrt{2} D_{\nu+1}(i\sqrt{2} z)/D_\nu(i\sqrt{2} z)$ with $(\alpha, \beta) = (\nu, -2(\nu+1)^2)$), and $F_{2,\eta}(\eta) = \sqrt{2}(\delta_1 + i\delta_2) D_\nu(\sqrt{2} z)/D_{\nu+1}(\sqrt{2} z) = \frac{2}{\nu+1} \frac{d}{d\eta}\ln(e^{z^2/2} D_{\nu+1}(\sqrt{2} z))$ with $z = \frac{1}{2}(\delta_1 + i\delta_2)\eta$, $A = \frac{\delta_3}{4}(\nu+1)$, and $\phi_0 = -1 - b \delta_1 \delta_2 \nu$ ($\nu \in \mathbb{C}$, $\nu + 1 \neq 0$).
- **Formalized counterexamples**: `Papers.arxiv_2602_04498.eq_Dnu_literal_counterexample` and `Papers.arxiv_2602_04498.eq_DF_literal_counterexample` (`PainleveIVSpecial.lean`).
- **Formalization**: Proved in `Papers.arxiv_2602_04498.parabolicCylinder_riccati_neg`, `parabolicCylinder_riccati_pos`, `parabolicCylinder_isFEqnAt`, `parabolicCylinder_pos_isFEqnAt`, `parabolicCylinderD_ratio_isPainleveIVAt`, `parabolicCylinderD_ratio_plus_isPainleveIVAt`, `parabolicCylinderD_isFEqnAt`, `parabolicCylinderD_fEqn_eq_logDeriv`, `parabolicCylinderSoliton_isAKNSSolutionAt`, `pcTwo_isAKNSSolutionAt`, and `parabolicCylinder_akns_not_nls`.

### 12. Permissibility of `J = ℘(dξ; g₂, g₃)` and `J = sn(dξ, k)` for NLS (`NLSE.tex:198`)

- **Source claim (`NLSE.tex:198`)**: Asserts that for the Möbius ansatz $H(\xi) = (a_1 J + a_0)/(a_3 J + a_2)$ (`eq:rH`), choosing $J = \mathscr{P}(d\xi,\ g_2,\ g_3)$ or $J = \mathrm{cn}^2, \mathrm{sn}, \mathrm{cn}, \mathrm{dn}$ works for AKNS, *"However, for the NLS equation, neither $\mathscr{P}(d\xi,\ g_2,\ g_3)$ nor $\mbox{sn}(d\xi,\ k)$ is a permissible choice for $J$."*
- **Note**: Under the focusing NLS reality condition $b = 1$, $A^4 x_0^2 = m^2$, real $H(\xi) > 0$, real constants, and pure imaginary $\phi_0, K(\xi)$, positivity $H(\xi) > 0$ only requires $J$ to map a non-degenerate open interval (or all of $\mathbb{R}$) away from the denominator pole $a_3 J + a_2 = 0$ while matching a quartic ODE with $q_4 > 0$ and $q_0 < 0$. This is achieved both globally on $\mathbb{R} \times \mathbb{R}$ by $J(\xi) = \mathrm{sn}(d\xi, k)$ (e.g., $(a_0, a_1, a_2, a_3, d, k) = (17, 5, 26, 1, 23, 1/23)$) and on an open interval/strip by $J(\xi) = \mathscr{P}(d\xi,\ g_2,\ g_3)$ (on `UpperHalfPlane.I.periodPair` with real $g_2$ and $g_3 = 0$).
- **Formalized disproofs**: `Papers.arxiv_2602_04498.ellipticWave_sn_nls_counterexample` and `Papers.arxiv_2602_04498.ellipticWave_weierstrassP_nls_counterexample` (`EllipticPermissibility.lean`), together with the AKNS ($b = \pm 1$) witnesses `jacobiCnWave_akns_witness` and `jacobiDnWave_akns_witness` for $J = \mathrm{cn}, \mathrm{dn}$.

## Source & Attribution

- **Title**: *Painleve solitons of AKNS system and irrational algebraic solitons of NLS equations*
- **Author(s)**: Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren Wang, S. Y. Lou
- **Copyright**: Copyright © 2026 Man Jia, Xia-Zhi Hao, Ruo-Xia Yao, Fa-Ren Wang, S. Y. Lou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.04498 (`arXiv:2602.04498v3`); arXiv nlin.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all analytical definitions, symmetry derivations, reduction ODEs, explicit soliton families, reality reductions, non-NLS witnesses, and elliptic-permissibility counterexamples from `NLSE.tex` (`arXiv:2602.04498v3`) inside `namespace Papers.arxiv_2602_04498`:

- **Section 1 & Section 2 (`Defs.lean`, `LaxSymmetry.lean`)**: The NLS equation (`eq:nls`), Painlevé IV equation (`eq:piv`), AKNS system (`eq:AKNS`), `2 × 2` AKNS Lax pair (`eq:Lax`–`eq:Lat`) on `PaperLib.Analysis.PDE.ZeroCurvature` (`Matrix.IsZeroCurvatureAt`), hyperbolic functions via `Complex.tanh` (Mathlib) and `Complex.sech` (`PaperLib.Analysis.SpecialFunctions.HyperbolicSecant`), conjugate reduction `q = p^*`, auxiliary field system (`eq:fx`–`eq:ft`) with mixed-partial compatibility, full 8-equation Lie point symmetry prolongation (`eq:sym`–`XT`), and the consistent `t`- and `x`-dynamic systems (`eq:tdyn`, `eq:xdyn`, `eq:q`), valid uniformly for AKNS at both `b = 1` and `b = -1` (`NLSE.tex:189`).
- **Section 2.1 & Section 3.1 (`EllipticSolitons.lean`, `EllipticWaves.lean`, `EllipticPermissibility.lean`, `SymmetryInvariance.lean`)**: Case 1 elliptic solitons (`eq:f`, `eq:Hx`), full AKNS, Lax pair, auxiliary-field, symmetry-invariance (`σ = 0`), and 9-equation dynamic-system verification, focusing NLS reality reduction (`b = 1`, `A⁴ x₀² = m²`), explicit Jacobi `cn²` periodic wave (`eq:rc`–`eq:rcn`) via `TauCeti.Real.jacobiCn`, an end-to-end global focusing NLS solution witness (`ellipticWaveH_isNLSSolutionAt_witness`), disproofs of the `NLSE.tex:198` exclusion of `J = jacobiSn` and `J = WeierstrassP` for focusing NLS (`ellipticWave_sn_nls_counterexample`, `ellipticWave_weierstrassP_nls_counterexample`), and `b = ±1` AKNS witnesses for `J = jacobiCn` and `J = jacobiDn` (`jacobiCnWave_akns_witness`, `jacobiDnWave_akns_witness`).
- **Section 2.2 & Section 3.2 (`PainleveIVSolitons.lean`, `SymmetryInvariance.lean`, `PainleveIVSpecial.lean`, `ParabolicCylinderSoliton.lean`, `AlgebraicSolitons.lean`)**: Case 2 Painlevé IV solitons (`eq:PIV`, `eq:F`), AKNS/Lax/auxiliary-field/symmetry-invariance/dynamic-system verification, `exp`/`log`/`tanh` bridge, signed/focusing NLS reality reductions, bidirectional equivalence between the `F`-equation and Painlevé IV (`Fw`), rational seeds (`F_{2,η} = 6/η`, `p1PIV`, `p2PIV`, `ratF`), complex-order parabolic cylinder functions `parabolicCylinderD` via `Complex.regularizedHGFun` (`cylinder`), general complex-order `ν : ℂ` Riccati reduction (`Dnu`, `DF`), general complex-order parabolic cylinder AKNS solitons and the explicit `ν = 2` non-NLS proof (`parabolicCylinder_akns_not_nls`), and all four explicit irrational and rational algebraic solitons (`pPIV`, `p1PIV`, `p2PIV`, `ratp`) with both signed/focusing NLS and `b = ±1` AKNS corollaries.

**Figures and prose sections**: Figures 1–4 (`PFig1.jpg`–`PFig4b.jpg`) are numerical 3D surface and density plots illustrating the explicit solutions; the qualitative claim illustrated by Fig. 4(b) (that `Im(p q) ≠ 0` for the order-2 parabolic cylinder soliton, so it solves AKNS but not NLS) is proved analytically in `parabolicCylinder_akns_not_nls`. Section 4 (*Discussion and Conclusion*) is qualitative commentary.

**Formalization notes**: Eleven minor typographical or algebraic discrepancies in `arXiv:2602.04498v3` are resolved with explicit counterexamples and repaired formulations, and the newly added NLS permissibility exclusion at `NLSE.tex:198` is refuted with explicit focusing NLS solutions for both `J = jacobiSn` and `J = WeierstrassP`; see [Refuted Section 3.1 Exclusion](#refuted-section-31-exclusion) and [Formalization Notes](#formalization-notes).

## Module Map

| File | Description |
|:--- |:--- |
| [`Papers/arxiv-2602.04498.lean`](Papers/arxiv_2602_04498/) | Root umbrella exporting all submodules |
| [`Papers/arxiv-2602.04498/Defs.lean`](Papers/arxiv_2602_04498/Defs.lean) | PDE/ODE predicates (`IsNLSSolutionAt`, `IsSignedNLSSolutionAt`, `IsAKNSSolutionAt`, `IsAKNSLaxPairAt`, `IsAuxFieldAt`, `IsPainleveIVAt`, `IsEllipticReductionAt`, `IsPainleveIVReductionAt`, `IsFEqnAt`, `IsParabolicCylinderAt`) and AKNS–NLS reduction |
| [`Papers/arxiv-2602.04498/LaxSymmetry.lean`](Papers/arxiv_2602_04498/LaxSymmetry.lean) | Zero-curvature ↔ AKNS equivalence, auxiliary-field compatibility, Lie symmetry prolongation (`lieSymmetry_extendedAKNS`), dynamic systems (`dynSystem_of_symmetryInvariance`), and `eq:q`/`eq:tdyn` counterexamples |
| [`Papers/arxiv-2602.04498/EllipticSolitons.lean`](Papers/arxiv_2602_04498/EllipticSolitons.lean) | Case 1 elliptic soliton ansatz (`ellipticP`–`ellipticF`), Lax/auxiliary-field/AKNS proofs, and `eq:f` counterexamples |
| [`Papers/arxiv-2602.04498/EllipticWaves.lean`](Papers/arxiv_2602_04498/EllipticWaves.lean) | Section 3.1 reality reduction (`ellipticSoliton_isNLSSolutionAt`), Jacobi `cn²` elliptic waves (`ellipticWaveH`), quartic ODE & global focusing NLS proofs (`ellipticWaveH_isEllipticReductionAt`, `ellipticWaveH_isNLSSolutionAt_witness`), and `eq:rc` counterexample |
| [`Papers/arxiv-2602.04498/EllipticPermissibility.lean`](Papers/arxiv_2602_04498/EllipticPermissibility.lean) | Disproofs of the `NLSE.tex:198` exclusion of `J = jacobiSn` and `J = weierstrassP` for focusing NLS (`ellipticWave_sn_nls_counterexample`, `ellipticWave_weierstrassP_nls_counterexample`) and `b = ±1` AKNS witnesses for `J = jacobiCn`, `jacobiDn` (`jacobiCnWave_akns_witness`, `jacobiDnWave_akns_witness`) |
| [`Papers/arxiv-2602.04498/PainleveIVSolitons.lean`](Papers/arxiv_2602_04498/PainleveIVSolitons.lean) | Case 2 Painlevé IV soliton ansatz (`pivP`–`pivF`), AKNS/Lax/auxiliary-field/NLS proofs, `pivSoliton_of_exp_log` bridge, and `eq:PIV`/`eq:F` counterexamples |
| [`Papers/arxiv-2602.04498/SymmetryInvariance.lean`](Papers/arxiv_2602_04498/SymmetryInvariance.lean) | Symmetry invariance (`σ = 0`), full 9-equation dynamic-system proofs (`eq:tdyn`, `eq:xdyn`, `eq:q`) for both Case 1 (`ellipticSoliton_symmetryInvariance`, `ellipticSoliton_dynSystem`) and Case 2 (`pivSoliton_symmetryInvariance`, `pivSoliton_dynSystem`), and non-vacuity witnesses (`ellipticSoliton_dynSystem_nonvacuous`, `pivSoliton_dynSystem_nonvacuous`) |
| [`Papers/arxiv-2602.04498/PainleveIVSpecial.lean`](Papers/arxiv_2602_04498/PainleveIVSpecial.lean) | `F`-equation ↔ Painlevé IV equivalence (`isFEqnAt_iff_isPainleveIVAt`), rational seeds (`fEqn_linear_sol`, `fEqn_p1PIV_sol`, `fEqn_p2PIV_sol`, `fEqn_ratF_sol`, `hasDerivAt_ratF`), complex-order `parabolicCylinderD` via `Complex.regularizedHGFun`, general complex-order `ν : ℂ` Riccati reduction (`parabolicCylinder_riccati_neg`/`pos`, `parabolicCylinder_isFEqnAt`, `parabolicCylinder_pos_isFEqnAt`, `parabolicCylinderD_isParabolicCylinderAt`, `parabolicCylinderD_ratio_isPainleveIVAt`, `parabolicCylinderD_ratio_plus_isPainleveIVAt`, `parabolicCylinderD_isFEqnAt`, `parabolicCylinderD_fEqn_eq_logDeriv`), and `w = z⁻¹`/`Dnu`/`DF` counterexamples |
| [`Papers/arxiv-2602.04498/ParabolicCylinderSoliton.lean`](Papers/arxiv_2602_04498/ParabolicCylinderSoliton.lean) | General complex-order parabolic cylinder AKNS soliton (`parabolicCylinderSoliton_isAKNSSolutionAt`), explicit order-2 non-NLS proof (`pcTwo_isAKNSSolutionAt`, `parabolicCylinder_akns_not_nls`), and `IsPainleveIVReductionAt` witness (`fEqn_linear_isPainleveIVReductionAt`, `pivSoliton_of_exp_log_nonvacuous`) |
| [`Papers/arxiv-2602.04498/AlgebraicSolitons.lean`](Papers/arxiv_2602_04498/AlgebraicSolitons.lean) | Explicit irrational (`pPIV`, `p1PIV`, `p2PIV`) and rational (`ratp`) algebraic solitons, signed/focusing NLS and `b = ±1` AKNS proofs, `ratp_eq_pivP` bridge, and literal-formula counterexamples (`eq_pPIV_b_neg_one_nls_counterexample`, `eq_p1PIV_literal_counterexample`, `eq_p2PIV_literal_counterexample`, `eq_ratp_b_neg_one_nls_counterexample`) |

## Source Correspondence

| Paper Item (`NLSE.tex`) | Lean Declaration (`Papers.arxiv_2602_04498.*`) | Notes |
|:--- |:--- |:--- |
| `eq:nls` (`NLSE.tex:49–52`) | `IsNLSSolutionAt`, `IsSignedNLSSolutionAt` | Exact match |
| `eq:piv` (`NLSE.tex:62–65`) | `IsPainleveIVAt` | Exact match |
| `eq:AKNS` (`NLSE.tex:76–79`) | `IsAKNSSolutionAt`, `isAKNSSolutionAt_conj_iff_isNLSSolutionAt` | Exact match |
| `eq:Lax`–`eq:Lat` (`NLSE.tex:81–88`) | `aknsLaxU`, `aknsLaxV`, `IsAKNSLaxPairAt`, `isZeroCurvatureAt_aknsLax_iff_isAKNSSolutionAt` | Exact match via `Matrix.IsZeroCurvatureAt` |
| `eq:fx`–`eq:ft` (`NLSE.tex:90–93`) | `IsAuxFieldAt`, `auxField_compatibility`, `auxField_mixed_deriv_eq` | Exact match |
| `eq:sym`–`XT` (`NLSE.tex:95–129`) | `symX`–`symF`, `sigmaP`–`sigmaF`, `lieSymmetry_extendedAKNS` | Exact match |
| `eq:tdyn`, `eq:xdyn`, `eq:q` (`NLSE.tex:133–151`) | `dynSystem_of_symmetryInvariance` | Repaired `eq:q` (`* φ`) and `φ_t` (`2 T²`); see `## Formalization Notes` |
| `eq:f`, `eq:Hx` (`NLSE.tex:155–169`) | `ellipticP`–`ellipticF`, `IsEllipticReductionAt`, `ellipticSoliton_isAKNSSolutionAt`, `ellipticSoliton_isAKNSLaxPairAt`, `ellipticSoliton_isAuxFieldAt`, `ellipticSoliton_f_tdyn`, `ellipticSoliton_symmetryInvariance`, `ellipticSoliton_dynSystem`, `ellipticSoliton_dynSystem_nonvacuous` | Repaired `q`, `ζ`, `f`; `F₁` in `v3`; see `## Formalization Notes` |
| `eq:PIV`, `eq:F` (`NLSE.tex:171–188`) | `pivP`–`pivF`, `IsFEqnAt`, `IsPainleveIVReductionAt`, `pivSoliton_isAKNSSolutionAt`, `pivSoliton_isAKNSLaxPairAt`, `pivSoliton_isAuxFieldAt`, `pivSoliton_of_exp_log`, `pivSoliton_symmetryInvariance`, `pivSoliton_dynSystem`, `pivSoliton_dynSystem_nonvacuous`, `pivSoliton_of_exp_log_nonvacuous` | Repaired `ψ` exponent (`v3` `t^{-φ₀/4}` vs. `t^{+φ₀/4}`) and `K_η` prefactor; `F₂` in `v3`; see `## Formalization Notes` |
| `b = ±1` AKNS remark (`NLSE.tex:189`) | `ellipticSoliton_isAKNSSolutionAt`, `pivSoliton_isAKNSSolutionAt`, `pPIV_isAKNSSolutionAt`, `p1PIV_isAKNSSolutionAt`, `p2PIV_isAKNSSolutionAt`, `ratp_isAKNSSolutionAt` | Proved uniformly for `b² = 1` with `q = b p^*` |
| Sec. 3.1 reality (`NLSE.tex:192`) | `ellipticSoliton_reality_forces_b_eq_one`, `ellipticSoliton_conj_eq`, `ellipticSoliton_isNLSSolutionAt` | Focusing `b = 1` proved forced |
| `eq:rH`, `J` permissibility (`NLSE.tex:194–199`) | `jacobiSnWaveH`, `weierstrassWaveH`, `jacobiCnWaveH`, `jacobiDnWaveH`, `ellipticWave_sn_nls_counterexample`, `ellipticWave_weierstrassP_nls_counterexample`, `jacobiCnWave_akns_witness`, `jacobiDnWave_akns_witness` | Refutes `NLSE.tex:198` exclusion of `J = sn` and `J = ℘` for NLS; see `## Formalization Notes` |
| `eq:rc`–`eq:rcn` (`NLSE.tex:200–216`) | `ellipticWaveH`, `ellipticWaveH_satisfies_quarticODE`, `ellipticWaveH_isEllipticReductionAt`, `ellipticWaveH_isNLSSolutionAt`, `ellipticWaveH_isNLSSolutionAt_witness` | Repaired denominators in `eq:rc`; see `## Formalization Notes` |
| `Fw` (`NLSE.tex:226–230`) | `isFEqnAt_iff_isPainleveIVAt` | Exact match |
| `cylinder` (`NLSE.tex:231–234`) | `IsParabolicCylinderAt`, `parabolicCylinderD`, `parabolicCylinderD_isParabolicCylinderAt` | Exact match for `ν : ℂ` via `Complex.regularizedHGFun` |
| Rational seed (`NLSE.tex:235`) | `painleveIV_linear_sol`, `piv_linear_gives_six_div`, `fEqn_linear_sol`, `fEqn_linear_isPainleveIVReductionAt` | Repaired `w = -(2/3) z`; see `## Formalization Notes` |
| `pPIV` (`NLSE.tex:236–239`) | `pPIV`, `pPIV_isSignedNLSSolutionAt`, `pPIV_isNLSSolutionAt`, `pPIV_isAKNSSolutionAt` | Exact formula; `q = b p^*` sign noted in `## Formalization Notes` |
| `p1PIV` (`NLSE.tex:250–253`) | `fEqn_p1PIV_sol`, `p1PIV`, `p1PIV_isSignedNLSSolutionAt`, `p1PIV_isNLSSolutionAt`, `p1PIV_isAKNSSolutionAt` | Repaired denominator factor `3`; see `## Formalization Notes` |
| `p2PIV` (`NLSE.tex:255–258`) | `fEqn_p2PIV_sol`, `p2PIV`, `p2PIV_isSignedNLSSolutionAt`, `p2PIV_isNLSSolutionAt`, `p2PIV_isAKNSSolutionAt` | Repaired `-i` and `x` factors; see `## Formalization Notes` |
| `ratF`, `ratp` (`NLSE.tex:269–275`) | `hasDerivAt_ratF`, `fEqn_ratF_sol`, `ratp`, `ratp_isSignedNLSSolutionAt`, `ratp_isNLSSolutionAt`, `ratp_isAKNSSolutionAt`, `ratp_eq_pivP` | Exact formula; `q = b p^*` sign noted in `## Formalization Notes` |
| `Dnu`, `DF` (`NLSE.tex:280–290`) | `parabolicCylinder_riccati_neg`, `parabolicCylinder_riccati_pos`, `parabolicCylinder_isFEqnAt`, `parabolicCylinder_pos_isFEqnAt`, `parabolicCylinderD_ratio_isPainleveIVAt`, `parabolicCylinderD_ratio_plus_isPainleveIVAt`, `parabolicCylinderD_isFEqnAt`, `parabolicCylinderD_fEqn_eq_logDeriv` | General complex order `ν : ℂ`; repaired Riccati ratio and Gaussian factor; see `## Formalization Notes` |
| Parabolic cylinder soliton & Fig. 4 (`NLSE.tex:291–302`) | `parabolicCylinderSoliton_isAKNSSolutionAt`, `pcTwo_isAKNSSolutionAt`, `pcTwo_pq_at_one_one`, `parabolicCylinder_akns_not_nls` | General complex order `ν : ℂ`; analytic proof of `Im(pq) = -6/25 ≠ 0` |
