# Formalization of `arXiv:2609.06932v1` (Commutative Factorization of Nonlinear Second-Order Differential Equations)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of every mathematical definition, derivation, solution family, Bäcklund iteration, and figure witness in Gabriel Gonzalez, *"Commutative Factorization of Nonlinear Second-Order Differential Equations: Theory and Applications"* (`arXiv:2609.06932v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem or conjecture axioms.

## Formalization Notes

Typographical and algebraic discrepancies identified in compiled source `CommutativeFactorizationTheory1.tex` (`arXiv:2609.06932v1`, Gabriel Gonzalez, *"Commutative Factorization of Nonlinear Second-Order Differential Equations: Theory and Applications"*) are recorded below alongside machine-checked counterexamples and adjusted formulations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2609_06932/`. All discrepancies are repairable (every downstream result is formalized cleanly under the sharp amended formulas). Equation and section numbers below refer to the compiled document (Sections 1–6, Eqs. (1)–(68)); note that the source TeX reuses the label `eq14` for both Section 4 Eq. (33) and Section 5.3 Eq. (64).

### 1. Missing factor $x$ on $a_1$ in Section 3, Eq. (29) (`arXiv:2609.06932v1`)

- **Compiled statement**: Eq. (29) writes
  $$[D - \varphi_1(x) + b_1][D - \varphi_1(x) - a_1]x = C_0 x + C_1(\dot{x} - x\varphi_1(x) - a_1) + \frac{C_2}{x}(\dot{x} - x\varphi_1(x) - a_1)^2,$$
  dropping the factor $x$ multiplying $a_1$ inside $\Phi = [D - \varphi_1(x) - a_1]x = \dot{x} - x\varphi_1(x) - a_1 x$ (which does appear in Eq. (14) and Eq. (28)).
- **Disproof / Counterexample**:
  - `Papers.arxiv_2609_06932.eq010_literal_counterexample` (`RiccatiBernoulliBacklund.lean`) shows algebraic inequality at `a₁ = 1, C₀ = 0, C₁ = 1, C₂ = 0, x = 2, x' = 3, φ₁ = 0`.
  - `Papers.arxiv_2609_06932.eq010_literal_ode_counterexample` (`RiccatiBernoulliBacklund.lean`) exhibits the global smooth solution `x(t) = (t + 2) * Real.exp t` of Eq. (14) (`φ₁ = 0, a₁ = 1, b₁ = 0, C₀ = 0, C₁ = 1, C₂ = 0`) for which the literal Eq. (29) right-hand side differs at `t = 0`.
- **Formalization**: Restoring `- a₁ * x` matches Eq. (14) identically (`Papers.arxiv_2609_06932.eq010_repaired_eq`) and preserves all downstream reductions (`Papers.arxiv_2609_06932.isExtendedFactoredODEOn_of_isRiccatiBernoulliSolOn`).

### 2. Case 4 solution Eq. (25) missing reciprocal and sign (Section 3, `arXiv:2609.06932v1`)

- **Compiled statement**: For $a \neq 0$, $b \neq 0$, and $C_0 = 0$, Eq. (25) prints
  $$\zeta(t)^{1-m} = \delta e^{(C_1 - 2c_1)t} - \frac{C_2 - 1}{C_1 - 2c_1}.$$
  Because $w = \zeta^{1-m}$ satisfies $w' = (C_2 - 1)w^2 + (C_1 - 2c_1)w$, $w^{-1}$ solves a first-order linear ODE; Eq. (25) omits both the outer reciprocal $(\cdots)^{-1}$ and the negative sign in the exponent.
- **Disproof / Counterexample**:
  - `Papers.arxiv_2609_06932.eq07_literal_counterexample` (`RiccatiBernoulliBacklund.lean`) provides a counterexample to the literal formula as a global Riccati solution at `C₀ = 0, C₁ = 1, C₂ = 2, c₁ = 0, δ = 1`.
  - `Papers.arxiv_2609_06932.eq07_literal_pos_counterexample` (`RiccatiBernoulliBacklund.lean`) refutes it even when restricted to `Set.Ioi (0 : ℝ)`.
- **Formalization**: `Papers.arxiv_2609_06932.isRiccatiSolOn_case4_repaired` proves that `t ↦ (δ * Real.exp (-(C₁ - 2 * c₁) * t) - (C₂ - 1) / (C₁ - 2 * c₁))⁻¹` solves the Riccati equation on the locus where its denominator is nonzero whenever `C₁ - 2 * c₁ ≠ 0`.

### 3. STOB coefficient-comparison display Eqs. (36)–(37) (Section 5.1, `arXiv:2609.06932v1`)

- **Compiled statement**: Eq. (36) prints $2\varphi_1 + U\frac{d\varphi_1}{dU} - (a_1 - b_1) = -3U - \frac{\beta}{\alpha}$ instead of $+(a_1 - b_1)$, and Eq. (37) prints $\varphi_1^2 + (a_1 - b_1)\varphi_1 - a_1 b_1 - C_0 = -\frac{v}{\alpha}$ instead of $U^2 + \frac{\beta}{\alpha} U - \frac{v}{\alpha}$ (matching Eq. (35)). Notice that both parameter sets in Eqs. (38) and (39) actually satisfy the corrected equations, not literal Eqs. (36)–(37).
- **Disproof / Counterexample**: `Papers.arxiv_2609_06932.stob_line275_counterexample` and `Papers.arxiv_2609_06932.stob_line276_counterexample` (`STOBEquation.lean`).
- **Formalization**: `Papers.arxiv_2609_06932.stob_coeff_comparison_repaired` verifies the corrected algebraic identities for both Eqs. (38) and (39), matching `Papers.arxiv_2609_06932.stob_eq24a_iff_eq23` and `Papers.arxiv_2609_06932.stob_eq24b_iff_eq23`.

### 4. STOB Case 3 particular solution Eq. (46) denominator sign (Section 5.1, `arXiv:2609.06932v1`)

- **Compiled statement**: For $C_0 = (\beta/(2\alpha))^2 + v/\alpha = 0$, Eq. (46) prints $U_p(z) = \frac{\beta}{2\alpha - e^{\beta z/(2\alpha) - \beta\delta}}$, which has the opposite sign in the denominator relative to Eq. (43) at $C_0 = 0$.
- **Disproof / Counterexample**: `Papers.arxiv_2609_06932.stob_eq27a_literal_counterexample` (`STOBSolutions.lean`) proves at `α = 1, β = 2, v = -1, δ = 0` that the literal expression fails both the Bernoulli equation Eq. (40) (`w = 0`) and the traveling-wave ODE Eq. (35) on its open domain of definition.
- **Formalization**: `Papers.arxiv_2609_06932.stobCase3Particular` and `Papers.arxiv_2609_06932.stobCase3Particular_sol` prove that $\frac{\beta}{e^{\beta z/(2\alpha) - \beta\delta} - 2\alpha}$ solves Eqs. (40), (39), (35), and (34).

### 5. STOB Figure 1 caption parameter typo (Section 5.1, Eq. (49), `arXiv:2609.06932v1`)

- **Compiled statement**: The caption of Figure 1 (`STOB1.eps.png`) lists $\alpha = 1$, $\beta = 1$, $v = -1.25$ alongside $A_1 = -0.1, A_2 = 0.5, \delta = -5, \lambda = 1$. These numbers yield $C_0 = (\beta/(2\alpha))^2 + v/\alpha = -1 < 0$, violating the Case 2 condition $-4C_0 < 0$ ($C_0 > 0$) used in Section 5.1, Eq. (49). Inspection of the plot `STOB1.eps.png` confirms the left asymptote $U(-\infty) = -2.5$, matching $\beta = 3$ ($U^2 + 3U + 1.25 = (U + 0.5)(U + 2.5)$ and $C_0 = 1 > 0$).
- **Disproof / Witness**: `Papers.arxiv_2609_06932.stob_fig1_caption_counterexample` (`STOBSolutions.lean`) verifies `C₀ = -1` and `¬ (-4 * C₀ < 0)` for literal `β = 1`, while `Papers.arxiv_2609_06932.stob_backlund_witness` verifies the global smooth (`Set.univ`) Bäcklund solution Eq. (49) at `α = 1, β = 3, v = -1.25`.

### 6. Kundu–Eckhaus coefficient comparison Eqs. (52)–(53) & $\varphi_1$ sign (Section 5.2, `arXiv:2609.06932v1`)

- **Compiled statement**: Eq. (52) prints $2\varphi_1 + u\frac{d\varphi_1}{du} - (a_1 - b_1) = -\frac{4u^2}{k}$ with `-(a_1 - b_1)` instead of `+(a_1 - b_1)`, and the immediately following text states $\varphi_1(u) = u^2 / k$ instead of $-u^2 / k$ (whereas Eq. (54) correctly prints $[D + u^2/k]^2 u$).
- **Disproof / Counterexample**: `Papers.arxiv_2609_06932.kee_line340_counterexample` (`KunduEckhausEquation.lean`) exhibits $\varphi_1(u_0) = -u_0^2 + 1/2$ satisfying literal Eq. (52) identically at $a_1 = 1, b_1 = 0, k = 1, \alpha = \beta = C_0 = 0$ while the Eq. (51) solution $\sqrt{1/(2\xi)}$ fails `IsExtendedFactoredODEOn`, and shows the repaired $\varphi_1$ fails literal Eq. (52).
- **Formalization**: `Papers.arxiv_2609_06932.kee_coeff_comparison_repaired` and `Papers.arxiv_2609_06932.kee_coeff_comparison_repaired_family` establish exact equivalence with Eq. (51) under `+(a₁ - b₁)` and `φ₁(u₀) = -u₀^2 / k - (a₁ - b₁) / 2` (matching Eq. (53) and Eq. (54)).

### 7. Kundu–Eckhaus Bäcklund formula Eq. (63) radicand signs (Section 5.2, `arXiv:2609.06932v1`)

- **Compiled statement**: Eq. (63) inserts an extra minus sign inside both the numerator and denominator square roots:
  $$u(\xi) = \frac{\sqrt{2}\sqrt{-\sqrt{C_0} k (\dots)^2}}{\sqrt{-2\sqrt{C_0}(\dots) - (\dots) - (\dots)}}.$$
  For real solutions with $k < 0$ and $C_0 > 0$, both radicands can be positive (`Papers.arxiv_2609_06932.keeBacklundSolLiteral_witness` at `k = -1, C₀ = 1` on `Set.Iio 0`). Whenever $k \ge 0$ (and $C_0 > 0$), however, the literal numerator radicand $-\sqrt{C_0} k (\dots)^2$ is non-positive everywhere, causing the real formula to collapse identically to `0`.
- **Disproof / Counterexample**: `Papers.arxiv_2609_06932.kee_eq39_radicand_neg_of_pos_k` and `Papers.arxiv_2609_06932.kee_eq39_literal_pos_k_degenerate` (`KunduEckhausSolutions.lean`).
- **Formalization**: Cancelling the common `-1` factor between numerator and denominator radicands (`Papers.arxiv_2609_06932.keeBacklundSolPosK`) yields genuine strictly positive solutions of Eqs. (55), (54), (51), and (50) for all `k > 0, C₀ > 0` (`Papers.arxiv_2609_06932.keeBacklundSolPosK_sol`, `Papers.arxiv_2609_06932.keeBacklundSolPosK_witness`).

### 8. Emden Eq. (65) subscript typo and bibliography key mismatch (Section 5.3, `arXiv:2609.06932v1`)

- **Compiled statement**: Eq. (65) prints `(C_1 - 2c)^2` using `c` instead of `c_1` (the parameter defined in Eq. (64) and used in the paragraph immediately following Eq. (65)), and the same paragraph cites `Gonzalez2025parametric` whereas the bibliography entry is `Gonzalez2024parametric` (*Physica Scripta* 99, 055214, 2024).
- **Handling**: `IsGeneralizedEmdenSolOn` uses `c₁` consistently and `Papers.arxiv_2609_06932.isGeneralizedEmdenSolOn_gonzalez2025_iff` (`EmdenOscillator.lean`) formalizes the specialization cleanly.

### 9. Generalized Emden hypergeometric solution Eq. (68) exponent and sign switch (Section 5.3, `arXiv:2609.06932v1`)

- **Compiled statement**: With $q = 2l + 1$, $1/(1 - C_2) = 2m + 1$, and $N = 2ml + m + l + 1$, Eq. (68) prints
  $$x(t) = \frac{\cos^{2m+1}[\omega(t + \delta)]}{\Bigl[\lambda - \frac{k(2l+1)}{2N\omega}\cos^{2N}(\omega(t + \delta))\,{}_2F_1\bigl(\tfrac{1}{2}, N; N + 1; \cos^2(\omega(t + \delta))\bigr)\Bigr]^{2l+1}}.$$
  This formula has two distinct formalization notes:
  1. **Denominator exponent**: Eq. (68) prints exponent `2l + 1` instead of `1 / (2l + 1)` (= $1/q$ from Eq. (67)). Figure 2 (`Emden.eps.png`, with $\omega = 1, k = 1, \delta = 0, \lambda = 400, m = 2$) shows $x(0) \approx 0.14 \approx 400^{-1/3}$ for $l = 1$, matching exponent $1/(2l+1)$.
  2. **Sign reversal on $\sin(\omega(t+\delta)) < 0$ and cusp at $\sin = 0$**: Since $\frac{d}{d\theta}\bigl[\cos^{2N}\theta\,{}_2F_1(\frac{1}{2}, N; N+1; \cos^2\theta)\bigr] = -2N \cos^{2N-1}\theta\,\frac{\sin\theta}{|\sin\theta|}$ (`Papers.arxiv_2609_06932.hasDerivAt_pow_mul_ordinaryHypergeometric`), substituting $\cos^{2N}\theta\,{}_2F_1(\dots)$ without $\operatorname{sgn}(\sin\theta)$ around the half-period constant $I_N(\pi/2)$ gives a valid solution only on `0 < sin(ω(t + δ))`; on `sin(ω(t + δ)) < 0` it solves the `-k` equation instead, and at zeros of `sin(ω(t + δ))` it has a non-differentiable $|\sin|$ cusp rather than the smooth $2\pi$-periodic curve in `Emden.eps.png`.
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2609_06932.emdenEq18Literal_counterexample` (`EmdenHypergeometric.lean`) proves that at `l = 1, m = 0, ω = 1, k = 1, δ = 0, λ = 10` on `Set.Ioo 0 (Real.pi / 2)`, literal `emdenEq18Literal` has positive denominator and positive values everywhere yet fails both Eq. (66) and Eq. (65) at `t = π / 4`.
  - `Papers.arxiv_2609_06932.emdenEq18FixedExp_sin_neg_counterexample` (`EmdenHypergeometric.lean`) proves that even with the amended exponent `1 / (2l + 1)`, `emdenEq18FixedExp` on `Set.Ioo (-(Real.pi / 2)) 0` solves the `k = -1` equation and fails both Eq. (66) and Eq. (65) for `k = 1` at `t = -(π / 4)`.
  - `Papers.arxiv_2609_06932.not_differentiableAt_emdenHypergeomBracket_zero` and `Papers.arxiv_2609_06932.not_differentiableAt_emdenEq18FixedExp_zero` (`EmdenHypergeometric.lean`) prove non-differentiability at `t = 0` for `l = 1, m = 0, δ = 0` whenever `k ≠ 0` and `ω ≠ 0`.
- **Adjusted formulations**: Both the definite-integral form `Papers.arxiv_2609_06932.emdenGlobalSol` (`EmdenOscillator.lean`) and the signed hypergeometric form `Papers.arxiv_2609_06932.emdenEq18Signed` (`EmdenHypergeometric.lean`) agree identically everywhere on `ℝ` (`Papers.arxiv_2609_06932.emdenEq18Signed_eq_emdenGlobalSol`), are globally smooth (`Differentiable ℝ`) and `2π / ω`-periodic, solve Eq. (65) globally when `m = 0` (`Papers.arxiv_2609_06932.isGeneralizedEmdenSol_emdenEq18Signed_zero`), and verify the Figure 2 family for `l ∈ {1..5}` (`Papers.arxiv_2609_06932.emdenEq18Signed_fig2_sol`).

## Source & Attribution

- **Title**: *Commutative Factorization of Nonlinear Second-Order Differential Equations: Theory and Applications*
- **Author(s)**: Gabriel Gonzalez
- **Copyright**: Copyright © 2026 Gabriel Gonzalez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06932 (`arXiv:2609.06932v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: All definitions, algebraic/differential equivalences, five-case Riccati–Bernoulli solutions, Bäcklund transformations, and all three Section 5 applications (Sharma–Tasso–Olver–Burgers PDE, Kundu–Eckhaus PDE, and isochronous generalized Emden oscillator, including Figures 1 and 2 via `STOB1.eps.png` and `Emden.eps.png`) from `CommutativeFactorizationTheory1.tex` (`arXiv:2609.06932v1`, Sections 2–5) are formalized in `namespace Papers.arxiv_2609_06932`. Section 1 (*Introduction*) and Section 6 (*Conclusions*) are prose framing and summary of Sections 2–5.
- **Canonical shared carriers reused**:
  - `ODE.IsLienardSolOn`, `ODE.IsLienardSol`, `ODE.isLienardSolOn_univ_iff` (`PaperLib.Analysis.ODE.LienardCenter.Basic`)
  - `ODE.IsRiccatiSolOn`, `ODE.IsRiccatiSol`, `ODE.isRiccatiSolOn_univ` (`PaperLib.Analysis.ODE.Riccati`)
  - `ordinaryHypergeometric` (`₂F₁`), `hasSum_ordinaryHypergeometric`, `hasDerivAt_ordinaryHypergeometric`, `Real.ordinaryHypergeometric_euler_transform` (`Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`, `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss`)
  - `Real.hasDerivAt_tanh`, `Real.hasDerivAt_sinh`, `Real.hasDerivAt_cosh` (`TauCeti.Analysis.SpecialFunctions.Hyperbolic` / `Mathlib`)
- **Repairable source discrepancies**: Several published equations and one figure caption in `arXiv:2609.06932v1` contain typographical slips (sign flips, missing factors/reciprocals, or missing sign switches). For every discrepancy, both a formal counterexample to the literal source expression and the sharp amended theorem (together with all downstream consequences) are proved in Lean and cataloged in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2609_06932.lean` | Umbrella | Re-exports all 9 leaf modules under `Papers.arxiv_2609_06932` |
| `Papers/arxiv_2609_06932/Defs.lean` | Core Predicates | `IsFactoredOrderTwoOn`, `IsExtendedFactoredODEOn`, `IsRiccatiBernoulliSolOn`, `backlundTransform`, `IsSTOBSolOn`, `IsKunduEckhausSolOn`, `IsGeneralizedEmdenSolOn` |
| `Papers/arxiv_2609_06932/CommutativeFactorization.lean` | Sec. 2 (Eqs. (1)–(13)) | `isFactoredOrderTwoOn_iff_isLienardSolOn`, `commutativity_iff_diff_const`, `isFactoredOrderTwoOn_of_field_pde`, `field_ansatz_bernoulli_residual`, `isFactoredOrderTwoOn_of_zeta_sol`, `isFactoredOrderTwoOn_general_comm_iff_isLienardSolOn` |
| `Papers/arxiv_2609_06932/RiccatiBernoulliBacklund.lean` | Secs. 3–4 (Eqs. (14)–(33)) | `isRiccatiBernoulliSolOn_iff_isRiccatiSolOn`, `isExtendedFactoredODEOn_of_isRiccatiBernoulliSolOn`, 5-case solutions (`isRiccatiSolOn_case1_*`–`isRiccatiSolOn_case5_*`), `eq010_literal_counterexample`, `eq07_literal_counterexample`, `isRiccatiSolOn_backlundTransform`, `isRiccatiSolOn_backlundSeq`, `backlundTransform_injOn` |
| `Papers/arxiv_2609_06932/STOBEquation.lean` | Sec. 5.1 (Eqs. (34)–(40)) | `isSTOBSolOn_zero_alpha_iff_burgers`, `isSTOBSolOn_zero_beta_eq_sto`, `stob_travelingWave_firstIntegral`, `stob_eq24a_iff_eq23`, `stob_eq24b_iff_eq23`, `stob_of_bernoulli_eq24c`, `stob_line275_counterexample`, `stob_line276_counterexample`, `stob_coeff_comparison_repaired` |
| `Papers/arxiv_2609_06932/STOBSolutions.lean` | Sec. 5.1 (Eqs. (41)–(49), Fig. 1) | `stobCase1Tan_sol`, `stobCase1Sin_sol`, `stobCase2Cosh_sol`, `stobCase2Sinh_sol`, `stob_eq27a_literal_counterexample`, `stobCase3Particular_sol`, `stobCase3Rational_sol`, `stobBacklundWeight_sol`, `stobBacklundSol_sol`, `stob_fig1_caption_counterexample`, `stob_backlund_witness` |
| `Papers/arxiv_2609_06932/KunduEckhausEquation.lean` | Sec. 5.2 (Eqs. (50)–(55)) | `keeTravelingWave`, `isKunduEckhausSolOn_travelingWave_iff`, `kee_eq32_iff_eq31`, `kee_of_bernoulli_eq33`, `kee_line340_counterexample`, `kee_coeff_comparison_repaired_family` |
| `Papers/arxiv_2609_06932/KunduEckhausSolutions.lean` | Sec. 5.2 (Eqs. (56)–(63)) | `keeCase1Cos_sol`, `keeCase1Sin_sol`, `keeCase2ParticularPlus_sol`, `keeCase2Cosh_sol`, `keeCase2Sinh_sol`, `keeCase3Particular_sol`, `isRiccatiSolOn_keeBacklundWeight`, `keeBacklundSolLiteral_sol`, `kee_eq39_literal_pos_k_degenerate`, `keeBacklundSolPosK_sol` |
| `Papers/arxiv_2609_06932/EmdenOscillator.lean` | Sec. 5.3 (Eqs. (64)–(67), Fig. 2) | `isExtendedFactoredODEOn_emden_iff`, `isGeneralizedEmdenSolOn_gonzalez2025_iff`, `isGeneralizedEmdenSolOn_of_bernoulli_eq16`, `emdenIntegralSol_sol_eq16`, `emdenGlobalSol`, `periodic_emdenGlobalSol`, `differentiable_emdenGlobalSol`, `isGeneralizedEmdenSol_emdenGlobalSol_zero`, `emdenFig2_sol` |
| `Papers/arxiv_2609_06932/EmdenHypergeometric.lean` | Sec. 5.3 (Eq. (68) & global repair) | `hasDerivAt_pow_mul_ordinaryHypergeometric`, `two_mul_globalIntegral_add_hypergeomTerm_of_sin_pos`, `isGeneralizedEmdenSolOn_emdenEq18FixedExp_pos`, `emdenEq18Literal_counterexample`, `emdenEq18FixedExp_sin_neg_counterexample`, `not_differentiableAt_emdenEq18FixedExp_zero`, `emdenEq18Signed_eq_emdenGlobalSol`, `emdenEq18Signed_fig2_sol` |
