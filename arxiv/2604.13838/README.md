# Formalization of *On hyperbolic and rational solutions of the cubically nonlinear Schrödinger equation*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On hyperbolic and rational solutions of the cubically nonlinear Schrödinger equation*
- **Author(s)**: Hans Werner Schürmann, Valery Serov
- **Copyright**: Copyright © 2026 Hans Werner Schürmann, Valery Serov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.13838 (`arXiv:2604.13838v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Verification Scope

This directory formalizes the mathematical definitions, algebraic reductions, ODE/PDE derivations, breather solutions, rational `(C₂^*)` Peregrine solutions, and Section 4 applications of Schürmann and Serov (`arXiv:2604.13838v2`) in Lean 4, verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

Every algebraic identity, quartic discriminant/resolvent calculation, ODE verification, Biermann–Weierstrass reduction, global PDE solution proof (`TauCeti.IsNLSSolution`), and Section 4 application (Examples 1–5) is formalized directly, including a complete proof of the Section 5 conjecture that every parameter tuple in $P_C$ (`CondC2`) satisfies the sign-repaired compatibility equation `repairedEq5Residual = 0` and solves the cubic NLSE globally on $\mathbb{R}^2$. Minor sign and typographical discrepancies in the source equations (documented with counterexamples and repairs in [Formalization Notes](#formalization-notes)) are repaired while preserving the paper's exact construction; numerical plots (`Figs. 1–12`) are not numerically re-sampled because the underlying symbolic identities and global PDE solutions are proved analytically.

## Module Inventory

- [Papers/arxiv_2604_13838.lean](Papers/arxiv_2604_13838/): Top-level barrel importing all submodules.
- [Defs.lean](Papers/arxiv_2604_13838/Defs.lean): Parameter conditions `(C₁)`, `(C₂)`, `(C₂^*)`; quartic polynomials `r1Poly` and `r2Poly` via `Polynomial.quarticPoly`; Weierstrass invariants `weierstrassG2`, `weierstrassG3`, `weierstrassDisc`; NLSE ansatz `psiAnsatz`; compatibility residuals `consistencyResidual`, `literalEq5Residual`, `repairedEq5Residual`; Biermann–Weierstrass expression `biermannWeierstrass`; hyperbolic and rational breather profiles (`hSol`, `dSol`, `phiSol`, `f0Sol`, `fSol`, `psiSol`, `brightHSol`, `rationalHSol`, `rationalFSol`, `rationalPsiSol`).
- [InvariantsAndRoots.lean](Papers/arxiv_2604_13838/InvariantsAndRoots.lean): Quartic invariant calculations for `R₁` and `R₂`; root-multiplicity classifications of `R₁` under `(C₂)` (`(1, 2, 1)`) and `(C₂^*)` (`(1, 3)`); Euler's cubic resolvent via `Polynomial.ferrariResolventCubic`; roots of `R₂(·, 0)`; global identity `r2Eval_f0Sol_eq_zero`; sharp denominator criterion `kCriterionSharp_f0Sol_neg`; and counterexamples for source discrepancies in Eqs. (10), (17), (19), (21), and (22)–(25).
- [GeneralReduction.lean](Papers/arxiv_2604_13838/GeneralReduction.lean): Section 2 PDE-to-ODE reduction theorem `isNLSSolution_psiAnsatz` targeting `TauCeti.IsNLSSolution`; ODE proofs for `hSol`, `hEq9`, `dSol`, `phiSol`, and `wpBranch` (both `c₁ < 0` hyperbolic and `c₁ > 0` trigonometric branches, plus counterexample to the printed `sinh⁻²` branch for `c₁ > 0`); Biermann–Weierstrass equivalence `biermannWeierstrass_hSol_eq_fSol`; global proof of `repairedEq5Residual_fSol_eq_zero` and `psiSol_isNLSSolution` for all `(a, c₁, c₂, c₃)` satisfying `CondC2`.
- [RationalSolutions.lean](Papers/arxiv_2604_13838/RationalSolutions.lean): Section 5 rational `(C₂^*)` branch (`rationalHSol`, `rationalDSol`, `rationalPhiSol`, `rationalFSol`, `rationalPsiSol`), proving `(h_z)² = R₁(h)`, `repairedEq5Residual = 0`, global `rationalPsiSol_isNLSSolution` for `0 < c₁`, and incompatibility of hyperbolic `(C₃)` with `(C₂^*)`.
- [Applications.lean](Papers/arxiv_2604_13838/Applications.lean): Section 4 Examples 1–5 (Akhmediev breather, `h₀ = 1` bright-solitary case `brightHSol`, Example 3, defocusing Example 4, maximal amplitude formulas and global bounds `abs_fSol_le_norm_psiSol`, `norm_psiSol_le_abs_fSol_zero_zero`), non-vacuity witnesses (`condC2_ex1`, `condC2_ex4`, `condC2Star_peregrine`), and counterexamples for Eq. (5), Eq. (35), Fig. 8 caption, and `c₁ < 0` maximal amplitude.
- [Formalization Notes](#formalization-notes): Formalized statement discrepancies, counterexamples, and repairs.

## Formalization Notes

Formalization notes for compiled statements in Hans Werner Schürmann and Valery Serov, *On hyperbolic and rational solutions of the cubically nonlinear Schrödinger equation* (`Breather_solutions_26.tex`, `arXiv:2604.13838v2`). All counterexamples and repaired theorems are proved under standard Lean axioms inside `namespace Papers.arxiv_2604_13838`.

1. **Relative sign between $\delta_2$ in Eq. (4) and $T$ in Eq. (5) (`Breather_solutions_26.tex:152,160,326,334`, `arXiv:2604.13838v2`)**
   - *Source statement*: Eq. (4) chooses $\delta_2 = -\frac{1}{2}\sqrt{c_3 - (c_1^2 + 4ac_2)h + 4ac_1 h^2 - 4a^2 h^3} \le 0$. Since $d_z = 2\delta_2 \le 0$ and $d(0) = 0$ under `(C₁)`, this forces $d(z) = -\mathrm{sign}(z)\sqrt{h(z)}$ (which Eq. (31) at line 334 uses explicitly via $-i \sinh(z)/\sqrt{\cosh(2z)}$). However, Eq. (5) writes $T := f_z - \mathrm{sign}(z)\sqrt{h(z)}(c_1 - 3ah - af^2)$, and line 326 reports $T = 0$ for Example 1.
   - *Counterexample and repair*: `Papers.arxiv_2604_13838.ex1_literalEq5_ne_zero` proves that for Example 1 ($a=1, c_1=2, c_2=1/4, c_3=1$), the literal residual `literalEq5Residual` at $t = 0$ is nonzero for every $z \neq 0$ (namely `ex1_literalEq5_zero_eq` equals twice $f_z(0,z)$). Replacing $d(z)$ by $-\mathrm{sign}(z)\sqrt{h(z)}$ in `repairedEq5Residual` ($f_z + \mathrm{sign}(z)\sqrt{h(z)}(c_1 - 3ah - af^2)$) makes `repairedEq5Residual_fSol_eq_zero` hold globally on $\mathbb{R}^2$ for all $(a, c_1, c_2, c_3)$ in $P_C$ (`CondC2`), and `psiSol_isNLSSolution` establishes `TauCeti.IsNLSSolution` globally.

2. **Denominator $256$ vs. $216$ in $g_{3h}$ in Eq. (10) (`Breather_solutions_26.tex:192`, `arXiv:2604.13838v2`)**
   - *Source statement*: Eq. (10) prints $g_{2h} = c_1^4/12$, $g_{3h} = -c_1^6/256$, $\Delta_h = 0$.
   - *Counterexample and repair*: `Papers.arxiv_2604_13838.g3hPaperErratum_disc_ne_zero` proves that $g_{2h}^3 - 27(-c_1^6/256)^2 \neq 0$ for all $c_1 \neq 0$. `weierstrassG3_r1Poly_of_condC2` and `weierstrassDisc_r1Poly_of_condC2` prove the exact quartic invariant $g_{3h} = -c_1^6/216$ and $\Delta_h = 0$.

3. **Argument and hyperbolic/trigonometric branch of $\wp(t; g_{2t}, g_{3t})$ (`Breather_solutions_26.tex:217-223`, `arXiv:2604.13838v2`)**
   - *Source statement*: After Eq. (13), both displayed expressions for $\wp(t; g_{2t}, g_{3t})$ write $z$ instead of $t$ inside $\sinh^{-2}$, and the $c_1 > 0$ formula uses $\sinh^{-2}$.
   - *Counterexample and repair*: Since $g_{3t} = c_1^3/1728 > 0$ when $c_1 > 0$, `wpBranchPaperErratum_ode_counterexample` proves that the $\sinh^{-2}$ expression fails $(\wp')^2 = 4\wp^3 - g_{2t}\wp - g_{3t}$ at $c_1 = 2, t = 1$. `wpBranch_pos_ode` proves the trigonometric $\sin^{-2}$ formula (in $t$) satisfies the Weierstrass ODE for $c_1 > 0$, and `wpBranch_neg_ode` proves the $\sinh^{-2}$ formula (in $t$) satisfies it for $c_1 < 0$.

4. **Denominator criterion $K$ in Eq. (17) and $K_{01}, K_{03}$ in Eqs. (22)–(25) (`Breather_solutions_26.tex:238-240,272-283`, `arXiv:2604.13838v2`)**
   - *Source statement*: Eq. (17) writes $K := \alpha_2 f_0^2(z) + \gamma_2(z) - \sqrt{g_{2t}/12} < 0$ from $2\wp \ge 2\sqrt{g_{2t}/12}$, and Eqs. (22)–(25) report $K_{01} = \frac{1}{12}(6\sqrt{2}-7-c_1)c_1$ and $K_{03} = -\frac{1}{12}(6\sqrt{2}+7+c_1)c_1$ ($c_2 > 0$) and $-\frac{1}{12}(c_1+1)c_1$ ($c_2 < 0$).
   - *Counterexample and repair*: For $c_1 < 0$ and large $|z|$, the dropped factor of $2$ causes $K > 0$: `kCriterion_f0Sol_pos_erratum` exhibits $a = -1, c_1 = -2, c_2 = -1/4, c_3 = 1, z = 10$ with $0 < K$. The sharp bound `kCriterionSharp_f0Sol_neg` ($\alpha_2 f_0^2(z) + \gamma_2(z) - 2\sqrt{g_{2t}/12} < 0$) holds for all $z \in \mathbb{R}$ under `(C₂)` and yields global denominator non-vanishing (`denom_ne_zero_of_le_wp`). In Eqs. (22)–(25), the printed formulas use $\sqrt{g_{2h}/12} = c_1^2/12$ rather than $\sqrt{g_{2t}/12} = |c_1|/24$ (`kCriterion_eq22_eq23_counterexamples`), while `kCriterion_f01_zero_exact`, `kCriterion_f01_zero_lt_iff`, `kCriterion_f03_zero_exact`, and `kCriterion_f03_zero_lt_iff` prove the exact values and sign equivalences ($K_{01} < 0 \iff c_1 < 0$ and $K_{03} < 0 \iff 0 < c_1$).

5. **Cubic resolvent coefficient in Eq. (19) and double root in Eq. (21) (`Breather_solutions_26.tex:254,267`, `arXiv:2604.13838v2`)**
   - *Source statement*: Eq. (19) prints $y^3 - \frac{4c_1^2}{a}y^2 + (\frac{4c_1^2}{a^2} + \frac{16c_2}{a})y - \frac{16c_3}{a^2}$ and claims its discriminant vanishes under `(C₂)`. Eq. (21) lists $f_{03}(0) = -2\sqrt{2}\sqrt{c_2/c_1}$ as a simple root of $R_2(\cdot, 0) = 0$ for $c_2 < 0$.
   - *Counterexample and repair*: `eq19_printed_resolvent_discr_ne_zero` shows the printed cubic with $-4c_1^2/a$ has nonzero discriminant at $(1, 2, 1/4, 1)$, whereas Euler's cubic resolvent with $-4c_1/a$ (from `Polynomial.ferrariResolventCubic`) has discriminant $0$ under `(C₂)` (`ferrariResolventCubic_r2Poly_zero_discr`). For $c_2 < 0$, `r2Poly_zero_rootMultiplicity_double_of_condC2_neg` proves $-2\sqrt{2}\sqrt{c_2/c_1}$ is the double root (`rootMultiplicity = 2`), while `r2Poly_zero_multiplicities_of_condC2_neg` gives the two simple roots $2(\sqrt{2} - 2)\sqrt{c_2/c_1}$ and $2(\sqrt{2} + 2)\sqrt{c_2/c_1}$.

6. **Section 4 application notes (`Breather_solutions_26.tex:403,413,424-427,443`, `arXiv:2604.13838v2`)**
   - *Example 2 (line 403)*: For $h_0 = 1$, $h(z) = \cosh^2(z)/\cosh(2z)$ satisfies `(C₂)` and $(h_z)^2 = R_1(h)$ (`brightHSol_ode`), but `brightHSol_zero` shows $h(0) = 1 \neq 0$, so `(C₁)` is not satisfied; moreover `brightHSol_r2Eval_nonpos` shows $R_2 \le 0$ everywhere for this $h(z)$.
   - *Example 3 (line 413)*: Eq. (35) prints $\cosh(z)$ instead of $\sqrt{\cosh(z)}$ in the denominator of $f_0(z)$; `ex3_paper_f0_erratum` shows the printed expression violates $R_2(f_0(1), h(1)) = 0$, while `ex3_f0Sol` and `r2Eval_f0Sol_eq_zero` confirm the corrected expression with $\sqrt{\cosh(z)}$.
   - *Fig. 8 caption (line 443)*: Lists $(a, c_1, c_2, c_3) = (1/8, -2, -1/4, 1)$, which violates `(C₂)` (`fig8_caption_not_condC2`), in contrast to Example 3 at line 407 ($(1/8, 1, 1/2, 1)$).
   - *Example 5 (lines 424–427)*: For $c_1 > 0$, `abs_fSol_le_norm_psiSol` and `norm_psiSol_le_abs_fSol_zero_zero` prove $|f(t, z)| \le |\Psi(t, z)| \le |f(0, 0)|$ globally on $\mathbb{R}^2$. For $c_1 < 0$, `ex4_max_at_zero_zero_counterexample` proves neither $f$ nor $|f|$ attains its global maximum at $(0, 0)$ in Example 4. (Numerical truncations `4.82` and `0.82` at line 432 correspond to $2 + 2\sqrt{2} \approx 4.828$ and $2\sqrt{2} - 2 \approx 0.828$, checked via `ex3_amp_bounds`.)

7. **Section 5 rational `(C₂^*)` cross-reference (`Breather_solutions_26.tex:493,510`, `arXiv:2604.13838v2`)**
   - *Source statement*: Line 493 writes `(C_1), (C_2^*) \ne (C_2), (C_2)` and line 510 writes `{(C_1), (C_2^*), (C_3)}` for the rational family.
   - *Counterexample and repair*: `condC2Star_hyperbolic_f0Sol_r2_ne_zero` verifies that hyperbolic `(C₃)` is incompatible with `(C₂^*)`, while `RationalSolutions.lean` constructs the rational Peregrine profile solving `TauCeti.IsNLSSolution` globally (`rationalPsiSol_isNLSSolution`).

*(Minor typographical note: Eq. (1) at `Breather_solutions_26.tex:129` omits a closing parenthesis before `e^{i\phi(z)}`, formalized as `(f(t,z) + i d(z)) e^{i\phi(z)}` in `psiAnsatz`.)*
