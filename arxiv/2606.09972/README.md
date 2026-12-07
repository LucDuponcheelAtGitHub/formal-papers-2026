# Maximal Transcendentality of the Double-Scaled PCM

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Evgeny Sobko, *Maximal Transcendentality of the Double-Scaled PCM* (`arXiv:2606.09972v2`). All declarations live inside `namespace Papers.arxiv_2606_09972` and all theorems are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or conjectures.

## Source & Attribution

- **Title**: *Maximal Transcendentality of the Double-Scaled PCM*
- **Author(s)**: Evgeny Sobko
- **Copyright**: Copyright © 2026 Evgeny Sobko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09972 (`arXiv:2606.09972v2`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical and algebraic theorems in the compiled LaTeX source (`MTDSPCM.tex`), including:

- **Graded zeta ring and odd-zeta Hilbert series (`MTDSPCM.tex:188, 211-214, 338-342`)**: construction of $\mathbb{Q}[\log 2, \pi^2, \zeta(3), \zeta(5), \ldots]$ with transcendental weight grading, evaluation homomorphism to $\mathbb{R}$, $\pi$-degree, $\partial_{\log 2}$, and the infinite product identity $\prod_{k=0}^\infty (1 - X^{2k+3})^{-1} = \sum_{w \ge 0} d_w X^w$.
- **Wiener–Hopf linear system inverse (`MTDSPCM.tex:225-235, 442-458`)**: formalization of `whMatrix`, counterexample at $N = 0$ to the literal power of $2$ printed in `\label{InverseA}`, and all-$N$ proof of the repaired exact rational inverse `whMatrixInv` (see [Formalization Notes](#formalization-notes)).
- **Wiener–Hopf factorization and Bell series (`MTDSPCM.tex:161-165, 176-218`)**: analytic factors $R_+(p)$ and $G_+(p)$, unit-disk product $R_+(p) = e^{ip\log 2} U(p) V(p)$, the Section 1 kernel normalization discrepancy and repaired factor `whKernelFactorPlus` (see [Formalization Notes](#formalization-notes)), exponential Bell power series for $R_+$, $U$, $V$, and $R_+^{-1}$, uniform transcendentality, and unit-disk convergence.
- **Wiener–Hopf recursion, Proposition 1, and energy mode selection (`MTDSPCM.tex:131-133, 145-170, 220-255`)**: equivalence between the projection equation `\eqref{WHeqn}` and `\eqref{WH_iteration}`, Proposition 1 (`isWeightedHomogeneous_symBeta`, `whBeta_mem_zetaSubring`), and integration of $(b^2 - t^2)^{\pm 1/2}$ giving `\eqref{energy}`.
- **Even-zeta cancellation, Proposition 2, and hidden gauge group (`MTDSPCM.tex:259-301, 327-329`)**: exact operator `mulK2Op`, even power series gauge action `evenAct`, proof that $\beta_{\frac{1}{2}, -j} = \tilde{\beta}_{\frac{1}{2}, -j}$ and $\beta_{-\frac{1}{2}, 1-j} = \tilde{\beta}_{-\frac{1}{2}, 1-j}$, Proposition 2 (`piDeg_symBeta_le_min`), gauge subgroups $\mathcal{G}_{\mathrm{even}}$, $\mathcal{G}_{\mathrm{even}}^{(m)}$, $\mathcal{G}_{\mathrm{even}}^t$, $\mathcal{G}_{\mathrm{even}}^{(m),t}$, and density of $\mathcal{G}_{\mathrm{even}}^t$ in $\mathcal{G}_{\mathrm{even}}(\mathbb{R})$.
- **Shift operator, `\eqref{log2der}`, and Main Theorem (`MTDSPCM.tex:302-315`)**: exact derivation `\eqref{log2der}`, shifted power series identity in `ZetaPoly⟦X⟧` and `ℝ⟦X⟧`, and asymptotic equivalence $E(\bar b + \log 2) - E_V(\bar b) = O(\bar b^{1 - N})$ with $\beta^V_{-\frac{1}{2}, 1-j} \in \mathbb{Q}[\zeta(3), \zeta(5), \ldots]$ of weight $j + 1$.
- **Small-$b$ expansion (`MTDSPCM.tex:121-143, 387-436`)**: coordinate kernel `dsKernel`, small-$t$ Taylor expansion `\eqref{Ksmallb}`, contraction mapping existence and uniqueness for small $b$, iterative polynomial recursion $\phi_n(x)$, and explicit vacuum energy coefficients through $b^{13}/\pi^{13}$.
- **Explicit large-$\bar b$ coefficients and Section 3 observations (`MTDSPCM.tex:316-354`)**: kernel-verified coefficients $c_1, \dots, c_{12}$, nine-order vacuum energy display, and formal verification of the concrete mathematical claims in Observations 1–3.

**Truthful scope note on empirical observations and physics background**: Section 3 (`MTDSPCM.tex:335-354`) explicitly presents Observations 1–3 as empirical patterns observed across 35 perturbative orders in the supplemental Mathematica notebook `anc/dspcm.nb`. In Lean, we prove the all-weights odd-zeta Hilbert series product (`hasProd_oddZetaHilbertSeries_inv`, `oddZetaHilbertSeries_eq_tprod_inv`), full odd-zeta span and strict positivity for all weights $0 \le w \le 12$ (`obsOne_fullSpan_le_twelve`, `obsTwo_monomial_coeff_pos`, `obsTwo_realC_nonneg`, `obsTwo_realC_pos`), the negative higher-mode counterexample $\beta^V_{-5/2, 3} = -\frac{3}{4}\zeta(3) < 0$ (`symBetaV_three_zero`, `whBetaV_three_zero_neg`), and the Observation 3 explicit derivative $\partial_{\zeta(3)} c_{12}$ and collinearity angle $\sin\theta_{a,b} = 7.0 \times 10^{-4} \pm 5 \times 10^{-6} < 0.0011$ (`dOddZeta_zero_symC_twelve`, `obsThree_sin_theta_approx`, `obsThree_sin_theta_lt`). Orders $13 \le n \le 35$ in `dspcm.nb` and the numerical Borel/Richardson estimate ($\sim e^{-2.00004 b}$) in Section 4 (`MTDSPCM.tex:367`) are numerical supplemental checks not formalized as all-orders Lean theorems; similarly, the derivation of the double-scaled Bethe-ansatz integral equation from the finite-density $SU(N)$ PCM is background physics context (`MTDSPCM.tex:98-119`) preceding the integral equation `\eqref{DSinCoord}` and Wiener–Hopf system `\eqref{WH_iteration}`.

## Module Map

| Module | Key Declarations & Content |
| :--- | :--- |
| [Papers/arxiv_2606_09972.lean](Papers/arxiv_2606_09972/) | Root export importing all eight formalized submodules |
| [ZetaRing.lean](Papers/arxiv_2606_09972/ZetaRing.lean) | `ZetaPoly`, `zetaWeight`, `zetaEval`, `piDeg`, `dLogTwo`, `oddZetaHilbertSeries`, `hasProd_oddZetaHilbertSeries_inv`, `oddZetaHilbertSeries_eq_tprod_inv` |
| [MatrixInverse.lean](Papers/arxiv_2606_09972/MatrixInverse.lean) | `whMatrix`, `whMatrixInvPrinted`, `whMatrix_mul_whMatrixInvPrinted_zero_ne_one`, `whMatrixInv`, `whMatrix_mul_whMatrixInv`, `whMatrixInv_mul_whMatrix`, `whMatrix_mulVec_unique` |
| [Factorization.lean](Papers/arxiv_2606_09972/Factorization.lean) | `whRegularPlus`, `whFactorPlus`, `whRegularPlus_eq_exp_mul_whEvenFactor_mul_whOddFactor`, `whFactorPlus_one_mul_conj_inv_ne_coth`, `whKernelFactorPlus`, `whKernelFactorPlus_mul_conj_inv_of_pos`, `symRSeries`, `symUSeries`, `symVSeries`, `hasSum_zetaEval_symRCoeff` |
| [WhRecursion.lean](Papers/arxiv_2606_09972/WhRecursion.lean) | `SatisfiesWhEqn`, `whEqn_iff_whSystem`, `whBetaWith`, `symBeta`, `symBetaTilde`, `symBetaV`, `isWeightedHomogeneous_symBeta`, `whBeta_mem_zetaSubring`, `energyPartialSum_eq_integral` |
| [EvenGauge.lean](Papers/arxiv_2606_09972/EvenGauge.lean) | `mulK2Op`, `evenAct`, `symBeta_eq_evenAct_symBetaTilde`, `symBeta_one_eq_symBetaTilde`, `piDeg_symBeta_le_min`, `evenGaugeSubgroup`, `evenGaugeCutoffSubgroup`, `evenGaugeTransSubgroup`, `dense_zetaEval_evenGaugeTransSubgroup` |
| [ShiftAndMain.lean](Papers/arxiv_2606_09972/ShiftAndMain.lean) | `shiftOp`, `dLogTwo_symBetaTilde`, `dLogTwo_symBeta_one_succ`, `symBeta_one_add_two_eq_sum`, `energyLargeBSeries_symBeta_subst`, `energyLargeBSeries_whBeta_subst`, `isWeightedHomogeneous_symBetaV_energy`, `energyPartialSum_shift_sub_energyVPartialSum_isBigO` |
| [SmallBExpansion.lean](Papers/arxiv_2606_09972/SmallBExpansion.lean) | `dsKernel`, `hasSum_dsKernel_small`, `IsDsSolution`, `contractingWith_smallBOperator`, `existsUnique_isDsSolution`, `smallBEnergyCoeff_explicit`, `smallBEnergyCoeffReal_explicit`, `smallBEnergyCoeffReal_mem_oddZetaSubring_sum` |
| [LargeBExplicit.lean](Papers/arxiv_2606_09972/LargeBExplicit.lean) | `symC_one`–`symC_twelve`, `energyExpansionV_nine`, `obsOne_fullSpan_le_twelve`, `obsTwo_monomial_coeff_pos`, `obsTwo_realC_pos`, `whBetaV_three_zero_neg`, `dOddZeta_zero_symC_twelve`, `obsThree_sin_theta_approx` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_09972'
lake exe axioms --module 'Papers.arxiv_2606_09972'
```

## Formalization Notes

This document records mathematical discrepancies identified and repaired while formalizing Evgeny Sobko, *Maximal Transcendentality of the Double-Scaled PCM* (`arXiv:2606.09972v2`, `MTDSPCM.tex`).

### 1. Inverse Wiener–Hopf Matrix $(A^{(N)})^{-1}$ (`MTDSPCM.tex:442-458`)

- **Source statement**: In Appendix B (`\eqref{InverseA}`, `MTDSPCM.tex:442-458` of `arXiv:2606.09972v2`), the printed formula for $(A^{(N)})^{-1}_{j,s}$ contains $2^{N + \frac{1}{2} - j}$ in both the diagonal branch ($s = j$) and the strict lower-triangular branch ($s < j$):
  $$(A^{(N)})^{-1}_{j,j} = (-1)^{j-N}\, 2^{N+\frac{1}{2}-j}, \qquad (A^{(N)})^{-1}_{j,s} = \frac{2^{N+\frac{1}{2}-j}\bigl(N+\frac{1}{2}-s\bigr)\binom{N-j-\frac{1}{2}}{j-s-1}}{(j-s)\,2^{j-s}\,(-1)^{N-j}} \quad (s < j).$$
  Meanwhile, Eq. `\eqref{WH_iteration}` (`MTDSPCM.tex:230-235`) defines
  $$A^{(N)}_{s,j} = \frac{(-1)^{N-s}\bigl(N+\frac{1}{2}-j\bigr)_{s-j}}{(s-j)!\,2^{N+s+1-2j}} \quad (j \le s),$$
  so the diagonal entries of $A^{(N)}$ are $A^{(N)}_{j,j} = (-1)^{N-j} 2^{-(N+1-j)}$.
- **Discrepancy and counterexample**: Because of the extra factor $2^{-1/2}$ in $2^{N+\frac{1}{2}-j}$ relative to $2^{N+1-j}$, the matrix product with the literal printed formula equals $2^{-1/2} I$ rather than the identity matrix $I$. At $N = 0$, $A^{(0)}_{0,0} = \frac{1}{2}$ while the printed formula gives $2^{1/2} = \sqrt{2}$, yielding product entry $(\sqrt{2})^{-1} \neq 1$. This is proved under standard Lean axioms in [`whMatrix_mul_whMatrixInvPrinted_zero_ne_one`](Papers/arxiv_2606_09972/MatrixInverse.lean) (using [`whMatrix`](Papers/arxiv_2606_09972/MatrixInverse.lean) and [`whMatrixInvPrinted`](Papers/arxiv_2606_09972/MatrixInverse.lean)).
- **Repair and downstream verification**: Replacing $2^{N+\frac{1}{2}-j}$ by $2^{N+1-j}$ in both the $s = j$ and $s < j$ branches defines the rational matrix [`whMatrixInv`](Papers/arxiv_2606_09972/MatrixInverse.lean), proved to satisfy both two-sided inverse identities `whMatrix N * whMatrixInv N = 1` ([`whMatrix_mul_whMatrixInv`](Papers/arxiv_2606_09972/MatrixInverse.lean)) and `whMatrixInv N * whMatrix N = 1` ([`whMatrixInv_mul_whMatrix`](Papers/arxiv_2606_09972/MatrixInverse.lean)), as well as solution uniqueness [`whMatrix_mulVec_unique`](Papers/arxiv_2606_09972/MatrixInverse.lean), for all $N \in \mathbb{N}$. All downstream formalizations (Proposition 1, Proposition 2, `\eqref{log2der}`, Main Theorem, and the explicit expansion coefficients $c_1, \dots, c_{12}$) are proved using `whMatrixInv`.

### 2. Wiener–Hopf Factorization of $\mathcal{K}(p) = \coth(\frac{\pi |p|}{2})$ (`MTDSPCM.tex:161-165`)

- **Source statement**: In Section 1 (`MTDSPCM.tex:161-165` of `arXiv:2606.09972v2`), the text defines
  $$G_+(p) = \frac{1}{\sqrt{\pi}\,p^{\frac{1}{2}}} \frac{\Gamma\bigl(\frac{1}{2} - i\frac{p}{2}\bigr)}{\Gamma\bigl(1 - i\frac{p}{2}\bigr)}$$
  and describes $G_\pm(p)$ as the Wiener–Hopf factorization of the kernel $\mathcal{K}(p) = \coth\frac{\pi |p|}{2} = (G_+(p) G_-(p))^{-1}$ (with conjugate factor $G_-(p) = \overline{G_+(p)}$ for $p > 0$).
- **Discrepancy and counterexample**: Evaluating `whFactorPlus` ($G_+(p) = p^{-1/2} R_+(p)$) for $p > 0$ using Legendre/Euler identities gives $R_+(p) R_+(-p) = \frac{2}{\pi p} \tanh(\frac{\pi p}{2})$ ([`whRegularPlus_mul_neg`](Papers/arxiv_2606_09972/Factorization.lean)), so
  $$\bigl(G_+(p)\,\overline{G_+(p)}\bigr)^{-1} = \frac{\pi p^2}{2} \coth\!\left(\frac{\pi p}{2}\right) \neq \coth\!\left(\frac{\pi p}{2}\right)$$
  ([`whFactorPlus_mul_conj_inv_of_pos`](Papers/arxiv_2606_09972/Factorization.lean)). At $p = 1$, `(whFactorPlus 1 * starRingEnd ℂ (whFactorPlus 1))⁻¹ ≠ (Real.coth (Real.pi / 2) : ℂ)` is proved in [`whFactorPlus_one_mul_conj_inv_ne_coth`](Papers/arxiv_2606_09972/Factorization.lean).
- **Repair and reconciliation**: The true symmetric Wiener–Hopf factor of $\coth(\frac{\pi |p|}{2})$ replaces $(\sqrt{\pi}\, p^{1/2})^{-1}$ by $(p/2)^{1/2}$, giving [`whKernelFactorPlus`](Papers/arxiv_2606_09972/Factorization.lean) ($G_+^{\mathrm{kern}}(p) = (p/2)^{1/2} \frac{\Gamma(\frac{1}{2}-i\frac{p}{2})}{\Gamma(1-i\frac{p}{2})}$), which is proved to satisfy `(whKernelFactorPlus p * starRingEnd ℂ (whKernelFactorPlus p))⁻¹ = (Real.coth (Real.pi * p / 2) : ℂ)` for all $p > 0$ in [`whKernelFactorPlus_mul_conj_inv_of_pos`](Papers/arxiv_2606_09972/Factorization.lean). Because the overall power of $p$ drops out of the homogeneous Wiener–Hopf equation `\eqref{WHeqn}` (`MTDSPCM.tex:159`) once $G_+(p) = p^{-1/2} R_+(p)$ (`MTDSPCM.tex:176`), the formalization preserves both the paper's `whFactorPlus`/`whRegularPlus` entering `\eqref{WHeqn}` and `\eqref{R_+}` and the repaired kernel factor `whKernelFactorPlus`.
