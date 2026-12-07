# Approximate Feedback Linearization for a Nonlinear Hyperbolic PDE Class — Part I: Volterra Truncation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Miroslav Krstic, *Approximate Feedback Linearization for a Nonlinear Hyperbolic PDE Class — Part I: Volterra Truncation* (`arXiv:2607.04361v1`), proving every theorem, proposition, lemma, corollary, and supporting operator/well-posedness estimate in the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximate Feedback Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation*
- **Author(s)**: Miroslav Krstic
- **Copyright**: Copyright © 2026 Miroslav Krstic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04361 (`arXiv:2607.04361v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies boundary stabilization of the nonlinear hyperbolic Volterra PDE
$$u_t(x, t) = u_x(x, t) + F\lbrack u\rbrack(x, t), \qquad u(1, t) = U(t), \qquad u(x, 0) = u_0(x),$$
where $F\lbrack u\rbrack(x) = \sum_{n=2}^\infty \int_{T_n(x)} f_n(x, \xi)\, u^{\otimes n}(\xi)\, d\xi$ on the ordered simplices $T_n(x) = \{\xi \in \mathbb{R}^n : 0 \le \xi_n \le \dots \le \xi_1 \le x\}$. Replacing the exact infinite Volterra backstepping feedback $U(t) = K\lbrack u(\cdot, t)\rbrack(1)$ by its finite order-$N$ truncation $U(t) = K_N\lbrack u(\cdot, t)\rbrack(1)$ introduces a boundary residual $b(t) = K_N\lbrack u\rbrack(1) - K\lbrack u\rbrack(1)$ in the transport target system $w_t = w_x$.

Rather than importing the $L^2(T_n(x))$ controller-kernel slice bound (Proposition 1) or the mild-level backstepping target identity as axioms, this formalization proves both from first principles directly from Assumption 1 (`PlantAssump`) and the repaired Appendix A kernel recursion (`controllerKernel`), establishing both Theorem 1 ($L^\infty$ stability) and Theorem 2 ($L^2$ stability via the truncated transformation $\mathcal{T}_N = I - K_N$) completely under standard Lean axioms.

## Modules

All declarations are defined across the modules under `Papers/arxiv_2607_04361/` inside `namespace Papers.arxiv_2607_04361`:

| Module | Role |
|---|---|
| `Constants.lean` | Sup-norm and $L^2$ stability constants ($\mathrm{Lip}_K, \varepsilon_N, r^*, \bar r, \rho_w, \rho_u^0, \mathrm{Lip}_{\mathcal{T}^{-1}}$, $M_F, L_F, B_{K_N}, \mathrm{Lip}_{K_N}$, $\mathrm{Lip}_K^{(2)}, r_2^*, \bar r_2, \rho_w^{(2)}, \mathrm{Lip}_{\mathcal{T}^{-1}}^{(2)}, \rho_u^{0,(2)}, L_F^{(2)}$), local time bounds, geometric decay, class-$\mathcal{K}$/$\mathcal{KL}$ definitions, and piecewise-linear interpolation |
| `Simplex.lean` | Unit interval and simplex Lebesgue measures (`unitIntervalMeasure`, `simplex`, `simplexMeasure`), $L^1$/$L^2$/$L^\infty$ norms, tensor products, simplex volume $x^n/n!$, and full symmetrization |
| `PartialSymmetrization.lean` | Multilinear telescoping identity, partially ordered domains $D_j(x) \supseteq T_n(x)$, partial symmetrization in $L^2$ and $L^1$, and binomial Cauchy--Schwarz combinatorial bounds |
| `StabilityEnvelopes.lean` | Tail-supremum recursion and class-$\mathcal{KL}$ envelopes `klEnvelope` and `klEnvelope2` for both $L^\infty$ and $L^2$ stability |
| `BacksteppingKernels.lean` | Assumption 1 (`PlantAssump`), $(p - 1 - j, m)$-shuffle coupling operator `couplingOp`, recursive controller kernels `controllerKernel`, joint measurability, and $L^2(T_n(x))$ slice membership |
| `VolterraOperators.lean` | Explicit Proposition 1 constants (`controllerDK`, `controllerCK`, `controllerUpsilonK`), spatial Volterra operators $F, K, K_N, \widetilde K_N, \mathcal{T}, \mathcal{T}_N$, and algebraic decompositions |
| `AppendixAErratum.lean` | Constant quadratic plant witness `constQuadPlant` ($f_2 \equiv 1$, $f_n \equiv 0$ for $n \ne 2$) and explicit counterexample showing that omitting cross-shuffles in Appendix A `eq:Bdef` leaves a nonzero order-$c^3$ transport residual $-c^3/40$ |
| `TransportSystem.lean` | Linear transport target solution `transportSol`, $L^\infty$ and $L^2$ transport propagation estimates (Lemmas 7 and 12), and canonical $L^\infty$/$L^2$ mild solution predicates (Definition 1) |
| `KernelSliceBound.lean` | Complete inductive proof of the $L^2(T_n(x))$ controller-kernel slice bound (Proposition 1) and the Cauchy--Schwarz $L^1(T_n(x))$ slice bound (Lemma 3) |
| `SupNormOperators.lean` | Pointwise tail bound (Lemma 1), truncation tail bound (Lemma 2), $L^\infty$ boundedness/Lipschitzness of $K$ and $\mathcal{T}$ (Lemmas 4–6), local invertibility and Lipschitzness of $\mathcal{T}^{-1}$ (Corollary 1, Appendix B Lemmas 14–15), and $F$/$K_N$ bounds (Appendix C Lemmas 16–17) |
| `L2Operators.lean` | $L^2$ tail-operator bound (Lemma 10), symmetric $L^2$ bounds (`eq:BKN_MF_L2`), partially symmetrized $L^2$ Lipschitzness of $K, K_N, F$ (Lemma 11, Appendix D Lemma 18), and uniform-in-$N$ $L^2$ invertibility of $\mathcal{T}_N$ (Appendix D Lemma 19) |
| `WellPosednessSup.lean` | Banach fixed-point local well-posedness in $L^\infty$ (Lemma 8), shift concatenation, maximal solution `maximalMildSol`, and continuation inside a ball (Lemma 9) |
| `WellPosednessL2.lean` | Banach fixed-point local well-posedness in $L^2$ (Lemma 13 part 1), shift concatenation, maximal solution `maximalMildSolL2`, and $L^2$ continuation inside a ball (Lemma 13 part 2) |
| `TargetCharacteristics.lean` | Closed-loop boundary residual `closedLoopResidual`, `closedLoopResidualOn`, $L^\infty(0, \infty)$ membership, and characteristic integral helpers |
| `TargetIdentity.lean` | Mild-level backstepping target-system identity (`backsteppingT_ae_eq_transportSol` in $L^2$ and `backsteppingT_eq_transportSol` pointwise in $L^\infty$) |
| `SupNormStability.lean` | Main $L^\infty$ stability theorem (Theorem 1, Steps 1–5) and non-degenerate witness `main_sup_stability_nonvacuous` on `constQuadPlant` |
| `L2Stability.lean` | Main $L^2$ stability theorem (Theorem 2, Steps 1–5), Remark 1 norm-frame comparison (`remark_l2_more_conservative`), and non-degenerate witness `main_l2_stability_nonvacuous` on `constQuadPlant` |

## Formalization Map

Every numbered item in `Trunc-Aut-14.tex` (`arXiv:2607.04361v1`) is formalized:

| Paper item | TeX label | Lean declaration (`Papers.arxiv_2607_04361.*`) |
|---|---|---|
| Assumption 1 | `ass:fnbound` | `PlantAssump` (`BacksteppingKernels.lean`) |
| Proposition 1 | `prop:L2bound` | `controllerKernel_simplexL2Norm_sq_le`, `controllerKernel_simplexL2Norm_sq_unit_le`, `exists_controllerKernel_L2_bound` (`KernelSliceBound.lean`) |
| Theorem 1 | `thm:main` | `main_sup_stability`, `main_sup_global_existence`, `main_sup_practical_stability`, `main_sup_finite_time_attractivity`, `main_sup_asymptotic_stability`, `main_sup_residual_geometric_decay`, `main_sup_practical_bound_limit`, `main_sup_stability_nonvacuous` (`SupNormStability.lean`) |
| Lemma 1 | `lem:pointwise_tail` | `abs_volterraTerm_unit_le_linfNorm` (`SupNormOperators.lean`) |
| Lemma 2 | `lem:trunc_tail` | `abs_volterraK_sub_truncVolterraK_unit_le` (`SupNormOperators.lean`) |
| Lemma 3 | `lem:knL1` | `controllerKernel_simplexL1Norm_le`, `controllerKernel_simplexL1Norm_le_const` (`KernelSliceBound.lean`) |
| Lemma 4 | `lem:Kbdd` | `linfNorm_volterraK_le` (`SupNormOperators.lean`) |
| Lemma 5 | `lem:KLip` | `linfNorm_volterraK_sub_le`, `lipK_zero` (`SupNormOperators.lean`, `Constants.lean`) |
| Lemma 6 | `lem:TLip` | `linfNorm_backsteppingT_sub_le` (`SupNormOperators.lean`) |
| Corollary 1 | `cor:state_from_w` | `linfNorm_backsteppingTInv_le`, `linfNorm_le_lipTInv_mul_of_backsteppingT_ae_eq` (`SupNormOperators.lean`) |
| Lemma 7 | `lem:transport` | `linfNorm_transportSol_le_of_le_one`, `linfNorm_transportSol_le_of_one_le`, `linfNorm_transportSol_le_max` (`TransportSystem.lean`) |
| Definition 1 | `rem:canonical_rep` | `mildOp`, `IsCanonicalMildSolOn`, `IsCanonicalMildSolIio`, `IsCanonicalMildSol` (`TransportSystem.lean`) |
| Lemma 8 | `lem:wellposed` | `exists_local_mildSol_sup`, `local_wellposed_sup_on`, `unique_canonicalMildSolOn_of_le_R` (`WellPosednessSup.lean`) |
| Lemma 9 | `lem:continuation` | `tmaxSup_eq_top_of_bound_lt` (`WellPosednessSup.lean`) |
| Lemma 10 | `lem:tailL2` | `abs_tailVolterraK_le_l2Norm`, `abs_tailVolterraK_unit_le_l2Norm`, `l2Norm_tailVolterraK_le_l2Norm` (`L2Operators.lean`) |
| Lemma 11 | `lem:KLipL2` | `l2Norm_volterraK_sub_le`, `l2Norm_truncVolterraK_sub_le` (`L2Operators.lean`) |
| Lemma 12 | `lem:transportL2` | `l2Norm_sq_transportSol_eq`, `l2Norm_sq_transportSol_le`, `l2Norm_transportSol_le_of_one_le` (`TransportSystem.lean`) |
| Lemma 13 | `lem:wellposedL2` | `exists_local_mildSol_l2`, `local_wellposed_l2_on`, `tmaxL2_eq_top_of_bound_lt` (`WellPosednessL2.lean`) |
| Theorem 2 | `thm:L2` | `main_l2_stability`, `main_l2_global_existence`, `main_l2_practical_stability`, `main_l2_finite_time_attractivity`, `main_l2_asymptotic_stability`, `main_l2_limits_at_top`, `main_l2_stability_nonvacuous` (`L2Stability.lean`) |
| Remark 1 | `rem:L2frames` | `remark_l2_more_conservative` (`L2Stability.lean`) |
| Appendix A | `app:kndef` | `couplingOp`, `controllerKernel`, `controllerKernel_two_eq`, `controllerKernel_succ_eq` (`BacksteppingKernels.lean`); counterexample in `AppendixAErratum.lean` |
| Appendix B, Lemma 14 | `lem:Tinv` | `exists_unique_backsteppingT_inv` (`SupNormOperators.lean`) |
| Appendix B, Lemma 15 | `lem:TinvLip` | `linfNorm_backsteppingTInv_sub_le` (`SupNormOperators.lean`) |
| Appendix C, Lemma 16 | `lem:Fbounds` | `linfNorm_plantF_le`, `linfNorm_plantF_sub_le` (`SupNormOperators.lean`) |
| Appendix C, Lemma 17 | `lem:KNbounds` | `abs_truncVolterraK_unit_le`, `abs_truncVolterraK_unit_sub_le` (`SupNormOperators.lean`) |
| Appendix D, Lemma 18 | `lem:FLipL2` | `linfNorm_plantF_sub_le_l2Norm` (`L2Operators.lean`) |
| Appendix D, Lemma 19 | `lem:TNinv` | `exists_unique_truncBacksteppingT_inv`, `truncBacksteppingTInv_zero_ae`, `l2Norm_truncBacksteppingTInv_sub_le` (`L2Operators.lean`) |

## Formalization Notes

- **Appendix A (`app:kndef`, `eq:Bdef`–`eq:kndef`, `Trunc-Aut-14.tex:1055-1076`, `arXiv:2607.04361v1`)**:
  Two minor indexing/shuffle issues appear in the reproduced Appendix A kernel recursion:
  1. Equation `eq:kndef` (`Trunc-Aut-14.tex:1073`) writes the upper summation limit as $\sum_{m=2}^{n} B_n^m[k_{n-m+1}, f_m]$, where $m = n$ would reference an order-$1$ kernel $k_1$ (the controller kernels are indexed by $n \ge 2$, and `Trunc-Aut-14.tex:1079` itself states that the recursion uses only $k_2, \dots, k_{n-1}$). The repaired sum runs over $2 \le m \le n - 1$.
  2. Equation `eq:Bdef` (`Trunc-Aut-14.tex:1057-1061`) applies the permutation-summation operator $D_j^{n-m+1,m}$ only to $k_{n-m+1}$ while keeping $f_m(s, \xi_{n-m+1}, \dots, \xi_n)$ fixed outside the shuffle sum. As proved in `Papers.arxiv_2607_04361.paperUnshuffledK3_fails_order3_cancellation` (`AppendixAErratum.lean`) on the constant quadratic plant `constQuadPlant` ($f_2 \equiv 1$, $f_n \equiv 0$ for $n \ne 2$, satisfying `PlantAssump constQuadPlant 1 1`), omitting the two cross-shuffles at $(n, m, j) = (3, 2, 1)$ changes $\int_{T_3(1)} k_3(1, \xi)\, d\xi$ from $-1/80$ to $-1/120$ and leaves a nonzero order-$c^3$ backstepping transport residual $-c^3/40 \ne 0$ at $x = 1$ for every nonzero constant profile $u_0 \equiv c$.

  In `BacksteppingKernels.lean`, `couplingOp` repairs `eq:Bdef` by summing over all $(p - 1 - j, m)$-shuffles $(S, T)$ of $\{i \in \mathrm{Fin}\, n : j \le i\}$ applied jointly to $k_{n-m+1}$ and $f_m$, and `controllerKernel` sums over $2 \le m \le n - 1$. Under this repair, `AppendixAErratum.lean` confirms exact third-order transport cancellation (`order3TransportResidual = 0`), `KernelSliceBound.lean` establishes Proposition 1 (`controllerKernel_simplexL2Norm_sq_le`), `TargetIdentity.lean` proves the mild-level target-system identity (`backsteppingT_ae_eq_transportSol` and `backsteppingT_eq_transportSol`), and `SupNormStability.lean` and `L2Stability.lean` complete Theorems 1 and 2 in full.

- **Explicit Proposition 1 constants (`VolterraOperators.lean`, `KernelSliceBound.lean`, `SupNormStability.lean`, `L2Stability.lean`)**:
  Because Proposition 1 (`prop:L2bound`, `Trunc-Aut-14.tex:142-153`) is proved from first principles (`controllerKernel_simplexL2Norm_sq_le`, `exists_controllerKernel_L2_bound`) rather than axiomatized, Lemmas 1–19 and Theorems 1–2 (`main_sup_stability`, `main_l2_stability`) instantiate the Proposition 1 constants $(D_K, C_K, \Upsilon_K)$ directly at the explicit proved positive formulas `controllerDK D_f = D_f`, `controllerCK D_f rho_f = (4 * D_f + 2) / rho_f`, and `controllerUpsilonK = 1`.

- **Measurability and ball-scoped uniqueness (`BacksteppingKernels.lean`, `SupNormStability.lean`, `L2Stability.lean`)**:
  `PlantAssump` (`ass:fnbound`, `Trunc-Aut-14.tex:132-138`) specifies a jointly Borel measurable representative `Measurable (Function.uncurry (f n))` satisfying $|f_n(x, \xi)| \le n!\, D_f / \rho_f^{n-1}$ pointwise on $T_n(x)$ for $x \in [0, 1]$, ensuring the 1D characteristic integrals defining $k_n$ in Appendix A are well-defined and measurable. In Theorems 1 and 2 (`main_sup_stability`, `main_l2_stability`), global uniqueness is explicitly scoped to canonical mild solutions remaining in the closed ball of radius $r_0$, matching the contraction-mapping domain in Lemmas 8 and 13 and the proofs of Theorems 1 and 2 (`Trunc-Aut-14.tex:557, 609, 985`).
