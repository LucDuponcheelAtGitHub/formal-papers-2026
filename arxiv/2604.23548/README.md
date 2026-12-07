# Formalization of `arXiv:2604.23548v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, main theorem, asymptotic remark,
fixed-point power-flow model, and complexity analysis in *Unsupervised Learning for AC Optimal
Power Flow with Fast Physics-Aware Layer* (`arXiv:2604.23548v2`).

## Source & Attribution

- **Title**: *Unsupervised Learning for AC Optimal Power Flow with Fast Physics-Aware Layer*
- **Author(s)**: Jiebao Zhang, Haoyu Yan, Zhichao Sheng, Hongwen Yu, Shuang Ye, Haoyu Wang, Ye Shi
- **Copyright**: Copyright © 2026 Jiebao Zhang, Haoyu Yan, Zhichao Sheng, Hongwen Yu, Shuang Ye, Haoyu Wang, Ye Shi (retained under CC BY 4.0; `\copyrightyear{2026}`).
- **Source**: https://arxiv.org/abs/2604.23548 (`arXiv:2604.23548v2`); DOI: https://doi.org/10.1145/3744255.3811718; arXiv cs.CE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Zero `sorry`s, standard Lean axioms only**: Every declaration in this formalization is proved
  with zero `sorry`s solely under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- **Source discrepancy (Case 1 display typo)**: The displayed equations in Theorem 4.1
  (`eenergy26-28-arxiv.tex:726-734`) and Appendix A Theorem A.1 (`eenergy26-28-arxiv.tex:1258-1266`)
  write the unnormalized inner product $\langle \bm{g}^\star, \widehat{\bm{g}}^{k+1} \rangle$
  where the surrounding prose, Remark 4.1, and Appendix A proof establish the bound for the
  normalized cosine similarity $\cos(\bm{g}^\star, \widehat{\bm{g}}^{k+1})$. Both the
  counterexample to the literal unnormalized display
  (`unnormalized_inner_product_display_counterexample`) and the full proof of the intended
  cosine-similarity theorem (`gradient_directional_alignment`) are formalized; see
  [Formalization Notes](#formalization-notes).
- **Empirical sections**: Section 5 (`Experiments`, including the empirical constant estimation in
  Section 5.3 / Tables 6--7) and Appendices B--D report numerical benchmarks and plots on
  IEEE/PEGASE/NESTA/PGLib test cases and contain no additional mathematical theorems.

## Module Structure

- `Papers/arxiv_2604_23548.lean` — Root export module.
- `Papers/arxiv_2604_23548/Defs.lean` — AC-OPF formulation built on `Optimization.PiPowerFlow`,
  primal-dual Lagrangian, bus/variable partition `(x, z, z̃)`, post-completion map, canonical
  cosine similarity aliasing `InnerProductSpace.cosineSimilarity`, local contraction data
  (Lemma 4.1), one-step Jacobian assumptions (Lemma 4.2), Assumptions 4.1--4.4, and constants
  `d₀, C₁, ε_∞, Δε_k, ε_k`.
- `Papers/arxiv_2604_23548/OneStepDiff.lean` — Contraction and convergence consequences of
  Lemma 4.1, Neumann-series invertibility and Implicit Function Theorem derivation of
  `J^{ID}_x z⋆`, exact and one-step chain rules, proof of Lemma 4.2 (`lemma:os_id_error`), and
  composite `K`-step operator `T^[K]` contraction, exact implicit Jacobian invariance, Lipschitz
  bounds `L_{T,K}` and `L_{J,K}`, constructive `OneStepJacobianAssumptions`, and asymptotic error
  decay.
- `Papers/arxiv_2604_23548/GradientAlignment.lean` — Appendix A intermediate bounds, proof of
  Theorem 4.1 (`thm:gradient_direction_align` / `app:proof_gradient_direction_align`), display-typo
  counterexample to the literal unnormalized inner-product inequality, Remark 4.1 (`Filter.liminf`
  bound), and constructive composite `K`-step asymptotic alignment guarantee with non-vacuity
  witness.
- `Papers/arxiv_2604_23548/PowerFlowAndComplexity.lean` — AC-OPF branch-flow and undirected
  `Optimization.PiPowerFlow` nodal equivalences, post-completion exactness, Algorithm 2 hybrid
  solver identity, concrete 2-bus AC-OPF FDPF local contraction, AC-OPF feasibility, and joint
  non-vacuity witness, and Section 4.5 `Asymptotics.IsBigO` complexity analysis.

## Paper-to-Lean Correspondence

| Paper Item | Source Reference | Lean Declaration (`Papers.arxiv_2604_23548.*`) |
| --- | --- | --- |
| AC-OPF formulation, branch & nodal flows | Sec. 3, eqs. (1a)--(1h) | `ACOPFNetwork`, `branchActiveFlow_eq_paper_formula`, `branchReactiveFlow_eq_paper_formula`, `nodalOutActive_eq_nodalPiOutActive`, `nodalPiOutActive_eq_two_mul_nodalOutActive`, `IsACOPFFeasible` |
| Primal-dual Lagrangian | Sec. 4.1, lines 512--519 | `primalDualLagrangian`, `primalDualLagrangian_ge_objective`, `primalDualLagrangian_eq_objective_of_feasible` |
| Bus/variable partition & post-completion | Sec. 4.2, Fig. 1 | `PredictionVars`, `CompletionVars`, `PostCompletionVars`, `postCompletion`, `concatenateState_satisfiesPowerFlow_of_completion` |
| Exact & one-step loss chain rules | Sec. 4.3, eqs. (3) & (5) | `hasFDerivAt_exact_loss_comp`, `hasFDerivAt_oneStep_loss_comp`, `hasFDerivAt_oneStep_loss_comp_iterate` |
| Lemma 4.1 (Local contraction of FDPF) | Sec. 4.3, `lemma:fdpf_contraction` | `LocalContractionData`, `norm_fpIterate_sub_zStar_le`, `tendsto_fpIterate`, `twoBusFDPF_localContraction`, `twoBusFDPF_zStar_isACOPFFeasible` |
| Fixed-point IFT Jacobian `J^{ID}_x z⋆` | Sec. 4.3, eq. (4) | `exactImplicitJacobian`, `hasFDerivAt_fixedPoint_eq_exactImplicitJacobian`, `exists_fixedPoint_hasStrictFDerivAt_exactImplicitJacobian` |
| Lemma 4.2 (One-step Jacobian error) | Sec. 4.3, `lemma:os_id_error` | `one_step_jacobian_approx_error`, `one_step_jacobian_approx_error_geom` |
| Assumptions 4.1--4.4 & joint witness | Sec. 4.3, `ass:lipschitz_loss_grad`--`ass:op_norm_bound` | `GradientAlignmentAssumptions`, `twoBusFDPF_joint_nonvacuity` |
| Theorem 4.1 / Appendix A Thm. A.1 | Sec. 4.3 & App. A, `thm:gradient_direction_align` | `gradient_directional_alignment`, `inner_trueGrad_approxGrad_pos`, `unnormalized_inner_product_display_counterexample` |
| Remark 4.1 (Asymptotic alignment bound) | Sec. 4.3, lines 741--755 | `epsK_eq_epsInf_add_deltaEpsK`, `tendsto_epsK_epsInf`, `asymptotic_alignment_lower_bound` |
| Composite operator `T^[K]`, constants & Alg. 2 | Sec. 4.3--4.4, Sec. 5.3, `alg:hybrid_solver` | `compositeOp_localContractionData`, `exactImplicitJacobian_compositeOp`, `compositeJxT_lipschitz`, `compositeOp_oneStepJacobianAssumptions`, `compositeOp_gradientAlignmentAssumptions`, `exists_composite_asymptotic_alignment_constructive`, `composite_asymptotic_alignment_nonvacuity`, `hybridSolver_kStepFDPF_eq` |
| Time & memory complexity analysis | Sec. 4.5, Table 2 | `idForwardTime_isBigO`, `singleNRForwardTime_isBigO`, `kStepFDPFForwardTime_isBigO`, `kStepFDPFForwardTime_isLittleO_singleNRForwardTime`, `kStepFDPFForwardTime_isLittleO_idForwardTime` |

## Formalization Notes

This section logs genuine mathematical discrepancies identified in the compiled LaTeX source of
`arXiv:2604.23548v2` (`eenergy26-28-arxiv.tex`, matching `v1` in
this respect) during formal verification.

### 1. Theorem 4.1 / Appendix A Theorem A.1: Display Formula Omits Cosine Normalization

- **Location**: `eenergy26-28-arxiv.tex:720-735` (displayed inequality at lines `726-734`) and repeated verbatim in Appendix A at
  `eenergy26-28-arxiv.tex:1252-1267` (displayed inequality at lines `1258-1266`), `arXiv:2604.23548v2`.
- **Literal compiled display**: Both theorem statements precede the display with the prose
  *"the cosine similarity between the true gradient $\frac{\partial \mathcal{L}}{\partial \bm{\phi}}$
  and its approximation gradient $\widehat{\frac{\partial \mathcal{L}}{\partial \bm{\phi}}}$
  satisfies:"*, and then display
  $$
  \left\langle \frac{\partial \mathcal{L}}{\partial \bm{\phi}},
  \widehat{\frac{\partial \mathcal{L}}{\partial \bm{\phi}}} \right\rangle
  \ge \frac{1 - \varepsilon_k}{1 + \varepsilon_k} > 0,
  $$
  which literally writes the unnormalized inner product rather than the cosine similarity
  $\cos\left(\frac{\partial \mathcal{L}}{\partial \bm{\phi}},
  \widehat{\frac{\partial \mathcal{L}}{\partial \bm{\phi}}}\right)
  = \frac{\langle \bm{g}^\star, \widehat{\bm{g}}^{k+1} \rangle}
  {\|\bm{g}^\star\| \|\widehat{\bm{g}}^{k+1}\|}$.
- **Why the literal unnormalized display is false**: Scaling the loss or network Jacobian so
  that $\|\bm{g}^\star\| = C_{\bm{g}} < 1$ scales the unnormalized inner product quadratically
  like $C_{\bm{g}}^2$ while leaving the dimensionless ratio $\varepsilon_k$ unchanged.
  For instance, with $T(z, x) = \frac{1}{4} z + \frac{1}{2} x$ on $\mathbb{R}$,
  $\rho = \frac{1}{4}$, $L_T = \frac{1}{2}$, $L_J = 0$, $C_{\bm{z}} = 1$, $C_{\bm{g}} = \frac{1}{4}$,
  $\sigma_{\bm{A}} = \frac{3}{8}$, and $z^0 = z^\star = 0$, all hypotheses of Lemmas 4.1--4.2
  and Assumptions 4.1--4.4 hold with $\varepsilon_0 = \frac{1}{4} < 1$, yet
  $\langle \bm{g}^\star, \widehat{\bm{g}}^1 \rangle = \frac{3}{64} < \frac{3}{5}
  = \frac{1 - \varepsilon_0}{1 + \varepsilon_0}$.
- **Formal counterexample**: `Papers.arxiv_2604_23548.unnormalized_inner_product_display_counterexample`
  in `Papers/arxiv_2604_23548/GradientAlignment.lean` (proved under standard Lean axioms).
- **Resolution**: As confirmed by the theorem prose (`eenergy26-28-arxiv.tex:725, 1257`),
  Remark 4.1 (`eenergy26-28-arxiv.tex:741-755`), and the Appendix A proof itself
  (`eenergy26-28-arxiv.tex:1378-1399`), the intended quantity is the normalized cosine
  similarity $\cos(\bm{g}^\star, \widehat{\bm{g}}^{k+1})$. The repaired statement is proved in
  full in `Papers.arxiv_2604_23548.gradient_directional_alignment`, together with strict
  positivity of the unnormalized inner product
  (`Papers.arxiv_2604_23548.inner_trueGrad_approxGrad_pos`) and Remark 4.1's asymptotic
  `liminf` lower bound (`Papers.arxiv_2604_23548.asymptotic_alignment_lower_bound`).
