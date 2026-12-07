# Normal Form Approach to Unconditional Well-Posedness of the Periodic Stochastic KdV Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms of
unconditional global well-posedness in $C(\mathbb{R}_+; L^2_0(\mathbb{T}))$ for the periodic
stochastic Korteweg-de Vries (SKdV) equation with an additive space-time white noise regularized
by a Hilbert-Schmidt operator $\phi \in \mathrm{HS}(L^2(\mathbb{T}); L^2_0(\mathbb{T}))$, following
Damiano Greco, Tadahiro Oh, Philippe Sosoe, and Yuzhao Wang (`arXiv:2610.29935v1`).

## Formalization Notes

None. See `README.md` (`## Formalization Notes`).

## Source & Attribution

- **Original work:** Damiano Greco, Tadahiro Oh, Philippe Sosoe, and Yuzhao Wang,
  *"Normal form approach to unconditional well-posedness of the periodic stochastic
  Korteweg-de Vries equation with an additive noise"*, `arXiv:2610.29935` (`math.AP`),
  <https://arxiv.org/abs/2610.29935>.
- **Copyright & license:** Original paper copyright (c) 2026 the author(s), licensed under the
  Creative Commons Attribution 4.0 International License (CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/>; legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties of any
  kind.
- **Adapted work notice:** This AI-generated Lean 4 formalization translates and formalizes the
  definitions, multilinear and stochastic estimates, normal-form derivations, contraction
  arguments, and well-posedness theorems of `SKdVNF_arXiv.tex`.
  No endorsement by the original authors is implied. Machine-readable metadata is recorded in
  `Papers/arxiv_2610_29935/formalization.yaml`.

## Mathematical Overview

Consider the Cauchy problem for the periodic stochastic Korteweg-de Vries equation on the torus
$\mathbb{T} = \mathbb{R}/(2\pi\mathbb{Z})$ with spatial mean zero:
$$
\begin{cases}
du + (\partial_x^3 u + \partial_x(u^2))\,dt = \phi\,dW(t), \\
u|_{t=0} = u_0 \in L^2_0(\mathbb{T}),
\end{cases}
$$
where $W$ is a cylindrical Wiener process on $L^2(\mathbb{T})$ and
$\phi \in \mathrm{HS}(L^2(\mathbb{T}); L^2_0(\mathbb{T}))$ is a Hilbert-Schmidt operator. Passing to
the Airy interaction representation $v(t) = S(-t)u(t)$ with $S(t) = e^{-t\partial_x^3}$, the
quadratic nonlinearity exhibits cubic non-resonant phase modulation
$\Phi(\bar{n}) = 3 n n_1 n_2$ on the hyperplane $n = n_1 + n_2$ with $n n_1 n_2 \neq 0$.

Because deterministic Poincare-Dulac normal-form differentiation of a rough stochastic solution
$u \in C([0, T]; L^2_0(\mathbb{T}))$ encounters non-differentiable Brownian increments, the proof
carries out two iterations of a stochastic normal-form reduction via Ito's product formula on
individual Fourier modes:

1. **First and second stochastic normal-form steps (Section 3 & Section 5.1):** Splitting the
   frequency interaction into modulated low-resonance regions $|\Phi(\bar{n})| \le K$ and
   high-modulation regions $|\Phi(\bar{n})| > K$ (and similarly at the second generation for cubic
   non-resonant phases $|\Phi_1(\bar{n}_2)| > |\Phi(\bar{n}_1)|^\varepsilon$), Ito's lemma produces
   boundary operators $\mathcal{N}_0^{(1)}, \mathcal{N}_0^{(2)}$, resonant/modulated drift pieces
   $\mathcal{N}_1^{(1)}, \mathcal{N}_2^{(1)}$, non-resonant quadrilinear operators
   $\mathcal{N}_3^{(1)}, \mathcal{N}_3^{(2)}$, Ito quadratic-variation drift corrections
   $\mathcal{Q}^{(2)}, \mathcal{Q}^{(3,1)}, \mathcal{Q}^{(3,2)}$, and stochastic Hilbert-Schmidt
   diffusion integrands $\Gamma^{(2)}, \Gamma^{(3,1)}, \Gamma^{(3,2)}$ (`Lemma 5.1`,
   `stopped_skdv_implies_stochNF`).
2. **Deterministic multilinear and stochastic Hilbert-Schmidt estimates (Section 4):** Divisor and
   dyadic frequency-summation estimates (`DeterministicEstimates.lean`, `DeterministicBounds.lean`)
   yield $L^2_0(\mathbb{T})$ multilinear bounds with $K^{-1/8}$ smallness on boundary terms
   (`Lemmas 4.1-4.7`) and Burkholder-Davis-Gundy / Doob $L^2_\omega C_T L^2_x$ bounds on the
   Hilbert-Schmidt stochastic integrals (`Lemmas 4.8-4.9`).
3. **Smooth running-supremum truncation, contraction, and Galerkin passage (Section 5.2):**
   Introducing the smooth past-supremum cutoff $\Theta_R(u)(t) = \eta_R(\|u\|_{C_t L^2_x})\,u(t)$
   (`Lemma 5.3`) renders the truncated stochastic normal-form equation globally Lipschitz on short
   subintervals for $K \ge K_*(R)$, yielding existence, uniqueness, continuous dependence on data,
   and $L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$ convergence of Galerkin solutions (`Lemma 5.4`,
   `Remark 5.5`).
4. **Stopping-time identification and unconditional global well-posedness (Section 5.3 & Section 1):**
   Up to the stopping time $\tau = \inf\{t \in [0, T] : \|u(t)\|_{L^2} \ge R\}$, every adapted
   mild solution of SKdV in $C([0, T]; L^2_0(\mathbb{T}))$ satisfies the stopped normal-form
   equation and therefore coincides almost surely on $[0, \tau]$ with the unique truncated
   normal-form solution (`Lemma 5.6`). Sending $R \to \infty$ yields unconditional uniqueness and
   global existence on $[0, T]$ (`Proposition 5.2`), uniform stopped $L^2$ bounds (`Lemma 2.2`),
   and unconditional global well-posedness in $C(\mathbb{R}_+; L^2_0(\mathbb{T}))$ (`Theorem 1.2`,
   `Remark 1.3`).

## Source-to-Lean Correspondence

| Paper Item (`SKdVNF_arXiv.tex`) | Submodule(s) | Primary Lean Declarations |
|:--- |:--- |:--- |
| Sec. 1, Definition 1.1 | `NormalFormDefs.lean`, `WellPosedness.lean` | `IsUnconditionallyWellPosedLocal`, `IsUnconditionallyGloballyWellPosed`, `skdv_unconditionally_well_posed_local` |
| Sec. 1, Theorem 1.2 | `WellPosedness.lean` | `theorem_main_unconditional_gwp`, `exists_skdv_adapted_global_sol` |
| Sec. 1, Remark 1.3 | `WellPosedness.lean` | `remark_uniq_global` |
| Sec. 2.1, Periodic Sobolev spaces $H^s(\mathbb{T}), H^s_0(\mathbb{T})$ & Airy group $S(t)$ | `SobolevSpaces.lean`, `AiryGroup.lean`, `FourierBasis.lean` | `HSpace`, `HSpaceZero`, `RealHSpace`, `RealHSpaceZero`, `airyGroup`, `airyGroupReal`, `airyGroupRealZero`, `realFourierBasis`, `dirichletProjRealZero` |
| Sec. 2.2, Stochastic convolution $\Psi$, Hilbert-Schmidt truncations, and Lemma 2.1 | `TruncationAndStochConv.lean`, `StochasticConvolution.lean`, `WellPosedness.lean` | `IsStochConvInter`, `IsStochConvInterZero`, `lemma_BDG_stochConv`, `lemma_BDG_stochConvZero`, `exists_isStochConvInterZero`, `exists_global_stochConvInterZero` |
| Sec. 2.2, Galerkin regularized SKdV & Lemma 2.2 | `RegularizedSKdV.lean`, `WellPosedness.lean` | `exists_galerkin_skdv_mild_sol`, `skdvEnergyBound`, `lemma_sto2` |
| Sec. 3, Interaction mode Ito calculus & normal-form operators $\mathcal{N}_j^{(k)}, \mathcal{Q}^{(k)}, \Gamma^{(k)}$ | `ComplexIto.lean`, `InteractionModeIto.lean`, `NormalFormOperators.lean`, `NormalFormContinuity.lean`, `NoiseIntegrandBounds.lean`, `NoiseOperators.lean` | `isSKdVMildSolOn_iff_interaction_coeff`, `opN01`, `opN02`, `opN11`, `opN21`, `opN31`, `opN32`, `opQ2`, `opQ31`, `opQ32`, `nfBoundary`, `nfDrift`, `opGamma2`, `opGamma31`, `opGamma32` |
| Sec. 4.1, Lemma 4.1 | `MultilinearBounds.lean` | `lemma_N01_B2` |
| Sec. 4.1, Lemma 4.2 | `MultilinearBounds.lean` | `lemma_N02_B3` |
| Sec. 4.1, Lemma 4.3 | `MultilinearBounds.lean` | `lemma_N11K` |
| Sec. 4.1, Lemma 4.4 | `MultilinearBounds.lean` | `lemma_NR2_N21` |
| Sec. 4.1, Lemma 4.5 | `QuadrilinearAndDriftBounds.lean` | `lemma_N31_quad` |
| Sec. 4.1, Lemma 4.6 | `QuadrilinearAndDriftBounds.lean` | `lemma_Q1_Q2` |
| Sec. 4.1, Lemma 4.7 | `QuadrilinearAndDriftBounds.lean` | `lemma_Qj_Q3` |
| Sec. 4.2, Lemma 4.8 & eq. (5.6) | `StochasticEstimates.lean` | `lemma_R2_opGamma2`, `lemma_R2_opGamma2_sub`, `hilbertSchmidtNorm_opGamma2_le` |
| Sec. 4.2, Lemma 4.9 | `StochasticEstimates.lean` | `lemma_I3_opGamma31`, `lemma_I3_opGamma32`, `lemma_I3_opGamma31_sub`, `lemma_I3_opGamma32_sub` |
| Sec. 5.1, Lemma 5.1 & stopped normal-form derivation | `NormalFormSeriesIdentities.lean`, `NormalFormModeMajorants.lean`, `NormalFormTruncatedIto.lean`, `NormalFormStoppedDerivation.lean`, `NormalFormDerivation.lean` | `IsGlobalStochNFOn`, `IsStoppedStochNFOn`, `lemma_deri`, `lemma_deri_general`, `stopped_skdv_implies_stochNF` |
| Sec. 5, Proposition 5.2 | `WellPosedness.lean` | `prop_GWP_on_interval` |
| Sec. 5.2, Lemma 5.3 | `TruncationAndStochConv.lean`, `StochasticConvolution.lean`, `WellPosedness.lean` | `truncOp`, `runningSupNorm_truncOp_le`, `runningSupNorm_truncOp_sub_le`, `lemma_trun1_min`, `lemma_trun1` |
| Sec. 5.2, Truncated normal-form contraction, eq. (5.19), & Lemma 5.4 | `TruncatedNormalFormDefs.lean`, `TruncatedNormalForm.lean`, `TruncatedNormalFormStability.lean`, `TruncatedNormalFormContinuity.lean` | `IsTruncStochNFSolOn`, `exists_truncNF_sol`, `truncNF_stability_bound`, `truncNF_tendsto_data`, `truncNF_tendsto_galerkin`, `lemma_main_truncNF` |
| Sec. 5.2, Remark 5.5 | `TruncatedNormalFormUniqueness.lean` | `truncNF_unique_stopped`, `truncNF_unique_on_interval` |
| Sec. 5.3, Lemma 5.6 & unconditional uniqueness on $[0, T]$ | `Section53Identification.lean` | `lemma_id_truncated_sol`, `skdv_unconditional_unique_stopped`, `skdv_unconditional_unique_on_interval` |

## Module Architecture

| Module | Lines | Description |
|:--- | ---: |:--- |
| `Papers/arxiv_2610_29935.lean` | 113 | Root umbrella module re-exporting all 30 intra-paper submodules |
| `Papers/arxiv_2610_29935/SobolevSpaces.lean` | 774 | Complex and real Fourier-Sobolev spaces $H^s(\mathbb{T})$, $H^s_0(\mathbb{T})$ and spatial derivatives |
| `Papers/arxiv_2610_29935/AiryGroup.lean` | 508 | Unitary Airy group $S(t) = e^{-t\partial_x^3}$ and strong continuity in $H^s_0(\mathbb{T})$ |
| `Papers/arxiv_2610_29935/FourierBasis.lean` | 960 | Real trigonometric orthonormal basis, Dirichlet projections, and Hilbert-Schmidt truncations |
| `Papers/arxiv_2610_29935/NormalFormDefs.lean` | 966 | Phase functions $\Phi, \Phi_1$, mild SKdV solutions, stopping times, and well-posedness definitions |
| `Papers/arxiv_2610_29935/DeterministicEstimates.lean` | 825 | Divisor bounds and discrete frequency-convolution inequalities on $\mathbb{Z}$ |
| `Papers/arxiv_2610_29935/DeterministicBounds.lean` | 1,433 | Resonance-region dyadic summability and kernel estimates for Section 4.1 |
| `Papers/arxiv_2610_29935/TruncationAndStochConv.lean` | 533 | Smooth cutoff $\eta_R$, running-supremum truncation $\Theta_R$, and stochastic convolution predicates |
| `Papers/arxiv_2610_29935/MultilinearBounds.lean` | 1,056 | Proofs of Lemmas 4.1-4.4 (`lemma_N01_B2`, `lemma_N02_B3`, `lemma_N11K`, `lemma_NR2_N21`) |
| `Papers/arxiv_2610_29935/ComplexIto.lean` | 1,089 | Complex-valued Ito product formula and cylindrical Hilbert-Schmidt Wiener integrals |
| `Papers/arxiv_2610_29935/QuadrilinearAndDriftBounds.lean` | 1,294 | Proofs of Lemmas 4.5-4.7 (`lemma_N31_quad`, `lemma_Q1_Q2`, `lemma_Qj_Q3`) |
| `Papers/arxiv_2610_29935/StochasticConvolution.lean` | 1,401 | Construction of $\Psi$, Lemma 2.1 (`lemma_BDG_stochConvZero`), and Lemma 5.3 (`lemma_trun1`) |
| `Papers/arxiv_2610_29935/NoiseIntegrandBounds.lean` | 812 | Hilbert-Schmidt kernel summability for $\Gamma^{(2)}$, $\Gamma^{(3,1)}$, and $\Gamma^{(3,2)}$ |
| `Papers/arxiv_2610_29935/InteractionModeIto.lean` | 1,482 | Equivalence between mild SKdV solutions and Fourier interaction-mode Ito equations |
| `Papers/arxiv_2610_29935/NormalFormOperators.lean` | 1,226 | Real-space normal-form boundary and drift operators $\mathcal{N}_j^{(k)}$ and $\mathcal{Q}^{(k)}$ |
| `Papers/arxiv_2610_29935/NormalFormContinuity.lean` | 481 | Time-continuity and spatial truncation convergence of normal-form operators |
| `Papers/arxiv_2610_29935/NoiseOperators.lean` | 1,408 | Bounded Hilbert-Schmidt operators $\Gamma^{(2)}, \Gamma^{(3,1)}, \Gamma^{(3,2)}$ and Lipschitz bounds |
| `Papers/arxiv_2610_29935/StochasticEstimates.lean` | 969 | Proofs of Lemma 4.8 (`lemma_R2_opGamma2`) and Lemma 4.9 (`lemma_I3_opGamma31`, `lemma_I3_opGamma32`) |
| `Papers/arxiv_2610_29935/RegularizedSKdV.lean` | 1,342 | Galerkin ODE/SDE well-posedness and Ito $L^2$ energy bound `exists_galerkin_skdv_mild_sol` |
| `Papers/arxiv_2610_29935/NormalFormSeriesIdentities.lean` | 1,010 | Algebraic Fourier-series identities equating mode sums to $\mathcal{N}_j^{(k)}, \mathcal{Q}^{(k)}, \Gamma^{(k)}$ |
| `Papers/arxiv_2610_29935/NormalFormModeMajorants.lean` | 606 | Absolute summability majorants for two-generation Fubini and stochastic Fubini exchange |
| `Papers/arxiv_2610_29935/NormalFormTruncatedIto.lean` | 1,169 | Finite-mode two-generation Ito normal-form identity on Fourier shells |
| `Papers/arxiv_2610_29935/NormalFormStoppedDerivation.lean` | 1,487 | Passage to the infinite-mode limit up to stopping times (`stopped_skdv_implies_stochNF`) |
| `Papers/arxiv_2610_29935/NormalFormDerivation.lean` | 406 | Global normal-form equation and Lemma 5.1 (`lemma_deri`) |
| `Papers/arxiv_2610_29935/TruncatedNormalFormDefs.lean` | 645 | Adapted truncated process $\Theta_R(u)$, `IsTruncStochNFSolOn`, and threshold $K_*(R)$ |
| `Papers/arxiv_2610_29935/TruncatedNormalForm.lean` | 1,173 | Subinterval Banach contraction and global-in-$[0, T]$ existence `exists_truncNF_sol` |
| `Papers/arxiv_2610_29935/TruncatedNormalFormUniqueness.lean` | 713 | Stopped and interval pathwise uniqueness (`truncNF_unique_stopped`, Remark 5.5) |
| `Papers/arxiv_2610_29935/TruncatedNormalFormStability.lean` | 978 | Quantitative $M$-uniform $L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$ stability bound |
| `Papers/arxiv_2610_29935/TruncatedNormalFormContinuity.lean` | 695 | Continuous dependence on $(u_0, \phi)$ and Galerkin convergence (Lemma 5.4, `lemma_main_truncNF`) |
| `Papers/arxiv_2610_29935/Section53Identification.lean` | 1,125 | Stopping-time identification (Lemma 5.6, `lemma_id_truncated_sol`) and unconditional uniqueness |
| `Papers/arxiv_2610_29935/WellPosedness.lean` | 1,057 | Proposition 5.2, Lemma 2.2, Theorem 1.2 (`theorem_main_unconditional_gwp`), and Remark 1.3 |
