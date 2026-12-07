# Performance Analysis and Sensing-Aware Resource Allocation for Full-Duplex Massive MIMO ISCC Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical derivations, asymptotic scaling laws, and successive convex
approximation (SCA) resource-allocation framework for full-duplex (FD) massive multiple-input
multiple-output (mMIMO) integrated sensing, communication, and computation (ISCC) networks,
strictly isolated inside `namespace Papers.arxiv_2610_10598`.

## Source & Attribution

- **Title:** Performance Analysis and Sensing-Aware Resource Allocation for Full-Duplex Massive MIMO ISCC Networks
- **Authors:** Vo Phi Son, Van-Dinh Nguyen, Nhan Thanh Nguyen, Tuan-Vu Truong, and Symeon Shatzinotas (S. Chatzinotas)
- **Copyright:** Copyright © 2026 the author(s), retained under Creative Commons Attribution 4.0 International (CC BY 4.0)
- **Source:** [`https://arxiv.org/abs/2610.10598`](https://arxiv.org/abs/2610.10598) (`arXiv:2610.10598v1`, submitted 2026-10-06, updated 2026-10-09)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical license [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), full legal code [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The source work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Modifications / Adaptation Notice:** These Lean 4 modules and [`README.md`](README.md) are an AI-generated formalization adapted from the source preprint `arXiv:2610.10598v1`, translating and verifying its mathematical definitions, analytical derivations, and resource-allocation proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Exact scope:** Covers all mathematical definitions, analytical derivations, asymptotic limits, and convex SCA resource-allocation proofs in Sections II, III-A, III-B, IV-A, IV-B, IV-C, V-B, and Appendices A–E of `arXiv:2610.10598v1`, together with a fully coupled multi-antenna joint non-vacuity witness matching the geometry of Section V-A and Table I.
- **Probabilistic & modeling assumptions:** Expectation evaluations in Theorem 1 (Section III-A, Appendix A) and Lemma 1 (Section III-B.1, Appendix C) are formalized directly as Bochner-integral theorems over a measure space $(\Omega, \mu)$ under the paper's stated second-moment, isotropic-combining, zero-forcing inverse-Wishart ($1/\mathbb{E}[\|\boldsymbol{u}_k\|^2] = (N_{\mathtt{r}} - K)\xi_k$), and spatially white LoS-RSI approximation assumptions. Numerical Monte Carlo simulations and CVX interior-point solver plots in Section V-C are outside the scope of formal proof.

## Formalization Notes

### 1. Omitted Schur-Complement Cross-Coupling Terms in Eq. (28) and Theorem 2

- **Source location:** Section III-B.2 of `arXiv:2610.10598v1`, specifically Eq. (28) and Theorem 2 (Eqs. (29)–(32), with the geometric multipliers in Eqs. (31)–(32)).
- **Observation:** From the $4 \times 4$ real Fisher information matrix
  $$
  \boldsymbol{J}_{\boldsymbol{\omega}} =
  \begin{bmatrix}
    J_{\theta\theta} & J_{\theta\phi} & \boldsymbol{j}_{\theta\bar{\boldsymbol{\alpha}}} \\
    J_{\theta\phi} & J_{\phi\phi} & \boldsymbol{j}_{\phi\bar{\boldsymbol{\alpha}}} \\
    \boldsymbol{j}_{\theta\bar{\boldsymbol{\alpha}}}^{\mathtt{T}} & \boldsymbol{j}_{\phi\bar{\boldsymbol{\alpha}}}^{\mathtt{T}} & \boldsymbol{J}_{\bar{\boldsymbol{\alpha}}\bar{\boldsymbol{\alpha}}}
  \end{bmatrix}
  $$
  (Eq. (21)), the true $2 \times 2$ equivalent angular Fisher information matrix obtained via the Schur complement is
  $$
  \boldsymbol{J}_{\theta,\phi}^{\mathrm{true}} =
  \begin{bmatrix}
    J_{\theta\theta} - \boldsymbol{j}_{\theta\bar{\boldsymbol{\alpha}}}\boldsymbol{J}_{\bar{\boldsymbol{\alpha}}\bar{\boldsymbol{\alpha}}}^{-1}\boldsymbol{j}_{\theta\bar{\boldsymbol{\alpha}}}^{\mathtt{T}}
    & J_{\theta\phi} - \boldsymbol{j}_{\theta\bar{\boldsymbol{\alpha}}}\boldsymbol{J}_{\bar{\boldsymbol{\alpha}}\bar{\boldsymbol{\alpha}}}^{-1}\boldsymbol{j}_{\phi\bar{\boldsymbol{\alpha}}}^{\mathtt{T}} \\
    J_{\theta\phi} - \boldsymbol{j}_{\theta\bar{\boldsymbol{\alpha}}}\boldsymbol{J}_{\bar{\boldsymbol{\alpha}}\bar{\boldsymbol{\alpha}}}^{-1}\boldsymbol{j}_{\phi\bar{\boldsymbol{\alpha}}}^{\mathtt{T}}
    & J_{\phi\phi} - \boldsymbol{j}_{\phi\bar{\boldsymbol{\alpha}}}\boldsymbol{J}_{\bar{\boldsymbol{\alpha}}\bar{\boldsymbol{\alpha}}}^{-1}\boldsymbol{j}_{\phi\bar{\boldsymbol{\alpha}}}^{\mathtt{T}}
  \end{bmatrix}.
  $$
  In Eq. (28), the Schur-complement subtractions are omitted from the $(1,1)$ entry and the off-diagonal $(1,2)/(2,1)$ entries, leaving only the subtraction in the $(2,2)$ entry. Correspondingly, in Theorem 2 (Eqs. (31)–(32)), $\mathcal{G}_\theta(\tilde{\boldsymbol{w}})$ omits the $\theta$–$\bar{\boldsymbol{\alpha}}$ coupling term, $\mathcal{G}_\phi(\tilde{\boldsymbol{w}})$ omits the $\phi$–$\bar{\boldsymbol{\alpha}}$ coupling term, and both omit the off-diagonal cross-coupling term $\langle \tilde{\boldsymbol{c}}_{\theta\bar{\boldsymbol{\alpha}}}, \tilde{\boldsymbol{c}}_{\phi\bar{\boldsymbol{\alpha}}}\rangle / \tilde{c}_{\bar{\boldsymbol{\alpha}}\bar{\boldsymbol{\alpha}}}$.
- **Counterexample (general misaligned beamformer):** On a $2 \times 2$ transmit / $2 \times 2$ receive centered UPA at $(\theta, \phi) = (0, \pi/2)$ with $\alpha = 1$ and the unit-norm transmit beamformer `Papers.arxiv_2610_10598.counterexampleBeamformer` with entries $(1/2, i/2, 1/2, 1/2)$ (verified unit norm in `Papers.arxiv_2610_10598.sum_norm_sq_counterexampleBeamformer`), for every $L > 0$, $\rho > 0$, $I^{\mathtt{up}} + \sigma_{\mathtt{rad}}^2 > 0$, and radar pulse sequence with $\sum_l |s_{\mathtt{rad}}(l)|^2 = L$:
  - `Papers.arxiv_2610_10598.paperEquivFim2x2_ne_trueEquivFim2x2_counterexample` proves that Eq. (28) strictly differs from the true Schur complement.
  - `Papers.arxiv_2610_10598.paperGeneralCrlb_ne_trueGeneralCrlb_counterexample` proves that the $4 \times 4$ FIM is nonsingular, its $(0,0)$ and $(1,1)$ inverse entries equal the repaired CRLBs `trueGeneralCrlbTheta` and `trueGeneralCrlbPhi`, and Theorem 2 strictly underestimates both true CRLBs (multiplier $10 / (29\pi^2) < 2 / (5\pi^2)$).
- **Sharp repair and downstream impact:** [`SensingFim.lean`](Papers/arxiv_2610_10598/SensingFim.lean) defines the exact Schur complement `trueEquivFim2x2` and repaired CRLBs `trueGeneralCrlbTheta` / `trueGeneralCrlbPhi`, proving exact $4 \times 4$ block inversion (`fim4x4_mul_fim4x4Inv`, `fim4x4_inv_theta_eq_trueGeneralCrlbTheta`, `fim4x4_inv_phi_eq_trueGeneralCrlbPhi`). Whenever all angle–reflection cross terms vanish, Eq. (28) and Theorem 2 coincide identically with the true Schur complement and true CRLBs (`trueEquivFim2x2_eq_paperEquivFim2x2_of_zero_cross`). Because centered UPA orthogonality under perfect beam alignment makes all four cross terms vanish (`fimCThetaAlphaRe_aligned`, `fimCThetaAlphaIm_aligned`, `fimCPhiAlphaRe_aligned`, `fimCPhiAlphaIm_aligned` in [`SensingPerformance.lean`](Papers/arxiv_2610_10598/SensingPerformance.lean)), Remark 3 (`fim4x4_inv_aligned_eq_alignedCrlb`), Remark 4, and all Section IV resource-allocation results hold without modification.

## Module Structure

| Module | Source Sections | Mathematical Content |
| :--- | :--- | :--- |
| [`Papers.arxiv_2610_10598.SystemModel`](Papers/arxiv_2610_10598/SystemModel.lean) | Section II (Eqs. (1)–(9)) | Pilot duration, MMSE CSI variances, centered UPA steering vectors, target response matrix, aligned unit beamformer, Rician RSI channel, ZF combiner and signal decomposition, radar snapshot model, and closed-form rates/CRLBs |
| [`Papers.arxiv_2610_10598.UplinkPerformance`](Papers/arxiv_2610_10598/UplinkPerformance.lean) | Section III-A, Appendices A–B (Theorem 1, Remark 2) | Centered exponential sums and 2D UPA Dirichlet kernels, Bochner-integral isotropic target-echo and Rician RSI power evaluations, Theorem 1 UatF closed-form rates, radar-power monotonicity, $\mathcal{O}(\log_2 N_{\mathtt{r}})$ fixed-power growth, and $1/N_{\mathtt{r}}$ power-scaling saturation ceiling |
| [`Papers.arxiv_2610_10598.SensingCovariance`](Papers/arxiv_2610_10598/SensingCovariance.lean) | Section III-B.1, Appendix C (Lemma 1) | Rank-1 transmit covariance, Bochner-integral snapshot covariance expansion, NLoS Rayleigh quadratic-form expectation, exact rank-1 LoS outer-product covariance, and multi-snapshot Kronecker sensing interference-plus-noise covariance |
| [`Papers.arxiv_2610_10598.SensingFim`](Papers/arxiv_2610_10598/SensingFim.lean) | Section III-B.2 (Eqs. (19)–(32), Theorem 2) | Exact `HasDerivAt` angular steering/target-response derivatives, Slepian–Bangs $4 \times 4$ real FIM factorization, exact $2 \times 2$ Schur complement and $4 \times 4$ block inverse repair, explicit counterexample to Eq. (28)/Theorem 2, and zero-cross alignment coincidence |
| [`Papers.arxiv_2610_10598.SensingPerformance`](Papers/arxiv_2610_10598/SensingPerformance.lean) | Section III-B.2, Appendices D–E (Remarks 3–4) | Centered UPA orthogonality, receive spatial energy identities, beam-aligned FIM decoupling, end-to-end $4 \times 4$ FIM inverse equality with `alignedCrlbTheta`/`alignedCrlbPhi`, and $\mathcal{O}(1/N_{\mathtt{t}})$ / $\mathcal{O}(1/N_{\mathtt{r}}^2)$ array-scaling laws |
| [`Papers.arxiv_2610_10598.ScaSurrogates`](Papers/arxiv_2610_10598/ScaSurrogates.lean) | Section IV-A–C | Computational latency and energy model, slack-variable latency/energy reformulation, all four SCA surrogates with tightness, global bounds, and `ConcaveOn`/`ConvexOn` proofs, affine CRLB equivalence, and rotated SOC cubic epigraph reformulation |
| [`Papers.arxiv_2610_10598.ResourceAllocation`](Papers/arxiv_2610_10598/ResourceAllocation.lean) | Section IV, Section V-B (Problems (46), (50), (67), Algorithm 1) | Exact forward/converse equivalence of Problems (46) and (50), SCA subproblem (67) projection soundness and iterate self-feasibility, Algorithm 1 monotone descent and objective sequence convergence, complexity counts, half-duplex ISCC benchmark, and coupled multi-antenna joint non-vacuity witness |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2610_10598
lake exe axioms --module Papers.arxiv_2610_10598
```
