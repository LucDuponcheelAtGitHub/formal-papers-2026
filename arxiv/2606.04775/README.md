# Activation Steering of Video Generation Models via Reduced-Order Linear Optimal Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **Jihoon Hong, Alice Chan, Qiyue Dai, Julian
Skifstad, and Glen Chou**, *"Activation Steering of Video Generation Models via Reduced-Order
Linear Optimal Control"* (`arXiv:2606.04775v1`).

## Formalization Notes

Source: Jihoon Hong, Alice Chan, Qiyue Dai, Julian Skifstad, and Glen Chou, *"Activation Steering
of Video Generation Models via Reduced-Order Linear Optimal Control"*, `arXiv:2606.04775v1`.

### 1. Closed-Loop Neighborhood Containment in Theorem 4.1 and Corollary 4.1

- **Source location**: `arxiv.tex`, Section 4.5 (Theorem 4.1 and Eq. (23), lines 602–642;
  Corollary 4.1 and its unnumbered tracking bound, lines 645–689), restated in Appendix A
  (Theorem A.1, lines 934–1034; Corollary A.1, lines 1036–1103).
- **Note**: Prior to Theorem 4.1 (`arxiv.tex`, lines 602–611), the quadratic
  Taylor remainder bound
  $$\|r_s(\delta z_s, \delta u_s)\|_2 \le \frac{L_s}{2} \left\|\begin{bmatrix} \delta z_s \\ \delta u_s \end{bmatrix}\right\|_2^2$$
  is assumed to hold in a neighborhood of the nominal trajectory $\{(\bar{z}_s, \bar{u}_s)\}$
  (as holds for smooth nonlinear maps whose Fréchet derivative is locally Lipschitz near the
  nominal trajectory, such as $\tanh$/attention DiT blocks without a global quadratic bound). The
  statements of Theorem 4.1 and Corollary 4.1 do not include a hypothesis ensuring that the
  realized closed-loop state-control perturbations $(\delta z_i, -K_i \delta z_i)$ for
  $1 \le i \le s - 1$ remain within that neighborhood (or smallness conditions on $\|\delta z_1\|_2$
  and $\xi_i$ implying neighborhood invariance), whereas step L1011–1030 of the proof in Appendix A
  applies the local quadratic remainder bound at every realized iterate $(\delta z_i, -K_i \delta z_i)$.
  In addition, the paper uses 1-based trajectory indexing ($s \ge 1$, starting from $\delta z_1$
  with transition matrix $\widehat\Phi_{s,1}$ and sum $\sum_{i=1}^{s-1}$), which is guarded
  explicitly by `1 ≤ s` in the Lean theorem statements (at $s = 0$, the transition $\widehat\Phi_{0,1}
  = I$ would otherwise compare $\|\delta z_0\|_2 \le \|\delta z_1\|_2$).
- **Genuine-carrier counterexample**: `Papers.arxiv_2606_04775.exists_neighborhood_exit_counterexample`
  (`Papers/arxiv_2606_04775/TrackingExamples.lean`) constructs a smooth raw dynamical system on
  $\mathbb{R}^2$ ($f_s(x, u) = (x_0^3 + x_1^2, 0)^\top$) projected via the row-orthonormal matrix
  $P_s = [1\;\;0] \in \mathbb{R}^{1 \times 2}$ onto $\mathbb{R}^1$ with control space
  $\mathbb{R}^1$, unit feature vector $v_s^x = (1, 0)^\top$ ($\gamma_s = 1 > 0$), nominal
  trajectory $(\bar{z}_s, \bar{u}_s) = (0, 0)$ calibrated to $\beta_s^{x,\star} = \bar{\eta}_s = 0$,
  exact Jacobians $\tilde{A}_s = \tilde{B}_s = 0$, and genuine LTV LQR Riccati feedback gains
  $K_s = 0$ ($Q_s = R_s = Q_H = I_1 \succ 0$). On the open unit ball
  $U = B(0, 1) \subset \mathbb{R}^1 \times \mathbb{R}^1$, the Fréchet derivative of $g_s(z, u) = z_0^3$
  is $6$-Lipschitz and $\|r_s(\delta z, \delta u)\|_2 \le \frac{6}{2}\|(\delta z, \delta u)\|_2^2$
  holds for every $(\delta z, \delta u) \in U$. Starting from $x_1 = (0, 2)^\top$ ($\delta z_1 = 0$),
  the bounded null-space discrepancy $\omega_1 = 4$ ($\xi_1 = 4$, $\xi_2 = 0$) drives step $i = 2$
  to $z_2 = 4$ outside $U$, so at $s = 3$ ($z_3 = 64$, $x_3 = (64, 0)^\top$) both the right-hand
  side of Eq. (23) in Theorem 4.1 and the right-hand side of the tracking bound in Corollary 4.1
  evaluate to $48$, strictly below $\|\delta z_3\|_2 = |\epsilon_3^x| = 64$.
- **Formalized repairs**: `Papers/arxiv_2606_04775/TrackingBounds.lean` establishes both natural
  formulations:
  1. *Trajectory-in-neighborhood form* (`latent_tracking_projection_loss_of_mem`,
     `raw_lfs_tracking_latent_lqr_of_mem`, `raw_lfs_tracking_latent_lqr_transpose_of_mem`):
     assuming $(\delta z_i, -K_i \delta z_i) \in U_i$ for $1 \le i < s$, matching the Appendix A
     proof step-for-step.
  2. *Inductive closed-ball invariance form* (`latent_tracking_projection_loss_of_lipschitz`,
     `raw_lfs_tracking_latent_lqr_of_lipschitz`): assuming $L_i$-Lipschitz Fréchet derivatives on
     $\overline{B}(0, \rho)$ together with an explicit closed-loop smallness bound on
     $\|\delta z_1\|_2$ and $\xi_i$, proving inductively that $(\delta z_t, -K_t \delta z_t) \in
     \overline{B}(0, \rho)$ for all $1 \le t \le s$ and deducing Eq. (23) of Theorem 4.1 and the
     tracking bound of Corollary 4.1 without assuming trajectory containment a priori.

## Source & Attribution

- **Title**: *Activation Steering of Video Generation Models via Reduced-Order Linear Optimal Control*
- **Author(s)**: Jihoon Hong, Alice Chan, Qiyue Dai, Julian Skifstad, Glen Chou
- **Copyright**: Copyright © 2026 Jihoon Hong, Alice Chan, Qiyue Dai, Julian Skifstad, Glen Chou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04775 (`arXiv:2606.04775v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All Lean declarations in `Papers/arxiv_2606_04775/` live inside `namespace Papers.arxiv_2606_04775`
and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no external `megatheorem` axioms and no unproved conjecture or preprint hypotheses.

- **Formalized mathematical content**:
  - **Section 3 & Section 4.1 (`DynamicalSystem.lean`)**: Pre-LN Diffusion Transformer (`DiTBlock`)
    denoising passes, patchify/unpatchify linear equivalences, reverse diffusion rollouts,
    cumulative text-embedding control streams ($h_s = h_{s-1} + u_{s-1}^h$), token-uniform
    broadcast and selective mask operators, flattened $T(L + 1)$-step unsteered and controlled T2V
    dynamical rollouts, $C^r$/$C^\infty$ joint regularity, and multi-step steering sensitivity.
  - **Section 3, Sections 4.2–4.4 & Section 5 (`LatentReduction.lean`)**: row-orthonormal
    projection geometry ($P_s P_s^\top = I$, $\Pi_s = P_s^\top P_s$), unique orthogonal activation
    decomposition $x_s = x_s^\perp + P_s^\top z_s$, Pythagorean and $\ell^2$ operator-norm
    identities, contrastive mean/matrix captured energy bounds in $[0, 1]$, metric properties of
    normalized Frobenius Jacobian distances across prompts, Fréchet chain-rule derivation of the
    reduced-order Jacobians $\tilde{A}_s = P_{s+1} A_s P_s^\top$ and $\tilde{B}_s = P_{s+1} B_s$,
    matrix-free JVP/VJP identities, unique minimum-norm hyperplane projection for Latent Linear
    Feature Setpoint (LLFS) targets, and finite-horizon LTV LQR Riccati optimality of the online
    LA-LQR feedback law.
  - **Section 4.5 & Appendix A (`TrackingBounds.lean`, `TrackingExamples.lean`)**:
    projection-calibrated raw-versus-latent feature decomposition and setpoint bounds (Lemma 4.1 /
    Lemma A.1 and empirical calibration bounds), closed-loop latent tracking bounds under
    projection loss (Theorem 4.1 / Theorem A.1), raw LFS tracking bounds under LA-LQR (Corollary
    4.1 / Corollary A.1), exact-subspace specialization ($\gamma_s = 1$, $\eta_s(x_s) = 0$,
    $\xi_i = 0$), a compiling genuine-carrier neighborhood-exit counterexample paired with both
    trajectory-in-neighborhood and inductive closed-ball invariance formulations (see
    `## Formalization Notes`), and a joint four-to-two-dimensional nonlinear LTV LQR tracking realization.
- **Empirical boundary**: numerical safety/quality benchmark tables on Wan 2.1 and HunyuanVideo 1.5
  (T2VSafetyBench, SafeSora, VBench, CAPS), qualitative video-frame figures, randomized SVD GPU
  runtime settings, and contrastive prompt lists in Section 5 and Appendices B–G are empirical
  evaluations outside mathematical theorem scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_04775/Defs.lean` | Flattened grid indexing, row-orthonormal projectors, contrastive matrices/energies, projected dynamics, LLFS setpoints, and LA-LQR controller definitions |
| `Papers/arxiv_2606_04775/DynamicalSystem.lean` | Pre-LN DiT denoising architecture, cumulative/broadcast/masked steering, flattened $T(L+1)$ dynamical systems, smoothness, and multi-step steering witness |
| `Papers/arxiv_2606_04775/LatentReduction.lean` | Orthogonal decomposition, contrastive/Frobenius energy bounds, Fréchet chain-rule reduced Jacobians, JVP/VJP, minimum-norm LLFS projection, and LTV LQR Riccati optimality |
| `Papers/arxiv_2606_04775/TrackingBounds.lean` | Lemma 4.1 / A.1, Theorem 4.1 / A.1, Corollary 4.1 / A.1 (trajectory-in-neighborhood and inductive closed-ball invariance forms), and exact-subspace specialization |
| `Papers/arxiv_2606_04775/TrackingExamples.lean` | Genuine-carrier neighborhood-exit counterexample (`## Formalization Notes`) and joint `Fin 4 → Fin 2` nonlinear LTV LQR tracking realization |
