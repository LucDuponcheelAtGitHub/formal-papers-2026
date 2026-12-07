# Tilt as a Certified Resource: Preserving Motor Wrench-Rate Authority on Articulated Multirotors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giuseppe Silano and Martin Saska, *Tilt as a Certified Resource: Preserving Motor Wrench-Rate Authority on Articulated Multirotors* (`arXiv:2609.21580v1`).

## Source & Attribution

- **Title**: *Tilt as a Certified Resource: Preserving Motor Wrench-Rate Authority on Articulated Multirotors*
- **Author(s)**: Giuseppe Silano, Martin Saska
- **Copyright**: Copyright © 2026 Giuseppe Silano, Martin Saska (retained under Creative Commons Attribution 4.0 International)
- **Source**: https://arxiv.org/abs/2609.21580 (`arXiv:2609.21580v1`); `arXiv cs.RO` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs were translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All definitions, actuator-capacity formulas, wrench-rate Jacobians, closed-form readiness gradients, leverage-score trace conservation, rotor-dropout formulas, zero-sum motor authority degeneracy, certified articulated ascent, Loewner conservatism and terminal-speed saturation collapse, admissible-tilt singularity exclusion, Unified Physical-Command Quadratic Program (UPC-QP) well-posedness and $\mathcal{O}(n)$ feasibility margin, conditional forward invariance, and worst-direction wrench-rate authority from Sections III–V and VII of `main.tex` (`arXiv:2609.21580v1`) are formalized in `Papers.arxiv_2609_21580`.
- **Empirical simulations**: The numerical trajectory integrations and empirical gust-table measurements in Section VI (`Table II`, Figures 5–6) are not simulated numerically; instead, `ArticulatedOctorotorWitness.lean` instantiates a concrete 6-DOF, 8-rotor articulated vehicle (`ArticulatedMultirotor 6 8`) jointly satisfying all structural, degeneracy, articulated-ascent, QP-feasibility, and closed-loop barrier-invariance hypotheses.

## Module Overview

| Module | Source correspondence (`main.tex`) | Summary of formalized content |
|:--- |:--- |:--- |
| `Papers.arxiv_2609_21580` (`Papers/arxiv_2609_21580.lean`) | Umbrella export | Re-exports all seven modules in `namespace Papers.arxiv_2609_21580`. |
| `Papers.arxiv_2609_21580.Defs` | Section III (`\label{sec:model}`–`\label{eq:dropout}`) | Signed-quadratic thrust map $\phi(r)=r|r|$, `ArticulatedMultirotor`, actuator dynamics, $v_i^{\mathrm{sat}}$, $\bar{a}_i$, $v_i^\star$, $\psi_i$, wrench map $A(\alpha)\phi(v)$, Jacobians $J_v, J_\alpha$, control-affine matrices $M, d$, co-metrics $D, D_{\mathrm{art}}$, ellipsoid $\mathcal{E}$, readiness $L$, barrier $h$, leverages $s_i, c_i, \sigma_i$, and dropout gap $\Delta_i$. |
| `Papers.arxiv_2609_21580.ReadinessGradients` | Section III-D | Closed-form gradients $\partial L/\partial v_i = 4\psi_i's_i$ and $\partial L/\partial \alpha_i = 8\psi_i c_i$, Fréchet derivatives of $L$ and $h$, trace identity $\sum_i \sigma_i = m$, rank-one dropout determinant and drop $\Delta_i = -\ln(1-\sigma_i)$, and uniform-operating-point specializations. |
| `Papers.arxiv_2609_21580.ArticulationResource` | Sections IV-A, IV-B | Regularity equivalences, KKT multiplier uniqueness, zero-sum constant-wrench motor degeneracy $\gamma = 0$, Moore--Penrose reduced tilt gradient $\tilde{g}$, feasibility factor $\beta$, articulated ascent bound $\gamma_{\mathrm{art}} \ge \beta \|\tilde{g}\|_1 \bar{u}$, geometric $\tilde{g}$ at $v^\star$, and bidirectionality. |
| `Papers.arxiv_2609_21580.ConservatismAndTilt` | Sections IV-C, IV-D | Loewner conservatism $D \preceq D_{\mathrm{art}}$, $L \le L_{\mathrm{art}}$, certified-set inclusion, saturation collapse $L \to -\infty$ vs. finite $L_{\mathrm{art}}$, optimality of $v^\star$, and singularity exclusion $\mathrm{rank}\,A(\alpha) = m$ with nonempty certified interior on $\mathcal{A}(\ell_{\min})$. |
| `Papers.arxiv_2609_21580.PhysicalCommandQP` | Sections V-A, V-B | Control-affine barrier derivative $\dot{h} = a_{\mathrm{CBF}}^\top u - \delta_h$, relative-degree-one regularity, UPC-QP formulation, tracking-Hessian nullity $\ge 2n-m$, strict convexity, null-space trim resolution, unique minimizer, and closed-form $\mathcal{O}(n)$ vertex evaluation of $\rho_{\mathrm{CBF}}$. |
| `Papers.arxiv_2609_21580.ConditionalInvariance` | Section V-C, Section VII | Canonical UPC-QP selection map, local Picard--Lindelöf existence and uniqueness, mechanical tilt-box invariance, exponential barrier comparison and conditional forward invariance on $[0, T]$, and worst-direction authority $\eta(v,\alpha)$ with $\ell^1$ evaluation and $\eta > 0 \leftrightarrow D \succ 0$. |
| `Papers.arxiv_2609_21580.ArticulatedOctorotorWitness` | Sections III–VI | Global $C^1$ differentiability of $\phi(r)=r|r|$, exact chain rule $\dot{w} = J_v\dot{v} + J_\alpha\dot{\alpha}$, antitone $\bar{a}_i$ on $[0,\infty)$, and a 6-DOF, 8-rotor articulated vehicle witness jointly satisfying all certificate, degeneracy, ascent, feasibility, and invariance conditions. |
