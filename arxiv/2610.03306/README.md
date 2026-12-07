# Training-Loss Guarantees for Muon with Finite-Step Newton--Schulz Orthogonalization (`arXiv:2610.03306v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, lemmas, propositions, and finite-time
training-loss guarantee from Amartya Roy and Souvik Chakraborty, *"Training-Loss Guarantees for
Muon with Finite-Step Newton--Schulz Orthogonalization"* (`arXiv:2610.03306v1`), proved in Lean
with standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Source & Attribution

- **Title**: Training-Loss Guarantees for Muon with Finite-Step Newton--Schulz Orthogonalization
- **Authors**: Amartya Roy and Souvik Chakraborty
- **Copyright**: Copyright © 2026 Amartya Roy and Souvik Chakraborty (retained under the Creative
  Commons Attribution 4.0 International license).
- **Source**: `arXiv:2610.03306v1` (<https://arxiv.org/abs/2610.03306>); staged LaTeX source in
  `main.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original paper and this adaptation are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2610.03306.lean`
  and `Papers/arxiv-2610.03306/*.lean`) and its accompanying documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint, translating and formalizing the
  mathematical statements and proofs into Lean 4. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope & Mathematical Summary

The formalization covers all analytical results in Sections 2–4 and Appendices B–D of
`arXiv:2610.03306v1` (Appendix A compares prior guarantees; Section 5 and Appendix E report
empirical floating-point experiments on synthetic teacher-student datasets outside the
exact-arithmetic scope of the formal theory).

Consider a width-$m$ two-layer ReLU network
$$f(x; W) = \frac{1}{\sqrt{m}} \sum_{r=1}^m a_r \sigma(w_r^\top x), \qquad \sigma(z) = \max\{0, z\},$$
on $n$ unit-norm inputs $x_1, \dots, x_n \in \mathbb{R}^d$ with fixed independent output weights
$a_r \sim \mathrm{Unif}\{\pm \alpha\}$ ($\alpha > 0$) and initial first-layer columns
$w_r(0) \sim \mathcal{N}(0, I_d)$, where the limiting neural tangent kernel
$$H^\infty_{ij} = x_i^\top x_j \frac{\pi - \arccos(x_i^\top x_j)}{2\pi}$$
has smallest eigenvalue $\lambda_0 = \lambda_{\min}(H^\infty) > 0$. Starting from $B_0 = 0$,
full-batch Muon updates $G_t = G(W_{t-1})$, $B_t = \mu B_{t-1} + G_t$,
$O_t = \mathrm{NS}_K(B_t)$, and $W_t = W_{t-1} - \eta O_t$ using a $K$-step polynomial
Newton--Schulz map whose scalar singular-value composition $\Phi$ satisfies
$\kappa x \le \Phi(x) \le M$ on $[0, 1]$. Under the width threshold
$$m \ge 5 \cdot 10^{12} \left(\frac{M}{\kappa}\right)^8 \frac{n^4}{\lambda_0^4 \delta^3}
\left(n + \frac{\|y\|_2^2}{\alpha^2}\right)$$
with step size $\eta = (1 - \mu) \kappa \sqrt{\lambda_0 \varepsilon} / (8 M^2 n \alpha)$ and
budget $T = \lceil 128 M^2 n R_0 / ((1 - \mu) \kappa^2 \lambda_0 \sqrt{\varepsilon}) \rceil$,
an iterate satisfying $L(W_t) = \frac{1}{2}\|u(W_t) - y\|_2^2 \le \varepsilon$ is reached within
$t \le T$ updates with probability at least $1 - \delta$. In particular, Muon's tuned five-step
quintic polynomial $p(s) = 3.4445 - 4.7750 s + 2.0315 s^2$ satisfies the schedule bounds with
$\kappa = 2/3$ and $M = 5/4$.

## Section-to-Module Mapping

| Source location (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 2 (Model, Algorithm 1, Assumption 1) | `Defs.lean` | `netEval`, `netOutput`, `loss`, `gradMatrix`, `jacobianMatrix`, `ntkMatrix`, `hInfMatrix`, `minEigenvalue_hInfMatrix_le_half`, `nsPolyPhi`, `nsMap`, `tunedPoly`, `classicalPoly`, `muonTrajW`, `muonAlg`, `loss_muonAlg_le_of_exists_le` |
| Section 3 (Theorem 3.1, scope corollaries) | `MainTheorem.lean` | `muon_training_guarantee`, `muon_training_guarantee_ennreal`, `muon_training_guarantee_of_law`, `muonAlg_training_guarantee`, `muon_tuned_five_step_guarantee`, `muon_zero_step_guarantee`, `exists_nondegenerate_muon_training_instance` |
| Section 3.2 (Lemmas 3.2–3.3) | `MomentumDescent.lean` | `muon_momentum_alignment`, `muon_step_squared_descent`, `muon_step_linear_descent`, `muon_step_descent` |
| Section 4 (Proof of Theorem 3.1) | `MainTheorem.lean` | `muon_training_guarantee_of_goodEvent` |
| Appendix B.1 / Lemma B.1, Appendix C | `Initialization.lean` | `unifSign`, `CanonicalInitSpace`, `canonicalInitMeasure`, `prob_nonneg_inner_and_nonneg_inner_stdGaussian`, `expected_ntkMatrix_eq_sq_smul_hInfMatrix`, `prob_goodEvent_ge`, `prob_goodEvent_canonicalInitMeasure_ge` |
| Appendix B.2 / Lemma B.2 | `StabilityBall.lean` | `muon_ball_bounds` |
| Appendix B.3, B.6 / Lemma B.3, Propositions 1–2 | `NewtonSchulz.lean` | `nsMap_bounds_of_colVec_mem_span`, `tunedPoly_nsPolyPhi_bounds`, `tunedPoly_nsPolyPhi_le_and_ge`, `tunedPoly_nsPolyPhi_ge_of_mem_Icc`, `classicalPoly_nsPolyPhi_bounds`, `classicalPoly_nsPolyPhi_mem_Icc` |
| Appendix D / Proposition 3 | `NewtonSchulz.lean` | `frobInner_le_nucNorm_mul_opNorm`, `frobInner_div_opNorm_le_nucNorm`, `exists_polarFactor_optimal`, `mul_frobNorm_le_frobInner_nsMap_div_opNorm`, `mul_nucNorm_le_frobInner_nsMap_tunedPoly_div_opNorm` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system PaperLib Papers`
- `lake exe axioms --module 'Papers.arxiv_2610_03306'`
