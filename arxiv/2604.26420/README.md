# Accelerated Backward Forward Method for Convex Optimization (`arXiv:2604.26420v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Accelerated Backward Forward Method for Convex Optimization*
- **Author(s)**: Zepeng Wang, Juan Peypouquet
- **Copyright**: Copyright © 2026 Zepeng Wang, Juan Peypouquet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26420 (`arXiv:2604.26420v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of every definition,
lemma, proposition, theorem, and remark in Zepeng Wang and Juan Peypouquet, *Accelerated Backward
Forward Method for Convex Optimization* (`arXiv:2604.26420v1`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on a real Hilbert space $H$.

The paper analyzes the accelerated backward-forward (`ABF`) algorithm for minimizing a composite
objective $F(x) = f(x) + g(x)$, where $f : H \to \mathbb{R}$ is convex (or $\mu$-strongly convex)
and $L$-smooth, and $g : H \to \mathbb{R} \cup \{+\infty\}$ is proper, lower semicontinuous,
and convex:
$$y_{k+1} = x_k - s \nabla f(x_k), \qquad
z_{k+1} = y_{k+1} + \lambda_{k+1}(y_{k+1} - y_k) + \frac{\lambda_{k+1} s}{\gamma_k}(z_k - x_k), \qquad
x_{k+1} = \mathrm{prox}_{\gamma_{k+1} g}(z_{k+1}),$$
with $s \in (0, 1/L]$ and $\gamma_{k+1} = (1 + \lambda_{k+1}) s$.

## Module Map

- [Papers/arxiv_2604_26420.lean](Papers/arxiv_2604_26420/): top-level module importing all five
  formalization components.
- [FixedPoint.lean](Papers/arxiv_2604_26420/FixedPoint.lean) (Sections 1–2): proximal step-size sequence `abfGamma`,
  relational and recursive `ABF` trajectory definitions (`IsAbfSeq`, `abfState`, `abfX`, `abfY`,
  `abfZ`), composite optimality conditions, asymptotic fixed-point characterization
  (`asymptoticFixedPoint_iff_isMinOn`), and constancy of $\nabla f$ on the solution set
  (`grad_eq_of_isMinOn`).
- [Estimates.lean](Papers/arxiv_2604_26420/Estimates.lean) (Section 3): primal-dual gap sequences `abfEta` and `abfPsi`,
  Taylor–Hendrickx–Glineur interpolation inequality (`strongConvex_smooth_descent_mul_le`,
  `strongConvex_smooth_descent_le`), coupled subgradient identities (`subgradient_iterate_eq`,
  `scaled_subgradient_iterate_eq`), one-step objective decrease (`compositeObj_succ_sub_mul_le`,
  `compositeObj_succ_sub_le`), weighted suboptimality bound
  (`compositeObj_succ_sub_add_eta_psi_le`), and the forward-iterate inner-product lower bound
  (`inner_y_succ_sub_ge`).
- [ConvexRate.lean](Papers/arxiv_2604_26420/ConvexRate.lean) (Section 4): Nesterov-type inertial sequence `abfTSeq` and
  Chambolle–Dossal rational family `chambolleDossalTSeq`, convex Lyapunov energy `abfConvexEnergy`,
  Beck–Teboulle proximal-gradient three-point inequality (`beck_teboulle_prox_bound`),
  accelerated $\mathcal{O}(1/k^2)$ convergence rate (`abf_convex_rate`,
  `abf_convex_rate_explicit`), weak subsequential minimizer property
  (`isMinOn_of_tendsto_subseq_toWeakSpace`), and summability of weighted residuals.
- [IterateConvergence.lean](Papers/arxiv_2604_26420/IterateConvergence.lean) (Section 5): boundedness of $(x_k)$,
  $(y_k)$, and $(z_k)$ (`bounded_abf_sequences`), asymptotic regularity $y_{k+1} - y_k \to 0$
  (`tendsto_y_succ_sub`), strong convergence $\nabla f(x_k) \to \nabla f(x^*)$
  (`tendsto_grad_abf`), scalar and Hilbert-space Opial-type sequence convergence lemmas
  (`tendsto_of_tendsto_add_mul_sub`, `tendsto_vector_of_tendsto_add_smul_sub`), weak convergence
  of $(x_k)$, $(y_k)$, and $(z_k)$ (`weak_convergence_abf_iterates`), and a concrete
  non-vacuity verification on $\mathbb{R}$ (`nonvacuity_abf_quadratic_real`).
- [StrongConvexRate.lean](Papers/arxiv_2604_26420/StrongConvexRate.lean) (Section 6): quadratic positivity lemma
  (`quadratic_inner_nonneg`), strongly convex Lyapunov energy `abfStrongConvexEnergy` with
  parameters $\theta = \sqrt{\mu s}$ and $\lambda_{k+1} = \frac{1 - \theta}{1 + \theta}$,
  one-step geometric contraction `abfStrongConvexEnergy_succ_le`, and accelerated linear
  convergence rate $\mathcal{O}((1 - \sqrt{\mu s})^k)$ (`abf_strongConvex_rate`,
  `abf_strongConvex_rate_step_inv_L`).
