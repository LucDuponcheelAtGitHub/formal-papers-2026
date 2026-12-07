# Heterogeneous Hegselmann–Krause Dynamics Need Not Converge

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2610.20783` (`arXiv:2610.20783v1`, 2026-10-14), proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axiomatizations or
conditional hypotheses.

## Source & Attribution

- **Title**: *Heterogeneous Hegselmann-Krause Dynamics Need Not Converge*
- **Author(s)**: S. Rasoul Etesami, Behrouz Touri
- **Copyright**: Copyright © 2026 S. Rasoul Etesami, Behrouz Touri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.20783 (`arXiv:2610.20783`, `arXiv:2610.20783v1`, 2026-10-14); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the complete mathematical content of Etesami and Touri
(`arXiv:2610.20783v1`) inside `namespace Papers.arxiv_2610_20783`:

1. **Scalar heterogeneous Hegselmann–Krause dynamics and exclusion of period-two cycles**:
   For arbitrary agent count $n \in \mathbb{N}$ and positive confidence-radius profile
   $\rho : \mathrm{Fin}\, n \to \mathbb{R}$ ($\rho_i > 0$), each agent synchronously updates its
   opinion to the arithmetic mean over its closed confidence neighborhood
   $N_i(x) = \{j : |x_j - x_i| \le \rho_i\}$. We prove negation and reflection-permutation
   equivariance and establish Theorem 1: every period-two point of the heterogeneous update map is
   a fixed point (`isFixedPt_of_isPeriodicPt_hkStep_two`, `minimalPeriod_hkStep_ne_two`,
   `no_nonconstant_period_two_orbit`).
2. **Reduced two-dimensional dynamics and parametric ten-step itinerary**:
   We formalize the unique rational solution $z^* = 34576 / 248589$ to
   $z^* = 2161 / 15552 + z^* / 1024$, the working region
   $I_b \times I_g = [1/4, 2/5] \times [1/250, 7/50]$, the parameter interval
   $I = [139/1000, 7/50]$ with $z^* \in \mathrm{int}(I)$, the binary threshold indicators $(v, u)$,
   the piecewise-affine reduced map `reducedStep`, every row and strict switch inequality of Table 2
   uniformly over $z \in I$, and minimal period $10$ of `(2 / 5, zStar)` under `reducedStep`.
3. **Six-agent counterexample of fundamental period ten**:
   For $n = 6$, $\rho = (1/1000, 1/4, 59/100, 59/100, 1/4, 1/1000)$, and initial opinion profile
   $x(0) = (0, z^*, 2/5, 3/5, 1 - z^*, 1)$, we prove exact one-step reduction `hkStep_symConfig`
   across $I_b \times I_g$, formalize the initial confidence intervals and observation neighborhoods
   of Figure 1 and the two-period trajectory properties of Figure 2, and establish Theorem 2: the
   trajectory is periodic with fundamental period $10$ (`minimalPeriod_counterexample_eq_ten`) and
   does not converge (`not_hkConverges_counterexample`, `not_forall_hkConverges`).

## Module Guide & Source Correspondence

- `Papers/arxiv_2610_20783.lean`: top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2610_20783/Model.lean`: Section 2 model, equivariance lemmas,
  convergence interface, Theorem 1, and benchmark examples.
- `Papers/arxiv_2610_20783/ReducedOrbit.lean`: fixed-point equation, working
  and parameter intervals, indicator gates and reduced map, Table 2 parametric itinerary, and
  reduced minimal period $10$.
- `Papers/arxiv_2610_20783/Counterexample.lean`: Table 1 configuration,
  Figure 1 initial confidence intervals and neighborhoods, semiconjugacy
  `hkStep_symConfig`, Theorem 2, and Figure 2 trajectory properties.
