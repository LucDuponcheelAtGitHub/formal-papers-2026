# Formalization of `arXiv:2611.21526v1`: *Second-Order Cone Valid Inequalities for Set-Point Tracking with Energy Storage*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Umbrella module:** `Papers.«arxiv-2611.21526»` (`Papers/arxiv-2611.21526.lean`)
* **Primary source:** `main_STP_Letter.tex` (`arXiv:2611.21526v1`)

## Formalization Notes

None (`## Formalization Notes`).

## Source & Attribution

* **Title:** *Second-Order Cone Valid Inequalities for Set-Point Tracking with Energy Storage*
* **Author:** Juan M. Morales
* **Copyright:** Copyright © 2026 Juan M. Morales (retained under the Creative Commons Attribution 4.0 International license; no separate copyright notice is supplied in the source preprint).
* **Source:** [`arXiv:2611.21526`](https://arxiv.org/abs/2611.21526) (`arXiv:2611.21526v1`, submitted 2026-11-16).
* **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Disclaimer of Warranties:** The source work and this formalization are provided without warranties of any kind (see Section 5 of the CC BY 4.0 license at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv-2611.21526/` and `Papers/arxiv-2611.21526.lean`, together with this `README.md`, are an AI-generated formalization adapted from the source preprint, translating its definitions, theorems, propositions, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview & Scope

This directory formalizes the mathematical theory of *Second-Order Cone Valid Inequalities for Set-Point Tracking with Energy Storage* (`arXiv:2611.21526v1`) in Lean 4 (`v4.36.0`, `module` system), proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) and zero megatheorems.

**Formalized scope:** All mathematical definitions, formulations, theorems, propositions, and analytical observations in Section 2 (`\label{sec:Formulation}`), Section 3 (`\label{sec:hull}`), and Section 3.1 (`\label{sec:perspective}`) are formalized in full, along with the analytical optimality certificate from Section 4 (`\label{sec:case_study}`). The 20,000-instance empirical computational evaluation in Section 4 (Table 1, solved via AMPL with Gurobi and MOSEK) is an experimental solver benchmark outside the scope of this formalization.

## Module Architecture

1. [`Papers/arxiv-2611.21526/Formulation.lean`](Papers/arxiv_2611_21526/Formulation.lean) (Section 2, `\label{sec:Formulation}`):
   * Operational set `operationalSet` ($\mathcal{P}$) and natural convex relaxation `naturalRelaxationSet` (`convex_naturalRelaxationSet`), with period- and horizon-level binary mode reformulations (`compl_bounds_iff_exists_binary`, `mem_operationalSet_iff_exists_binary`).
   * Quadratic tracking objective `trackingObj`, single-period epigraph `singlePeriodEpigraph` ($\mathcal{E}_t$), multi-period epigraph feasible set `epigraphFeasibleSet`, infimal-value and minimizer equivalences (`sInf_trackingObj_eq_sInf_epigraph`, `isMinOn_trackingObj_iff_epigraph`), and simultaneous shift invariance (`trackingObj_simultaneous_shift`).
   * Concrete $T = 2$ non-vacuity and strict relaxation witnesses (`operationalSet_witness_mem`, `operationalSet_ssubset_naturalRelaxationSet_witness`).
2. [`Papers/arxiv-2611.21526/CylinderHull.lean`](Papers/arxiv_2611_21526/CylinderHull.lean) (Section 3 up to Section 3.1, `\label{sec:hull}`):
   * Decomposition of `singlePeriodEpigraph` into the convex pure-discharge and pure-charge branches (`pureDischargeBranch`, `pureChargeBranch`, `singlePeriodEpigraph_eq_union_branches`).
   * Parabolic cylinder `cylinderQuad` ($g_{\mathcal{C}}$), its simultaneous-operation penalty identity (`cylinderQuad_eq_penalty`), convexity (`convexOn_cylinderQuad`), epigraph `cylinderHullSet` ($\mathcal{K}$), and exact equivalences with `ProperCone.rotatedSecondOrderCone` and `ProperCone.secondOrderCone` (`cylinderQuad_le_iff_mem_rotatedSecondOrderCone`, `cylinderQuad_le_iff_mem_secondOrderCone`).
   * Theorem 1 (`\label{Thm:convex_hull}`): `convexHull_singlePeriodEpigraph_eq`, showing $\operatorname{conv}(\mathcal{E}) = \mathcal{K}$.
   * Multi-period SOC relaxation objective `cylinderObj` and epigraph equivalence (`sInf_cylinderObj_eq_sInf_cylinderRelaxEpigraph`, `isMinOn_cylinderObj_iff_cylinderRelaxEpigraph`, `sInf_cylinderObj_le_sInf_trackingObj`).
   * Pencil of quadrics `pencilQuad` ($g_\lambda$), Hessian matrix `pencilHessian` (`pencilHessian_posSemidef_iff`, `pencilHessian_det_eq_zero_iff`), convexity characterization (`convexOn_pencilQuad_iff`), cylinder rulings at $\lambda = \pm 2$, monotonicity, and uniqueness of $\lambda = 2$ as the convex hull generator (`pencilEpigraph_eq_convexHull_iff`).
3. [`Papers/arxiv-2611.21526/PerspectiveHull.lean`](Papers/arxiv_2611_21526/PerspectiveHull.lean) (Section 3.1, `\label{sec:perspective}`, and Section 4 analytical certificate):
   * Mode-variable set `modeSet` ($\mathcal{M}$), perspective quadratic `perspQuad` ($h$), perspective hull set `perspectiveHullSet` ($\mathcal{F}$), rotated second-order cone formulation `SatisfiesPerspSOC` (`perspQuad_le_iff_exists_perspSOC`), and Proposition 1 (`\label{prop:perspective}`): `convexHull_modeSet_eq`.
   * Domination over the parabolic cylinder (`cylinderQuad_le_perspQuad`, `perspQuad_eq_cylinderQuad_iff`).
   * Linear projection `projMode` onto $(z, p^d, p^c)$ and complete characterization of the power-limited epigraph hull `convexHull ℝ (powerLimitedEpigraph PbarD PbarC ps)` across the cylinder regime ($p^d + p^c \le \min(\overline{P}^d, \overline{P}^c)$), equal power limits ($\overline{P}^d = \overline{P}^c$), and the discharge- and charge-limit second-order cones (`dischargeConeBound`, `chargeConeBound`, `\label{eq:cone}`).
   * Section 4 optimality certificate (`optimal_of_cylinderRelax_compl`) and strict tightness and active-schedule witnesses.
