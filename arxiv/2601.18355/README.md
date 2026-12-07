# Formalization of `arXiv:2601.18355v3` — On Fractional Semilinear Wave Equations in Non-Cylindrical Domains

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Bonafini, V. P. C. Le, and R. Molinarolo, *On fractional semilinear
wave equations in non-cylindrical domains*, `arXiv:2601.18355v3` (DOI
`10.1016/j.jmaa.2026.130729`), proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

## Source & Attribution

- **Title**: *On fractional semilinear wave equations in non-cylindrical domains*
- **Author(s)**: Mauro Bonafini, Van Phu Cuong Le, Riccardo Molinarolo
- **Copyright**: Copyright © 2026 Mauro Bonafini, Van Phu Cuong Le, Riccardo Molinarolo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.18355 (`arXiv:2601.18355v3`); DOI: https://doi.org/10.1016/j.jmaa.2026.130729; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

This formalization covers all definitions, remarks, and theorems in
`Revision_BoLeMo.tex` (`arXiv:2601.18355v3`) under standard Lean
axioms:

- **Main non-cylindrical existence and energy inequality (Theorem 5, both proofs)**:
  - **Proof 1 — Time discretization (`§4`)**:
    `TimeDiscretization.exists_nonCylWeakSolution_timeDiscretization`.
  - **Proof 2 — Penalty method (`§5`)**: `PenaltyMethod.exists_nonCylWeakSolution_penalty` (and
    `PenaltyMethod.exists_nonCylWeakSolution_penalty_of_nonneg` without requiring `W(0) = 0`).
  - **Consolidated statement (`§3`)**: `MainResult.exists_nonCylWeakSolution` (using bounded
    Lipschitz slice regularity `MeasureTheory.IsBoundedLipschitzDomain` and space-time Lipschitz
    domain regularity `Set.IsLipschitzDomainWith`), plus the Remark 2 shifted-energy form
    `MainResult.exists_nonCylWeakSolution_shifted_energy`.
- **Cylindrical existence and energy inequality (Appendix A Theorem 9)**:
  `CylindricalWave.exists_cylWeakSolutionOn` and `CylindricalWave.exists_cylWeakSolution` on
  `[a, b] × Ω` and `[0, T] × Ω`, proving `u ∈ C([a, b]; L²(Ω)) ∩ C^0_{\mathrm{sc}}([a, b]; H̃^s(Ω))`,
  `u' ∈ C([a, b]; H^{-s}(Ω)) ∩ C^0_{\mathrm{sc}}([a, b]; L²(Ω))`, `u'' ∈ L^∞(a, b; H^{-s}(Ω))`,
  and the pointwise cylindrical energy inequality.
- **Sharp normalization and generalizations**:
  - As detailed in `## Formalization Notes` below, the unshifted moving-domain energy inequality
    requires the Remark 2 normalization `W(0) = 0` or shifting `W` by `-W(0)`
    (`Papers.arxiv_2601_18355.errata_counterexample_unshifted_energy` disproves the unshifted
    energy inequality for `W ≡ 1` on `Ω(t) = B(0, 1 + t)`).
  - Neither Proof 1 nor Proof 2 requires `supp f ⊆ 𝒪` or Lipschitz boundary regularity of `Ω_t`
    and `𝒪` (openness of `Ω_t` and `𝒪` plus boundedness of `Ω_T` suffice in
    `exists_nonCylWeakSolution_timeDiscretization` and `exists_nonCylWeakSolution_penalty`), and
    Proof 2 only requires `(Ω T).Nonempty`.
  - Intended-domain non-vacuity is verified on the strictly expanding frustum `Ω(t) = B(0, 1 + t)`
    with quadratic potential and nonzero smooth compactly supported initial/forcing data
    (`FrustumErrata.exists_joint_nonvacuity_expandingFrustum`,
    `MainResult.exists_joint_nonvacuity_expandingFrustum_solution`, and parameter-free `d = 2`,
    `m = 2`, `s = 1 / 2` specializations).

## Formalization Notes

### Unshifted Potential Energy Inequality When `W(0) > 0`

In Section 3 of `Revision_BoLeMo.tex` (`arXiv:2601.18355v3`), the standing hypothesis on the
potential requires only that $W \in C^1(\mathbb{R}^m)$ is non-negative with Lipschitz continuous
gradient. Remark 2 notes that because the weak formulation in Definition 3 depends only on
$\nabla W$, one may replace $W$ by $W - W(0)$ and "without loss of generality, we can always assume
$W(0) = 0$."

However, Definition 4 and Theorem 5 state the non-cylindrical energy inequality using the
**unshifted** potential $W$, and Step 1 of the time-discretization proof in Section 4 explicitly uses
$\|W(0)\|_{L^1(\Omega_t \setminus \Omega_{t^n_{k-1}})} = 0$ (while Section 5, Step 1, includes an
extra $\|W(0)\|_{L^1(\Omega_T \setminus \Omega_0)}$ term whenever $W(0) \neq 0$ and $u_0 = 0$
outside $\Omega_0$).

When $W(0) > 0$ on a strictly expanding family ($|\Omega_T| > |\Omega_0|$), the unshifted energy
inequality of Theorem 5 fails even though a weak solution still exists:

- **Standing assumptions**: For $1 \le d, m$, $s > 0$, $T = 1$, strictly expanding balls
  $\Omega_t = B(0, 1 + t) \subset \mathbb{R}^d$, $W(y) \equiv 1$ (`constOnePotential`), $u_0 = 0$,
  $v_0 = 0$, and $f = 0$, all standing Section 3 hypotheses hold (domain monotonicity and
  space-time Lipschitz regularity, potential regularity, forcing regularity with
  $\operatorname{supp} f = \emptyset \subset \mathcal{O}$, and initial data regularity).
- **Formalized counterexample**: Because $\nabla W \equiv 0$, the weak PDE admits a solution
  (`Papers.arxiv_2601_18355.exists_nonCylWeakSolution_penalty_of_nonneg`), yet for every pair
  $(u, \dot{u})$ satisfying $u(t) \in \tilde{H}^s(\Omega_t)$,
  $E(u(1)) \ge \int_{\Omega_1} |W(u(1, x))|\,dx = |\Omega_1| > |\Omega_0| = E_0$. This is proved
  under standard Lean axioms in `Papers.arxiv_2601_18355.not_exists_unshifted_energy_constOnePotential`,
  `Papers.arxiv_2601_18355.errata_counterexample_unshifted_energy`,
  `Papers.arxiv_2601_18355.errata_counterexample_unshifted_energy_fin_two`
  (`Papers/arxiv_2601_18355/FrustumErrata.lean`), and
  `Papers.arxiv_2601_18355.errata_summary_constOnePotential`
  (`Papers/arxiv_2601_18355/MainResult.lean`).
- **Sharp repairs proved**:
  1. Weak-solution existence (`IsNonCylWeakSolution`) holds without `W(0) = 0` under only
     `W ≥ 0` (`Papers.arxiv_2601_18355.exists_nonCylWeakSolution_penalty_of_nonneg`).
  2. The moving-domain energy inequality of Theorem 5 holds under the sharp
     Remark 2 normalization `W(0) = 0` (`Papers.arxiv_2601_18355.exists_nonCylWeakSolution`,
     `Papers.arxiv_2601_18355.exists_nonCylWeakSolution_timeDiscretization`, and
     `Papers.arxiv_2601_18355.exists_nonCylWeakSolution_penalty`).
  3. Whenever $W \in C^1(\mathbb{R}^m)$ has Lipschitz gradient and attains its minimum at $0$
     ($W(0) \le W(y)$ for all $y$, without requiring $W(0) = 0$), a weak solution for $W$ exists
     satisfying the energy inequality for the shifted potential $y \mapsto W(y) - W(0)$
     (`Papers.arxiv_2601_18355.exists_nonCylWeakSolution_shifted_energy`).
  4. On **cylindrical** domains $(0, T) \times \Omega$ (Appendix A, Theorem 9),
     $|\Omega \setminus \Omega| = 0$, so the unshifted cylindrical energy inequality holds for all
     non-negative $W \in C^1(\mathbb{R}^m)$ with Lipschitz gradient
     (`Papers.arxiv_2601_18355.exists_cylWeakSolution`).

## Module Map

All paper declarations reside inside `namespace Papers.arxiv_2601_18355` and are exported via
`Papers/arxiv_2601_18355.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2601_18355/GeometryPotential.lean` | Non-cylindrical space-time domain `𝒪`, uniform partitions, interior cylindrical exhaustion, rational-time slice union, potential bounds, and `L²` Nemytskii operator (`§3`, `Remark 2`). |
| `Papers/arxiv_2601_18355/Defs.lean` | Non-cylindrical and cylindrical test functions, weak solutions, constant-shift invariance (`Remark 2`), and wave energies (`Defs 3–4`, `Defs 7–8`). |
| `Papers/arxiv_2601_18355/FrustumErrata.lean` | Strictly expanding frustum `B(0, r₀ + α t)`, `W(0) > 0` energy counterexample, and nonzero smooth initial/forcing witnesses. |
| `Papers/arxiv_2601_18355/GalerkinODE.lean` | Dirichlet eigenbasis Galerkin–Carathéodory ODEs and finite-mode penalized energy balance (`§5` Steps 2–4). |
| `Papers/arxiv_2601_18355/WaveEstimates.lean` | Pointwise wave Grönwall inequalities and distributional `L¹` dual-Lipschitz bounds. |
| `Papers/arxiv_2601_18355/BochnerCompactness.lean` | Joint weak-star, uniform `C⁰`, and Lions–Magenes scalar-continuity compactness (`§4` Steps 2–3, `§5` Steps 5–6). |
| `Papers/arxiv_2601_18355/EnergySemicontinuity.lean` | Weak `L²` lower semicontinuity and a.e./pointwise cylindrical energy-damping inequalities (`§4` Step 5, `§5` Step 6). |
| `Papers/arxiv_2601_18355/CylindricalWave.lean` | Penalized cylindrical solver (`§5` Steps 1–6) and cylindrical weak-solution existence (`Appendix A`, Theorem 9). |
| `Papers/arxiv_2601_18355/MovingDomainLimit.lean` | `[0, 2T]` extensions, coherent velocity lifting across rational slices, and moving-domain `t_j ↘ t̄` energy upgrade. |
| `Papers/arxiv_2601_18355/TimeDiscretization.lean` | Piecewise-cylindrical time-discretization construction and Proof 1 of Theorem 5 (`§4`). |
| `Papers/arxiv_2601_18355/PenaltyMethod.lean` | Vanishing-penalty `γ_k = k + 1` limit and Proof 2 of Theorem 5 (`§5` Step 7). |
| `Papers/arxiv_2601_18355/MainResult.lean` | Consolidated Theorem 5 statement, shifted-energy corollary, counterexample summary, and non-vacuity solution witnesses. |

## Upstream Reusable Mathematical Foundations (`PaperLib`)

Paper-independent vector fractional Sobolev spaces, Dirichlet eigenbasis projections, and
scalarly continuous Bochner helpers are imported from:

- `PaperLib.Analysis.FractionalSobolev.VectorSpace`
- `PaperLib.Analysis.FractionalSobolev.DirichletEigenbasis`
- `PaperLib.Analysis.Sobolev.ScalarContinuity`

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2601_18355
```
