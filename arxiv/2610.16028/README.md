# Explicit Charge-Conserving and Modified Energy-Conserving PIC Methods Using the SAV Approach (`arXiv:2610.16028v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical constructions and conservation theorems in Chengyu Fan, Nicolas Crouseilles, and Jingwei Hu, *"Explicit charge-conserving and modified energy-conserving PIC methods using the SAV approach"* (`arXiv:2610.16028v1`, `math.NA`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Explicit charge-conserving and modified energy-conserving PIC methods using the SAV approach*
- **Author(s)**: Chengyu Fan, Nicolas Crouseilles, Jingwei Hu
- **Copyright**: Copyright © 2026 Chengyu Fan, Nicolas Crouseilles, Jingwei Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.16028 (`arXiv:2610.16028v1`); arXiv `math.NA` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All declarations reside inside `namespace Papers.arxiv_2610_16028` and are stated directly on canonical Mathlib carriers (`ZMod Nx`, `ZMod Nx × ZMod Ny × ZMod Nz`, `Fin Np → ℝ`, `ℝ`). All analytical and algebraic results in Sections 2 and 3 of `arXiv:2610.16028v1` are formalized unconditionally under standard Lean axioms; Section 4 (`Numerical results`, reporting Landau damping, two-stream instability, and Weibel instability plots) consists solely of numerical experiments and is outside the scope of formalization.

### Section-to-Module Correspondence

| Source Section (`arXiv:2610.16028v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2.1 — B-spline shape functions & primitives | `Papers/arxiv_2610_16028/BSpline.lean` | Uniform staggered nodes (`interfaceNode`, `cellCenterNode`), recursive cardinal B-splines (`cardinalBSpline`), normalized primitives (`cardinalBSplinePrim`), derivative/central-difference identities, partitions of unity, and $L$-periodic torus shape functions and primitives (`periodicBSpline`, `periodicBSplinePrim`). |
| Sections 2.1–2.2 (`\label{subsec: scheme VA-I}`, Proposition 2.1) | `Papers/arxiv_2610_16028/VlasovAmpere.lean` | Semi-discrete SAV-VA energy & Gauss invariance (`hasDerivAt_vaSemiDiscreteEnergy`, `hasDerivAt_vaSemiDiscreteGaussResidual`), discrete Poisson initialization (`discretePoisson_spec`), Villasenor–Buneman current (`vbCurrent`, `vaChargeDensity_sub_eq_vbCurrent_diff`), Scheme VA-I (`IsVA1Step`, `va1Step`, `va1Step_isVA1Step`), and Proposition 2.1 (`va1_modifiedEnergy_preserved`, `va1_gaussLaw_preserved`). |
| Section 2.3 (`\label{subsec: scheme VA-II}`, Proposition 2.2, Remark 2.4) | `Papers/arxiv_2610_16028/VlasovAmpereSplitting.lean` | Scaled-field $(r, g)$ reformulation (`hasDerivAt_vaScaledField_equation`), three split subsystems $\varphi_{\tau}^{[1]}, \varphi_{\tau}^{[2]}, \varphi_{\tau}^{[3]}$ (`va2Sub1`, `va2ScalingFactor`, `va2Sub2`, `va2Sub3`), five-stage Strang composition (`va2StrangStep`), Proposition 2.2 (`va2_modifiedEnergy_preserved`, `va2_gaussLaw_preserved`), and Remark 2.4 two-subsystem splitting (`remark24StrangStep`). |
| Sections 3.1–3.2 (`\label{subsec:VM-I}`, Proposition 3.1) | `Papers/arxiv_2610_16028/VlasovMaxwell.lean` | 1D2V Yee-lattice couplings, periodic curl summation-by-parts (`sum_yee_curl_sbp`), semi-discrete SAV-VM energy & Gauss invariance, closed-form predictor/midpoint velocity updates (`vm1Predictor_spec`, `vm1NextV_spec`), equivalence with the positive definite periodic tridiagonal field system (`vm1_field_iff_tridiagonal`, `vm1TridiagOp_injective`), and Proposition 3.1 (`vm1_modifiedEnergy_preserved`, `vm1_gaussLaw_preserved`). |
| Section 3.3 (`\label{subsec:VM-II}`, Proposition 3.2, Remark 3.3) | `Papers/arxiv_2610_16028/VlasovMaxwellSplitting.lean` | Four split subsystems $\varphi_{\tau}^{[1]}, \varphi_{\tau}^{[2]}, \varphi_{\tau}^{[3]}, \varphi_{\tau}^{[4]}$ (`vm2Sub1`–`vm2Sub4`), periodic tridiagonal $G_y$ equivalence (`vm2Sub4_field_iff_tridiagonal`), quadratic SAV identity (`vm2Sub4_quadratic_sav_identity`), Cayley magnetic rotation (`vm2Sub4_cayley_spec`), seven-stage Strang step (`vm2StrangStep`), Proposition 3.2 (`vm2_modifiedEnergy_preserved`, `vm2_gaussLaw_preserved`), and Remark 3.3 3D3V Yee-lattice identities (`yee3D_div_curl_zero`, `esirkepov3D_gaussLaw_step`, `hasDerivAt_vm3DSemiDiscreteEnergy`). |
