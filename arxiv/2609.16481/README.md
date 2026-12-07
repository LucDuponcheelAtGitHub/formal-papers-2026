# Finite Inverse Nodal Problems for Singular Weighted Sturm--Liouville Equations (`arXiv:2609.16481v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse nodal problems for singular weighted Sturm--Liouville equations: variational selection and spectral matching*, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2609_16481`.

## Source & Attribution

- **Title**: *Finite inverse nodal problems for singular weighted Sturm--Liouville equations: variational selection and spectral matching*
- **Author(s)**: Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia
- **Copyright**: Copyright © 2026 Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.16481 (`arXiv:2609.16481v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiom profile**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.
- **Canonical mathematical carriers**: Built directly on Mathlib's `Lp` spaces and Fréchet/manifold calculus (`ContDiff`, `IsManifold`, `Manifold.IsSmoothEmbedding`), TauCeti's Sobolev spaces (`W1p`, `W1p0`, `HasWeakLineDerivOn`), Rellich–Kondrachov compactness, weak sequential compactness, Lax–Milgram, compact resolvent, Fredholm alternative, and implicit function theorem, together with PaperLib's `CompactCoercive`, `Sturm`, `Caratheodory`, and `DirectMethod`.
- **Hilbert-regime $C^2$ assumption (Assumption 6.5)**: Both the conditional theorems taking `BenchmarkC2Hypothesis` explicitly (`thm_near_global_unique`, `thm_near_matching_unique`) and the unconditional Hilbert-regime results proving $C^2$ nodal regularity directly on $L^2_w(0, R)$ for $p = 2$, $n \in \{2, 3\}$ (`contDiffAt_two_nodalRadius_two_L2`, `benchmarkC2Hypothesis_holds`, `thm_near_global_unique_unconditional`, `thm_near_matching_unique_unconditional`, as well as `prop_C2_sufficient` on $L^\infty$) are formalized under standard Lean axioms.
- **Compiled source coverage**: Matches the compiled body of `radial_inverse_nodal260916.tex` (`arXiv:2609.16481v2`, Sections 1–7), covering all 35 theorem-like statements faithfully under standard Lean axioms.

## Section-to-Module Map

| Source section | Mathematical content | Modules & main declarations |
|:--- |:--- |:--- |
| Section 1 | Polar radial correspondence, full-$H^1_0(B_R)$ radial invariance & PDE equivalence, and top-level main theorems | `RadialSpaces`, `RadialSobolev`, `BallRadialInvariance`, `MainTheorems` (`radialProj`, `radial_invariance_ball`, `isWeakRadialEigenSol_iff_forall_w1p0`, `thm_PDE_formulation`, `thm_constraint_geometry_main`, `thm_variational_selection_main`, `thm_benchmark_matching_main`, `witness_hilbert_ball_3d`, `witness_banach_2d`, `witness_nonconst_w11_selection`) |
| Section 2 | KLMN theorem, radial Sobolev & form bounds, self-adjoint operator `radialSLOp`, Sturm nodal oscillation, weak sequential continuity, $C^1$ nodal regularity, nodal kernel & derivative | `KLMN`, `RadialSobolev`, `RadialH10Deriv`, `SubintervalSpaces`, `AnnulusSpaces`, `RadialEigenRegularity`, `NodalEigenOps`, `SubintervalGroundState`, `SubintervalGluing`, `SubintervalWeakCont`, `SubintervalMonotonicity`, `SubintervalEndpointCont`, `RadialOscillation`, `RadialOperator`, `RadialWeakCont`, `NodalCalculus` (`lem_form_bounded`, `radialFormClosedForm`, `radialSLOp`, `prop_radial_oscillation`, `thm_spectral`, `cor_translation_diff`, `fderiv_nodalRadius_eq_integral_nodalGradLp`) |
| Section 3 | Piecewise-constant realization of $\Omega_m$, linear independence of differentials, Banach $C^1$ submanifolds, global & local non-uniqueness | `BanachSubmanifold`, `BanachLagrange`, `ConstraintGeometry` (`thm_nonempty_full`, `thm_nonempty_single`, `linearIndependent_fderiv_nodalRadius`, `exists_isManifold_fullNodalLevelSet`, `exists_isManifold_singleNodalLevelSet`, `thm_global_nonunique`, `thm_local_nonunique`, `cor_single_local_nonunique`) |
| Section 4 | Weak compactness existence of minimizers, full-vector Euler–Lagrange ODEs, opposing-sign single-node critical system, $L^{2p^\dagger}_w$ norm identity | `LpCalculus`, `VariationalSelection` (`exists_minimizer_fullNodalLevelSet`, `exists_minimizer_singleNodalLevelSet`, `thm_EL_full`, `thm_single_critical`, `cor_norm_identity`) |
| Section 5 | $W^{1,1}_{\mathrm{loc}}$ radial energy identity and strict energy dissipation for constant targets | `RadialEnergy` (`IsRadialCriticalSolOn.integral_energy_balance`, `IsRadialCriticalSolOn.strictAntiOn_radialEnergy`) |
| Section 6 | Zero-distance alternative, general-$p$ first-order asymptotics, $C^2$ regularity in $L^\infty$ and $L^2_w$ ($n \in \{2,3\}$), near-benchmark uniqueness & quadratic expansion | `NodalC2`, `BenchmarkRigidity` (`thm_benchmark`, `thm_banach_first_order`, `prop_C2_sufficient`, `BenchmarkC2Hypothesis`, `benchmarkC2Hypothesis_holds`, `thm_near_global_unique`, `thm_near_global_unique_unconditional`) |
| Section 7 | One-sided extremals, multi-node & single-node spectral matching reductions, near-benchmark matching uniqueness, second-order matching criteria | `SpectralMatching`, `BenchmarkRigidity` (`lem_one_sided_extremals`, `sInf_norm_sub_sq_nodalVec_eq_iInf_sum`, `nodalRadius_two_eq_iff_principalEigs_eq`, `sInf_norm_sub_sq_nodalRadius_two_eq`, `thm_near_matching_unique`, `thm_near_matching_unique_unconditional`, `cor_matching_criterion_unique`, `cor_matching_criterion_multiplicity`, `cor_strict_matching_unique`, `cor_strict_matching_multiplicity`) |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2609_16481
lake exe axioms --module Papers.arxiv_2609_16481
```
