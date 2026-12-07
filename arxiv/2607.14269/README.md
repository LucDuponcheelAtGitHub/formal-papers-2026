# Blow-up Parameter Landscapes for Polynomial Dynamical Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Blow-up Parameter Landscapes for Polynomial Dynamical Systems*
- **Author(s)**: Emil Graf, Ioannis G. Kevrekidis, Alex Townsend
- **Copyright**: Copyright © 2026 Emil Graf, Ioannis G. Kevrekidis, Alex Townsend (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14269 (`arXiv:2607.14269v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical framework, propositions, structural stability theorems,
worked discriminant examples, and dynamical systems applications of Graf, Kevrekidis, and Townsend,
*Blow-up Parameter Landscapes for Polynomial Dynamical Systems* (`arXiv:2607.14269v1`), including
both the main text and the Supplementary Material compiled from
`BlowupLandscapesarxiv.tex`.

The state space is modeled canonically on `EuclideanSpace ℝ (Fin d)` and parameterized polynomial
vector fields on `MvPolynomial (Fin d) ℝ` and `MvPolynomial (Fin d ⊕ Fin m) ℝ`. Paper-independent
Poincaré hemisphere compactification infrastructure (chart identities, smoothness, Euler
homogeneous block decomposition, time rescaling, and the general Elias–Gingold criterion on real
inner product spaces) is factored into `PaperLib.Analysis.ODE.PoincareCompactification`.

Numerical visualizations, Macaulay2 elimination runs, homotopy continuation / routing-function
decompositions, and marching-squares grids in the paper's figures are computational experiments;
every mathematical definition, proposition, structural stability claim, worked example, and
symbolic/analytic property of the systems appearing in Sections 1–6 and the Supplementary Material
is proved formally here.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2607_14269` and are exported through the
umbrella module [`Papers/arxiv_2607_14269.lean`](Papers/arxiv_2607_14269/).

| Module | Paper Section / Labels | Main Formalized Results |
|---|---|---|
| `PaperLib.Analysis.ODE.PoincareCompactification` | §2.1–2.2 (`eq:ftilde`, `eq:zsys`, `eq:taudef`, `eq:tausys`, `eq:ytausys`), Supp. §S2 | General Poincaré hemisphere chart (`ODE.poincareFactor`, `ODE.poincareRad`, `ODE.poincareDir`, `ODE.poincareInv`, `ODE.sphereProject`), Euler radial eigenvector and tangent-space invariance, time rescaling, and general Elias–Gingold convergence |
| `Basic.lean` | §1–3, Supp. §S1–S3 | `PolyField`, `ParamPolyField`, `rescaledField`, `tangentialField`, `infTangentialField`, `radialEigenvalue`, `compactifiedField`, `IsEquilibriumAtInf`, `IsHyperbolicAtInf`, all five discriminant loci (`algDiscriminant`, `radDiscriminant`, `stabDiscriminant`, `degDiscriminant`, `posDiscriminant`) with inclusion theorems, `HasFiniteTimeBlowup`, `SystemHasBlowup`, `HasGrowUp`, `SystemHasPositiveOrthantBlowup`, and `tmaxIntegral` |
| `BlowupDirection.lean` | §2.2, Supp. §S2 (`prop:infconv`, Elias–Gingold Prop. 2.5) | Compactified time reparametrization (`exists_compactified_reparam_Ico`, `exists_compactified_reparam_Ici`) and `isEquilibriumAtInf_of_directional_blowup`, `isEquilibriumAtInf_of_directional_blowup_Ioo`, `isEquilibriumAtInf_of_directional_growup` |
| `TmaxCriterion.lean` | §2.2 (`eq:tmax`), §3 (`prop:decomp`, $n = 1$), Supp. §S2, §S3.6 | Exact $t_{\max}$ criterion (`hasFiniteTimeBlowup_iff_tmaxIntegral_lt_top`) and linear non-blow-up (`no_blowup_of_polyFieldDeg_le_one`, `no_blowup_of_polyFieldDeg_eq_one`) |
| `PlanarFrame.lean` | Supp. §S3.6 ($d = 1$ and $d = 2$ frame) | One-dimensional non-escape (`dim_one_no_compactified_escape`) and 2D moving frame (`rot90`, `toComplex`) |
| `PlanarRejection.lean` | Supp. §S3.6 ($d = 2$ saddle-corner transit) | Hyperbolic equilibrium rejection when $\mu_\perp > 0$ (`not_mapClusterPt_of_isHyperbolicAtInf_pos`) |
| `PlanarNoBlowup.lean` | §3 (`prop:decomp`, $d \le 2$), Supp. §S3.6 | Non-blow-up in $d \le 2$ (`no_blowup_of_dim_le_two`, `no_positive_orthant_blowup_of_dim_le_two`) |
| `BlowupExistence.lean` | §3 (`prop:decomp`, $n > 1$, positive orthant), Supp. §S3.6 | Stable-manifold existence (`exists_compactified_stable_blowup_of_isHyperbolicAtInf_neg`, `systemHasBlowup_of_isHyperbolicAtInf_neg`, `systemHasPositiveOrthantBlowup_of_isHyperbolicAtInf_neg`) and unified `prop_decomp` and `prop_decomp_positive_orthant` |
| `DiscriminantPersistence.lean` | §3, Supp. §S3.6 | Closedness of all five discriminants (`isClosed_*Discriminant`), implicit-function branch persistence (`exists_smooth_eqAtInf_branch_of_not_mem_algDiscriminant`), constant equilibrium count (`ncard_equilibriaAtInf_eq_of_isPreconnected`), and constancy of directional, general ($d \le 2$), and positive-orthant ($d \le 2$) blow-up on connected components (`systemHasDirectionalBlowup_iff_of_isPreconnected`, `systemHasBlowup_iff_of_isPreconnected`, `systemHasPositiveOrthantBlowup_iff_of_isPreconnected`) |
| `AlgebraicExample.lean` | Supp. §S3.1 (`ex:alg`) | `exAlgField`, exact equilibrium counts (2 for $\lambda < -1/4$, 4 for $\lambda = -1/4$, 6 for $\lambda > -1/4$), and `algDiscriminant_exAlgField` ($X_A = \{-1/4\}$) |
| `Examples.lean` | Supp. §S3.2 (`ex:rad`), §S3.3 (`ex:stab`) | `exRadField` ($X_R = \{0\}$, $X_P = \emptyset$, full and positive-orthant blow-up classification), `exStabField` ($X_A = \emptyset$, $X_S = \{1\}$, eigenvalues $-2, \lambda - 1 \pm i$, grow-up, no blow-up), and counterexamples `erratum_stab_coeff_not_necessary` / `erratum_stab_coeff_not_sufficient` |
| `DegPosExamples.lean` | Supp. §S3.4 (`ex:deg`), §S3.5 (`ex:pos`) | `exDegField` ($X_D = \{0\}$, blow-up classification) and `exPosField` ($X_P = \{0, -1\}$) |
| `LotkaVolterraApps.lean` | §4.1 (`fig:kolmogorov` (a)–(f)), §4.2 (`fig:2dquad2`, `fig:gen3d`) | General gLV leading-term invariance (`discriminants_eq_of_homogTerm_eq`) and positive-orthant invariance (`positiveOrthant_invariant_of_glvField`); all six gLV families (`mayLeonardField`, `tumorHostField`, `venturelliField`, `foodChainField`, `steinField`, `vanoField`) with exact blow-up characterizations/witnesses; all four 2D and four 3D generic quadratic slices (`genQuad2DA`–`D`, `genQuad3DA`–`D`) with concrete discriminant, blow-up, and non-directional-blow-up theorems |
| `SpiralBlowup.lean` | §5 (`fig:spiral-grid` (a)–(d)) | `circlePoint`, `spiralSpeed` $S(\theta)$, `spiralFloquetIntegral` $\Lambda$, `HasSpiralBlowup`, `exists_spiralBlowup_of_spiralFloquetIntegral_neg`, `not_systemHasBlowup_of_spiralFloquetIntegral_pos`, homogeneous equivalence `spiralFloquetIntegral_neg_iff_of_isHomog`, degree-5 non-homogeneous $\Lambda = 0$ counterexample (`spiralZeroFloquetCounterexample`), and all four cubic slices (`spiralCubicFieldA`–`D`) with proved $\Lambda < 0$ / $\Lambda > 0$ witnesses for panel (a) |
| `QuasiHomogAndBursting.lean` | §4.3 (`fig:KK` (a)–(d)), §6 (`eq:knobloch`, `fig:knobloch` (a)–(d)) | `keyfitzKranzerField`, degeneracy of standard Poincaré compactification (`keyfitzKranzerParam_mem_discriminants`), Matsue weighted Poincaré compactification (`weightedPoincareFactor`, `weightedPoincare_sphere_eq`, `hasDerivWithinAt_weightedPoincare_of_isSolutionOn`), all four slices (`kkSliceA`–`D`) with blow-up and non-blow-up regions for slice (a); Moehlis–Knobloch `moehlisKnoblochField`, cone invariance (`knoblochCone_invariant`), sustained vs. bursting classification (`IsSustainedBlowupEqAtInf`, `IsBurstingEqAtInf`), and full panel (a)–(d) analysis (`knobloch_panelA_landscape`, `knobloch_panels_bcd`) |

## Formalization Notes

Two minor mathematical imprecisions in the compiled text of `arXiv:2607.14269v1` were identified
during formalization, verified via explicit counterexamples under standard Lean axioms, and
sharpened to match the intended dynamical-systems results:

1. **Characterization of the stability discriminant $X_S$ via characteristic polynomial coefficients
   (`BlowupLandscapesarxiv.tex:733–736`, `arXiv:2607.14269v1`)**: The prose in Section 3
   (`BlowupLandscapesarxiv.tex:262`) and Supplementary Material Section S3.3
   (`BlowupLandscapesarxiv.tex:732`) defines $X_S$ as the set of parameters admitting an
   equilibrium at infinity where $J_{\mathbf{z}} \tilde{g}(\mathbf{z}, \lambda)$ has a purely
   imaginary (zero-real-part) eigenvalue, which is detected by Routh–Hurwitz determinants. Lines
   733–736 instead write $X_S$ as the projection of the union of the vanishing sets of the
   individual characteristic-polynomial coefficients $c_i(\mathbf{z}, \lambda) = 0$. Using the
   paper's own `ex:stab` system (`exStabField`), we prove that vanishing of a coefficient $c_i$ is
   neither necessary nor sufficient for $\lambda \in X_S$:
   - `Papers.arxiv_2607_14269.erratum_stab_coeff_not_necessary`: at $\lambda = 1 \in X_S$, the
     characteristic polynomial at both equilibria $(\pm 1, 0, 0)$ is
     $\Lambda^3 + 2\Lambda^2 + \Lambda + 2$, whose coefficients are all nonzero.
   - `Papers.arxiv_2607_14269.erratum_stab_coeff_not_sufficient`: at $\lambda = 2 \notin X_S$,
     the characteristic polynomial at $(1, 0, 0)$ is $\Lambda^3 - 2\Lambda + 4$, which has
     $c_2 = 0$ despite having no zero-real-part eigenvalue.

   In `Basic.lean`, `stabDiscriminant` is defined directly by the zero-real-part eigenvalue
   condition from `BlowupLandscapesarxiv.tex:262, 732`, under which `stabDiscriminant_exStabField`
   gives $X_S = \{1\}$ and all downstream structural-stability theorems hold.

2. **Boundary case $\Lambda = 0$ in the spiral blow-up Floquet equivalence
   (`BlowupLandscapesarxiv.tex:458–464`, `arXiv:2607.14269v1`)**: Section 5 states
   $\Lambda < 0 \iff \text{spiral blow-up}$ and classifies $\Lambda \ge 0$ as no blow-up. While
   $\Lambda < 0$ implies spiral blow-up (`exists_spiralBlowup_of_spiralFloquetIntegral_neg`),
   $\Lambda > 0$ rules out all finite-time blow-up (`not_systemHasBlowup_of_spiralFloquetIntegral_pos`),
   and for homogeneous planar polynomial fields (including all four cubic systems in
   `fig:spiral-grid`) the full equivalence $\Lambda < 0 \iff \text{spiral blow-up} \iff \text{blow-up}$
   holds (`spiralFloquetIntegral_neg_iff_of_isHomog`,
   `spiralFloquetIntegral_neg_iff_systemHasBlowup_of_isHomog`), for general non-homogeneous fields
   with $\Lambda = 0$ lower-order terms can drive finite-time spiral blow-up. We prove this via an
   explicit degree-5 planar polynomial system `spiralZeroFloquetCounterexample`
   (`dot x = -r^4 y + r^2 x`, `dot y = r^4 x + r^2 y`, $r^2 = x^2 + y^2$) satisfying $S(\theta) = 1$
   (`spiralSpeed_spiralZeroFloquetCounterexample`), $\Lambda = 0$
   (`spiralFloquetIntegral_spiralZeroFloquetCounterexample`), and explicit spiral blow-up from
   $(1, 0)$ (`hasSpiralBlowup_spiralZeroFloquetCounterexample`).
