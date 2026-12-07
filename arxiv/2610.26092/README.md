# Formalization of `arXiv:2610.26092v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical discrepancies found during the formalization of Ben Gripaios, *Millicharged particles and the degree-3 Prouhet-Tarry-Escott problem* (`millicharge.tex`, `arXiv:2610.26092v2`), together with machine-checked counterexamples and adjusted formulations in [Examples.lean](Papers/arxiv_2610_26092/Examples.lean) and [Fibration.lean](Papers/arxiv_2610_26092/Fibration.lean).

### 1. Parity condition for Footnote 13 (Section 3, line 343)

- **Source statement (`millicharge.tex`, `arXiv:2610.26092v2`, Footnote 13, line 343)**: Discussing points with $x_i = -y_i$ for all $i$ (equivalently $u_i = 0$ for all $i$, the singular vertex of a cone fiber $\sum_i v_i^3 = 0$), Footnote 13 states that *"Such points have $x_i = -y_i$, so cannot be obtained from $x_i = y_i$ by permuting $y_i$, as our section is, unless all $x_i = y_i = 0$."*
- **Note**: For every **even** $m = 2(k + 1) \ge 2$, the alternating vector $v_i = (-1)^i$ satisfies $v \neq 0$, $\sum_{i=0}^{m-1} v_i = 0$, and $\sum_{i=0}^{m-1} v_i^3 = 0$, yet the cyclic-shift section `sectionU v` evaluates identically to `0`, yielding $x_i = (-1)^i \neq 0$ and $y_i = -x_i = x_{(i+1) \bmod m}$. Thus, for even $m$, permuting a nonzero tuple $(x_i)$ can negate every entry and the section meets the singular cone vertex $(0, v)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2610_26092.footnote10_counterexample_even` ([Examples.lean](Papers/arxiv_2610_26092/Examples.lean)): proves for every `k : ℕ` (length `m = 2 * (k + 1)`) and every characteristic-zero field `K` that `v = alternatingV K k` has `v ≠ 0`, `∑ i, v i = 0`, `∑ i, v i ^ 3 = 0`, `sectionU v = 0`, `IsSingularFiberPoint v 0`, `x = fromUVX (sectionU v) v ≠ 0`, `∀ i, x i = -y i`, `IsDegreeThreePTE x y`, and `y = x ∘ shiftOnePerm k`.
  - `Papers.arxiv_2610_26092.exAltFourV_counterexample` ([Examples.lean](Papers/arxiv_2610_26092/Examples.lean)) and `Papers.arxiv_2610_26092.sectionU_alternating_four_eq_zero` ([Fibration.lean](Papers/arxiv_2610_26092/Fibration.lean)): explicit `ℚ`-rational witness at `m = 4` (`v = ![1, -1, 1, -1]`, `x = ![1, -1, 1, -1]`, `y = ![-1, 1, -1, 1]`).
- **Formalization**: The claim holds precisely when $m$ is **odd**. `sectionU_eq_zero_iff_of_odd` ([Fibration.lean](Papers/arxiv_2610_26092/Fibration.lean)), `sectionU_ne_zero_of_odd`, and `not_forall_fromUVX_eq_neg_fromUVY_of_odd` ([Examples.lean](Papers/arxiv_2610_26092/Examples.lean)) prove that if `Odd m`, $\sum_i v_i = 0$, and $v \neq 0$, then `sectionU v ≠ 0` and $\neg (\forall i,\, x_i = -y_i)$.

### 2. Printed coordinates in the Section 3 cone-fiber example (Section 3, lines 342–344)

- **Source statement (`millicharge.tex`, `arXiv:2610.26092v2`, lines 342–344)**: Taking $m = 5$, cone basepoint $[v_i] = [1 : 5 : -7 : -8 : 9]$ (where $\sum v_i = 0$ and $\sum v_i^3 = 0$), section $(s_i) = (\frac{11}{5}, \frac{41}{5}, \frac{31}{5}, -\frac{44}{5}, -\frac{39}{5})$, and direction $[t_i] = [0, -1, 1, -\frac{12}{17}, \frac{12}{17}]$, the text reports $[x_i] = [-272 : -372 : 338 : 1508 : -1202]$ and $[y_i] = [-442 : -1222 : 1528 : 148 : -12]$, noting that *"in fact the whole line with $(u_i) \propto (341, 39181, -36949, 25396, -27969)$ and $[v_i] = [1:5:-7:-8:9]$ is a solution."*
- **Note**: While the printed pair `(exConePrintedX, exConePrintedY)` is a valid degree-3 PTE solution (`isDegreeThreePTE_exConePrinted`), computing its $(u, v)$ coordinates gives `toV = 85 • ![1, 5, -7, 8, -7]` (`toV_exConePrinted`) and `toU = ![-357, -797, 933, 828, -607]` (`toU_exConePrinted`). Thus:
  1. It does not lie over `[1 : 5 : -7 : -8 : 9]` (`toV_exConePrinted_not_mem_span_exConeV`).
  2. Its $u$-vector is not proportional to `(341, 39181, -36949, 25396, -27969)` (`toU_exConePrinted_not_mem_span_secantPoint`).
  3. It does not lie over the cone locus $\sum v_i^3 = 0$, since $1^3 + 5^3 + (-7)^3 + 8^3 + (-7)^3 = -48 \neq 0$ (`sum_cube_toV_exConePrinted_ne_zero`).
- **Amended values (`Examples.lean`)**: Using `exConeV = ![1, 5, -7, -8, 9]` and `exConeT = ![0, -1, 1, -12/17, 12/17]`, the secant formula gives $\lambda = -7582 / 31$ (`secantLambda_exCone`) and `secantPoint = (1 / 155) • ![341, 39181, -36949, 25396, -27969]` (`secantPoint_exCone`), confirming the paper's $(u_i)$ ray and clearing denominators by $155 / 2$ to the coprime zero-sum integer solution `exConeX = ![248, 19978, -19017, 12078, -13287]` and `exConeY = ![93, 19203, -17932, 13318, -14682]` (`exCone_fromUV_scale`, `isDegreeThreePTE_exCone`, `exCone_coprime`), together with the entire ruling line `∀ α : ℚ, IsPTEUV (α • u) exConeV` (`isPTEUV_rulingLine_exCone`, `rulingLine_exCone_mem_affineOrbitPointSet`).

## Source & Attribution

- **Title**: *Millicharged particles and the degree-3 Prouhet-Tarry-Escott problem*
- **Author(s)**: Ben Gripaios
- **Copyright**: Copyright © 2026 Ben Gripaios (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.26092 (`arXiv:2610.26092v2`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of every mathematical definition, theorem, point classification, density claim, and numerical example in `millicharge.tex` (`arXiv:2610.26092v2`), proved **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems. All declarations live inside `namespace Papers.arxiv_2610_26092` and are re-exported by [Papers/arxiv-2610.26092.lean](Papers/arxiv_2610_26092/).

## Main Results Formalized

- **PTE equations, symmetries, low-size uniqueness, and $(u, v)$ reduction** ([Defs.lean](Papers/arxiv_2610_26092/Defs.lean)): `IsPTE`, `IsDegreeThreePTE`, denominator clearing (`exists_int_scale_isDegreeThreePTE`), affine/permutation invariance, unique zero-sum orbit representative (`existsUnique_shift_sum_zero`), Newton identity uniqueness for $m \le n$ (`isPTE_multiset_eq_of_le`, `exists_perm_of_isPTE_of_le`), and equivalence with `IsPTEUV` (`isDegreeThreePTE_zeroSum_iff_uv`).
- **Projective variety of affine orbits $X_m$** ([OrbitVariety.lean](Papers/arxiv_2610_26092/OrbitVariety.lean)): homogeneous forms `pteFormPoly`/`pteForm`, closed projective subscheme `affineOrbitSchemeOver K hm` and `affineOrbitScheme hm` inside `AlgebraicGeometry.projectiveSpace ℚ (2 * m - 1)`, point set `affineOrbitPointSet K m`, bijection `nonConstantPTEOrbitEquiv` with non-constant affine orbits, and permutation-and-affine quotient `NonPermPTEOrbit K m`.
- **Small cases $m < 4$** ([SmallCases.lean](Papers/arxiv_2610_26092/SmallCases.lean)): emptiness of $X_1$ (`isEmpty_affineOrbitScheme_one`), $m!$ closed immersions $\mathbb{P}^{m-2} \hookrightarrow X_m$ (`permComponentImmersion`), exact irreducible-component decomposition for $2 \le m \le 3$ (`irreducibleComponents_affineOrbitScheme`), disjointness of the two components of $X_2$ (`disjoint_range_permComponentImmersion_two`), and non-rationality for $1 \le m < 4$ (`not_isRationalOver_affineOrbitScheme_of_lt_four`).
- **Quadric fibration, permutation section, and secant geometry** ([Fibration.lean](Papers/arxiv_2610_26092/Fibration.lean)): projective hyperplane base `baseSchemeIsoProjectiveSpace`, rational projection `projPartialHom` (with proper open domain `projDomainOpen_ne_top`), global cycle section `sectionMor`/`sectionLift` (`sectionLift_comp_projPartialHom`), nondegeneracy of the restricted fiber bilinear form (`nondegenerate_fiberSubspaceBilinForm`), Jacobian fiber smoothness criterion (`exists_isSingularFiberPoint_iff`), and secant parameter/point (`secantLambda`, `secantPoint`, `isPTEUV_secantPoint`).
- **Integrality and proper variety structure for $m \ge 4$** ([ConeIdeal.lean](Papers/arxiv_2610_26092/ConeIdeal.lean), [ConeRegularity.lean](Papers/arxiv_2610_26092/ConeRegularity.lean), [IntegralVariety.lean](Papers/arxiv_2610_26092/IntegralVariety.lean), [ChartEquiv.lean](Papers/arxiv_2610_26092/ChartEquiv.lean)): Cohen–Macaulay unmixedness of the reduced affine cone ideal `isHeightUnmixed_coneIdeal`, associated-prime avoidance and nonzerodivisor proof `isSMulRegular_coneRegElem`, primality of the defining ideals (`isDomain_quotient_coneIdeal`, `isDomain_quotient_affineOrbitIdeal`), proper variety structure (`isIntegral_affineOrbitScheme`, `isProperVarietyOver_affineOrbitScheme`), and chart localization isomorphism `chartLocAlgEquiv` on $D_+(v_m)$.
- **Birationality, rationality, dimension, and arithmetic corollaries** ([Birational.lean](Papers/arxiv_2610_26092/Birational.lean)): dominant projection (`isDominant_projPartialHom`), explicit birational equivalences over $\mathrm{Spec}\,\mathbb{Q}$ (`birationalOver_affineOrbitSchemeOver_prod`, `birationalOver_affineOrbitSchemeOver_projectiveSpace`, `birationalOver_affineOrbitSchemeOver_affineSpace`), the **Headline Theorem** (`isRationalOver_affineOrbitScheme_iff`, `rationality_and_dim_affineOrbitScheme`: $X_m$ is rational over $\mathbb{Q}$ iff $m \ge 4$, of algebraic and Krull dimension $2m - 5$), emptiness of non-permutation orbits for $m \le 3$ (`isEmpty_nonPermPTEOrbit_of_le_three`) and infinitude of non-permutation orbits modulo permutation and affine symmetries for $m \ge 4$ (`infinite_nonPermPTEOrbit_of_four_le`), scheme-theoretic Zariski density of $\mathbb{Q}$-points (`exists_ratPoint_mem_open_affineOrbitScheme`), and cone-base hyperplane avoidance (`not_coneBase_ratPoints_subset_finite_union_hyperplanes`).
- **Point strata, Clebsch/$m \ge 5$ cone cubics, and topological density** ([Parameterization.lean](Papers/arxiv_2610_26092/Parameterization.lean), [ConeBaseDensity.lean](Papers/arxiv_2610_26092/ConeBaseDensity.lean), [Density.lean](Papers/arxiv_2610_26092/Density.lean)): complete 4-stratum classification (`mem_affineOrbitPointSet_strata`), $m = 4$ Clebsch three-line union (`coneBasePointSet_four_eq_union`, `not_isIrreducible_coneBasePointSet_four`), $m \ge 5$ rational parameterization `allanachParam`, irreducibility of `coneCubicReduced`, and Euclidean + `Projectivization.projZariskiTopology` density of $\mathbb{Q}$-points on both the cone base (`dense_ratPoints_coneBasePointSet_euclidean`, `dense_ratPoints_coneBasePointSet_projZariski`) and $X_m$ (`dense_ratPoints_affineOrbitPointSet_euclidean`, `dense_ratPoints_affineOrbitPointSet_projZariski`).
- **Worked examples and formalization notes witnesses** ([Examples.lean](Papers/arxiv_2610_26092/Examples.lean), `## Formalization Notes`): Prouhet's $m = 8$ solution, the Section 3 smooth-fiber $m = 5$ example, even-$m$ counterexamples + odd-$m$ adjusted formulation for Footnote 13, and the repaired ruling-line computation for the Section 3 cone-fiber $m = 5$ example.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv-2610.26092.lean](Papers/arxiv_2610_26092/) | Root umbrella re-exporting all 13 modules |
| [Defs.lean](Papers/arxiv_2610_26092/Defs.lean) | PTE predicates, symmetries, Newton low-size uniqueness, $(u,v)$ transform |
| [OrbitVariety.lean](Papers/arxiv_2610_26092/OrbitVariety.lean) | Definition 1 projective variety $X_m$ and affine-orbit bijection |
| [SmallCases.lean](Papers/arxiv_2610_26092/SmallCases.lean) | $m = 1$ emptiness and $m = 2, 3$ irreducible-component reducibility |
| [Fibration.lean](Papers/arxiv_2610_26092/Fibration.lean) | Rational projection $p$, global section $s$, fiber bilinear form, secant lines |
| [ConeIdeal.lean](Papers/arxiv_2610_26092/ConeIdeal.lean) | Reduced affine cone ideal, unmixedness of height 2, section decomposition |
| [ConeRegularity.lean](Papers/arxiv_2610_26092/ConeRegularity.lean) | Associated-prime avoidance and `IsSMulRegular` smoothness-locus proof |
| [IntegralVariety.lean](Papers/arxiv_2610_26092/IntegralVariety.lean) | Cone localization equivalence, prime ideals, integral proper variety ($m \ge 4$) |
| [ChartEquiv.lean](Papers/arxiv_2610_26092/ChartEquiv.lean) | Affine chart dehomogenization isomorphism $D_+(v_m) \cap U \cong D(H) \subset \mathbb{A}^{2m-5}$ |
| [Parameterization.lean](Papers/arxiv_2610_26092/Parameterization.lean) | Complete 4-stratum classification, $m = 4$ Clebsch lines, $m \ge 5$ cone parameterization |
| [ConeBaseDensity.lean](Papers/arxiv_2610_26092/ConeBaseDensity.lean) | Irreducibility and Euclidean / projective Zariski density of cone-base $\mathbb{Q}$-points |
| [Density.lean](Papers/arxiv_2610_26092/Density.lean) | Euclidean and projective Zariski density of $X_m(\mathbb{Q})$ in $X_m(\mathbb{R})$ ($m \ge 4$) |
| [Examples.lean](Papers/arxiv_2610_26092/Examples.lean) | Prouhet $m = 8$, Section 3 $m = 5$ examples, and formalization notes counterexamples/repairs |
| [Birational.lean](Papers/arxiv_2610_26092/Birational.lean) | Birational maps, rationality iff, dimension $2m - 5$, scheme density, hyperplane avoidance |
