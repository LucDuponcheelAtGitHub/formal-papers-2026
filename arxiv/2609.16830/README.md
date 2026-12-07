# Bilinearity Preserving Algebraic Flux Correction (`arXiv:2609.16830`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bilinearity Preserving Algebraic Flux Correction* (`arXiv:2609.16830`),
by Sarthak Sourav Dash and Abhinav Jha (submitted 2026-09-15; single staged preprint version).

## Formalization Notes

The notes below record mathematical statement discrepancies observed while formalizing
Sarthak Sourav Dash and Abhinav Jha, *Bilinearity Preserving Algebraic Flux Correction*
(`Bilinearity_Preserving.tex`, `arXiv:2609.16830`, submitted
2026-09-15). All counterexamples and amended statements below compile inside
`namespace Papers.arxiv_2609_16830` under standard Lean axioms.

---

### 1. Local Patch Affinity Prose After Theorem 4 (L852)

- **Source location**: `Bilinearity_Preserving.tex`, prose immediately following Theorem 4
  (line 852).
- **Compiled text**: *"The theorem implies that, whenever the discrete solution is affine on the
  patch surrounding node $i$, the limiter is inactive at that node, i.e., $b_{ij}(\mathbf u)=0$
  for all $j\in S_i$."*
- **Note**: By the BJK limiter definition (`eq:Def_6`,
  $\alpha_{ij} = \min\{\widetilde{\alpha}_{ij}, \widetilde{\alpha}_{ji}\}$, and `eq:AFCMat`,
  $b_{ij}(\mathbf u) = (1 - \alpha_{ij}(\mathbf u)) d_{ij}$), affinity of $\mathbf u$ solely on
  the single closed patch $S_i \cup \{i\}$ guarantees only $\widetilde{\alpha}_{ij} = 1$ for all
  $j$ (`bjkTildeAlpha_eq_one_of_patch_bounds`). If a neighbor $j \in S_i$ is itself an interior node
  on whose patch $S_j \cup \{j\}$ the vector $\mathbf u$ is not affine, $\widetilde{\alpha}_{ji}$
  can be strictly less than $1$, forcing $\alpha_{ij} < 1$ and $b_{ij}(\mathbf u) < 0$ whenever
  $d_{ij} < 0$. Deactivation of $b_{ij}(\mathbf u)$ requires affinity (or the patch-bound
  hypothesis) on *both* $S_i \cup \{i\}$ and $S_j \cup \{j\}$ for every interior neighbor $j \in S_i$.
- **Compiling counterexample**: `Papers.arxiv_2609_16830.l852_local_only_counterexample`
  (`AfcBjk.lean`). On the 4-node 1D mesh $x_k = k$ ($k \in \{0,1,2,3\}$) with interior nodes
  $\{1, 2\}$, stencils $S_1 = \{0, 2\}$, $S_2 = \{1, 3\}$, tridiagonal positive-entry matrix $A$
  ($A_{1,2} = 1$), $\mu_i = 1$ satisfying the $\mathbb{P}_1$ bound on every interior patch, and
  $\mathbf u = (0, 1, 2, 0)^\top$, $\mathbf u$ agrees with $p(x) = x$ on $\{0, 1, 2\}$ and yields
  $\widetilde{\alpha}_{1,j} = 1$ for all $j$, yet symmetrization forces
  $b_{1,2}(\mathbf u) = -1 < 0$.
- **Formalization**: `bjk_linearity_preserving_local` (requiring affine patch agreement at both $i$
  and interior neighbors $j \in S_i$), `bjk_linearity_preserving`, and `bjk_bilinearity_preserving`.

---

### 2. Omitted Strictness Clause in Lemma 12 (L1010–1016)

- **Source location**: `Bilinearity_Preserving.tex`, Lemma 12 (lines 1010–1016).
- **Compiled text**: *"A mesh satisfies Bilinear Maximum Principle if and only if it satisfies
  $p_i^{\min} \le 0 \le p_i^{\max}$ $\forall p \in \mathbb{Q}_1(\mathbb{R}^2)$, and $p_i = 0$."*
- **Note**: Definition 8 (lines 962–968) defines the Bilinear Maximum
  Principle with a strictness clause (*"Moreover equality in either inequality holds if and only
  if $p$ is constant"*). Equation `(eq:BMP2)` is equivalent only to the *weak* inequality
  $p_i^{\min} \le p_i \le p_i^{\max}$, and does not imply the strict equality characterization of
  `Def:BilMax`.
- **Compiling counterexample**: `Papers.arxiv_2609_16830.lem_BMP2_strictness_counterexample` and
  `bmp2Strict_parallelograms` (`BilinearConvexity.lean`). On the non-degenerate 4-parallelogram
  patch `bmp2StrictNode` around $(0, 0)$ with neighbors $(\pm 1, 0)$, $(\pm 2, \pm 1)$,
  $(\pm 1, \pm 1)$, $(0, \pm 1)$, the patch is $\mathbb{Q}_1$-spanning (`IsQ1Spanning`) and
  satisfies `(eq:BMP2)` (`SatisfiesZeroBMP`) as well as weak BMP (since
  $0 = \frac{1}{2} \mathbf{P}_{(1,0)} + \frac{1}{2} \mathbf{P}_{(-1,0)}$), yet the non-constant
  bilinear polynomial $p(x,y) = xy$ satisfies $p(0,0) = 0 = p_i^{\min}$, violating
  `SatisfiesStrictBMP`, `IsStrictlyBilinearlyConvex`, and every `SatisfiesBilinearMuBound ... μ`.
- **Formalization**: `satisfiesWeakBMP_iff_satisfiesZeroBMP` (weak equivalence) and
  `satisfiesStrictBMP_iff_strictZeroBMP` (full equivalence for `SatisfiesStrictBMP` including the
  zero-level constant characterization).

---

### 3. Omitted `Q_1`-Unisolvency Hypothesis in Proposition 10 (L975–977) and Strict Theorem 14 (L1085–1091, L1143)

- **Source location**: `Bilinearity_Preserving.tex`, Proposition 10
  (lines 975–977; proof L997) and the strict equivalence of Theorem 14
  (lines 1090, 1143).
- **Compiled text**: Proposition 10 states that `(eq:conditionQ_1)` holds
  (i.e., there exists $\mu_i > 0$ such that $p_i - p_i^{\min} \le \mu_i (p_i^{\max} - p_i)$ for
  all $p \in \mathbb{Q}_1(\omega_i)$) if and only if `(eq:BMP)` (Definition 8) holds; Theorem
  14 states that the strict Definition 8 holds if and only if the patch is
  strictly bilinearly convex. The proofs assume at L997 that $\|\cdot\|_{\infty,S_i}$ is a norm
  on $\{p \in \mathbb{Q}_1(\omega_i) : p(0,0) = 0\}$ and at L1143 that a non-constant
  $p \in \mathbb{Q}_1(\omega_i)$ with $p_i = 0$ cannot vanish on all of $S_i$.
- **Note**: Both properties hold only when the lifted neighbor vectors
  $\{\mathbf{P}_j\}_{j \in S_i} \subset \mathbb{R}^3$ span $\mathbb{R}^3$ (`IsQ1Spanning`, i.e.
  no non-constant $p \in \mathbb{Q}_1(\mathbb{R}^2)$ is constant on $S_i \cup \{i\}$). If all
  lifted neighbors lie on a proper plane in $\mathbb{R}^3$ containing the origin in its relative
  interior, then the patch is strictly bilinearly convex and admits a finite $\mu_i > 0$, yet a
  non-constant $p \in \mathbb{Q}_1$ vanishes on $S_i \cup \{i\}$, falsifying `Def:BilMax`.
- **Compiling counterexample**: `Papers.arxiv_2609_16830.prop_existence_three_quad_counterexample`
  and `threeQuad_convex_quads` (`BilinearConvexity.lean`). On the admissible three-strictly-convex-quad
  patch `threeQuadNode` around $(0,0)$ with 6 neighbors $(1,0)$, $(-1,2)$, $(-1,1)$, $(-2,0)$,
  $(-1,-1)$, $(-1,-2)$, `IsStrictlyBilinearlyConvex` holds with positive weights
  $(\frac{5}{9}, \frac{1}{12}, \frac{1}{12}, \frac{1}{9}, \frac{1}{12}, \frac{1}{12})$ and
  $\mu = 11 > 0$ satisfies `SatisfiesBilinearMuBound`, yet $p(x,y) = y + xy$ vanishes identically
  on all 7 patch nodes, so `IsQ1Spanning` and `SatisfiesStrictBMP` fail.
- **Formalization**: `exists_mu_iff_isStrictlyBilinearlyConvex` (unconditional equivalence for
  $\exists \mu > 0$), `satisfiesStrictBMP_iff_isStrictlyBilinearlyConvex_and_isQ1Spanning`
  (adding `IsQ1Spanning`), `satisfiesStrictBMP_iff_isStrictlyBilinearlyConvex_of_isQ1Spanning`, and
  `prop_existence_of_isQ1Spanning` (`Prop:Existence` under `IsQ1Spanning`).

---

### 4. Literal Overstatement in Corollary 17 (L1328–1330)

- **Source location**: `Bilinearity_Preserving.tex`, Corollary 17
  (lines 1328–1330) and mapping class definitions `(eq:Aff_map_class)`–`(eq:Bi_map_class)`
  (lines 1198–1213).
- **Compiled text**: *"A global space $V_h$ of $\mathbb{Q}_1$ finite elements mapped through the
  isoparametric mapping class $\mathrm{Bi}(\hat{K})$ cannot exactly represent a physical bilinear
  function $u(x,y) = a + bx + cy + dxy$ with $d \neq 0$."*
- **Note**: In `(eq:Bi_map_class)`, the bilinear coefficients $a_3, b_3 \in \mathbb{R}$ are
  arbitrary subject to $J(\xi,\eta) \neq 0$, so $\mathrm{Aff}(\hat{K}) \subseteq \mathrm{Bi}(\hat{K})$.
  Any axis-aligned affine map ($a_3 = b_3 = 0$ and $(a_2 = b_1 = 0 \lor a_1 = b_2 = 0)$) belongs to
  $\mathrm{Bi}(\hat{K})$ and represents every $u \in \mathbb{Q}_1(\mathbb{R}^2)$ exactly. Exact
  representation fails precisely outside the axis-aligned affine subclass (in particular, for every
  genuinely non-affine isoparametric element with $a_3 \neq 0$ or $b_3 \neq 0$).
- **Compiling counterexample**: `Papers.arxiv_2609_16830.corIsoparametric_counterexample` and
  `corIsoparametric_mesh_counterexample` (`ExactRepresentation.lean`), showing that
  `idAffineMap.toIsoparametricQuadMap` represents $u(x,y) = xy$ (`d = 1 ≠ 0`) exactly.
- **Formalization**: `IsoparametricQuadMap.IsAxisAlignedAffine`, `corIsoparametric_sharp_iff`,
  `mem_mappedIsoSpace_q1_iff`, and `not_exactRep_iso_of_nonAffine` /
  `not_exactRep_iso_nonAffineTrapezoid`.

---

### 5. Interior Graded-Grid Parameter Remark in Section 4.4.2 (L2019–2024 vs. L1562–1565)

- **Source location**: `Bilinearity_Preserving.tex`, Section 4.4.2 (lines 2019–2024), in contrast
  with Section 4.1.1 (lines 1562–1565).
- **Compiled text**: Section 4.4.2 states that *"on a grid graded by $x_k = (k/n)^p$ the
  parameter $\mu_i$ equals its uniform value $3$ at all but $O(n)$ nodes, and the few nodes
  carrying the larger values $2^{p+1}-1$ and $2^{2p}-1$ lie along the graded boundaries"*.
- **Note**: By strict convexity of $t \mapsto t^p$ for $p > 1$ (correctly noted in Section
  4.1.1 at line 1563 as $R_x, R_y < 1/2$), every interior node $1 \le k < n$ satisfies
  $(k/n)^p < \frac{1}{2}\bigl(((k-1)/n)^p + ((k+1)/n)^p\bigr)$, so $R_x < 1/2$ strictly at every
  interior node; hence $\mu_i = (R_x R_y)^{-1} - 1 > 3$ strictly at every interior node on a
  graded grid with $p > 1$ (attaining $2^{p+1}-1$ and $2^{2p}-1$ exactly at $k = 1$, and
  approaching $3$ as $k/n$ moves into the interior).
- **Lean verification**: `Papers.arxiv_2609_16830.graded_interior_linearEccentricity_lt_half`
  (`AxesAlignedPatches.lean`) proves $0 < R_x < 1/2$ for all $p > 1$ and $1 \le k < n$, while
  `graded_boundary_mu` and `graded_corner_mu` establish the exact boundary and corner values
  $2^{p+1}-1$ and $2^{2p}-1$ at $k = 1$.

## Source & Attribution

- **Title**: *Bilinearity Preserving Algebraic Flux Correction*
- **Author(s)**: Sarthak Sourav Dash, Abhinav Jha
- **Copyright**: Copyright © 2026 Sarthak Sourav Dash, Abhinav Jha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.16830 (`arXiv:2609.16830v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All theoretical definitions, lemmas, propositions, theorems, corollaries,
  and analytical examples from Sections 1.1, 2, and 3 of `Bilinearity_Preserving.tex`, together
  with the analytical graded-grid eccentricity formulas (§4.1.1, §4.4.2) and a concrete
  end-to-end 9-node `2 × 2` CDR integration theorem matching Section 4.2.1 (`u(x,y) = 10xy` on
  `[0, 1]^2` with `-10⁻⁷ Δu + (y, x)·∇u = f`).
- **Out-of-scope numerical experiments**: The floating-point solver benchmarks, fixed-point
  dynamic-damping iteration counts, error/EOC tables, and interior-layer cutline/smearing plots in
  Section 4 (computed externally in `Ferrite.jl`) are empirical numerical experiments outside the
  analytical theorem suite, though the analytical mesh-parameter predictions underlying them are
  proved.
- **Source statement discrepancies**: Four compiled-source statements require adjusted formulations or
  missing hypotheses (and Section 4.4.2 contains an interior-node prose overstatement relative to
  Section 4.1.1); each is verified with a compiling counterexample and adjusted formulation documented in
  `## Formalization Notes`.

## Module Map

All declarations reside inside `namespace Papers.arxiv_2609_16830`:

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2609.16830.lean`](Papers/arxiv_2609_16830/) | Top-level module re-exporting the five formalization submodules. |
| [`Defs.lean`](Papers/arxiv_2609_16830/Defs.lean) | `p1Space`, `q1Space2D`, `q1Space3D`, patch extrema (`patchMin`/`patchMax`, `closedPatchMin`/`closedPatchMax`), lifting maps (`liftBilinear2D`, `liftTrilinear3D`), BMP/bilinear-convexity/`IsQ1Spanning` predicates, `AffineQuadMap`, `IsoparametricQuadMap`, and `linearEccentricity`. |
| [`AfcBjk.lean`](Papers/arxiv_2609_16830/AfcBjk.lean) | Continuous CDR variational form & Lax–Milgram solvability without drift smallness, Dirichlet Galerkin systems, BJK limiter construction & bridge to `FiniteElement.algebraicStabCoeff`, DMP theorems, linearity preservation, BJK17 geometric LP bound, `Cor:BLP`, and L852 local-only counterexample. |
| [`BilinearConvexity.lean`](Papers/arxiv_2609_16830/BilinearConvexity.lean) | Figure 1 parallelogram patch counterexample, `lem:BMP2` weak/strict equivalences and 4-parallelogram counterexample, `thm:BMPiffBC`, `general_formula`, and `Prop:Existence` with its 3-convex-quad counterexample. |
| [`ExactRepresentation.lean`](Papers/arxiv_2609_16830/ExactRepresentation.lean) | 9-point `[-1, 1]^2` `Q_2` unisolvence, `π/4` rotation obstruction (`fig:rotation`), `thm:exactrep`, `Cor:Isoparametric` counterexample and sharp `IsAxisAlignedAffine` repair, and `Cor:GalerkinExact` (general, positive-definite, and `IsCoercive.galerkinSolution`). |
| [`AxesAlignedPatches.lean`](Papers/arxiv_2609_16830/AxesAlignedPatches.lean) | 2D 4-Quad and 3D 8-Hex extrema (`lem:extrema`), unique corner weights (`lem:explicit_weight_2D`), closed-form bounds (`Thm:Explicit_bound`, `Rem:3D`), `[-1, 1]^2` sharpness (`μ = 3`), graded-grid eccentricity formulas, and `twoByTwoIntegration_theorem`. |

## Source-to-Lean Correspondence

References are to `Bilinearity_Preserving.tex` (`arXiv:2609.16830`,
2026-09-15).

| Source Item / Label | Lean Declaration(s) |
|:--- |:--- |
| §1.1 Eq. `(MainEq)` / `(WeakEq)` | `cdrEnergyForm`, `isCoercive_cdrEnergyFormH1L0`, `existsUnique_cdr_weakSolution` |
| §2.1 Eq. `(eq:Lin_Sys)` | `existsUnique_galerkin_linearSystem`, `existsUnique_dirichlet_galerkin_system` |
| §2.1 `def:strict`, `def:nonstrict` | `SatisfiesStrictDMP`, `SatisfiesNonstrictDMP` |
| §2.2 Eq. `(eq:AFC_Sys)`–`(eq:AFCMat)` | `bjkModMatrix`, `bjkDiffusion`, `bjkFlux`, `bjkPPlus`/`bjkPMinus`, `bjkQPlus`/`bjkQMinus`, `bjkRPlus`/`bjkRMinus`, `bjkTildeAlpha`, `bjkAlpha`, `bjkStabCoeff`, `IsAfcSolution` |
| §2.3 `Thm:DMP_BJK` | `bjk_satisfiesNonstrictDMP`, `bjk_satisfiesStrictDMP` |
| §2.3 `Thm:LP`, L852 prose | `bjk_linearity_preserving`, `bjk_linearity_preserving_local`, `l852_local_only_counterexample` |
| §2.3 BJK17 Thm. 6.1 | `bjk17_geom_lp_bound`, `bjk_linearity_preserving_of_geom_bound` |
| §2.3 `Cor:BLP` | `bjk_bilinearity_preserving`, `bjk_trilinearity_preserving` |
| §3.1 `ex:counterexample` (`fig:1`) | `fig1Center`, `fig1Node`, `fig1_parallelograms`, `ex_counterexample` |
| §3.1 `Def:BilMax` (`eq:BMP`) | `SatisfiesWeakBMP`, `SatisfiesStrictBMP` |
| §3.1 `Prop:Existence` | `exists_mu_iff_isStrictlyBilinearlyConvex`, `prop_existence_of_isQ1Spanning`, `prop_existence_three_quad_counterexample` |
| §3.1 `lem:BMP2` (`eq:BMP2`) | `SatisfiesZeroBMP`, `satisfiesWeakBMP_iff_satisfiesZeroBMP`, `satisfiesStrictBMP_iff_strictZeroBMP`, `lem_BMP2_strictness_counterexample` |
| §3.1 `Def:BilConv` (`eq:convexrep`) | `liftBilinear2D`, `IsBilinearlyConvex`, `IsStrictlyBilinearlyConvex` |
| §3.1 `thm:BMPiffBC` | `satisfiesWeakBMP_iff_isBilinearlyConvex`, `satisfiesStrictBMP_iff_isStrictlyBilinearlyConvex_and_isQ1Spanning`, `satisfiesStrictBMP_iff_isStrictlyBilinearlyConvex_of_isQ1Spanning` |
| §3.2 `general_formula` | `mu_bound_of_bilinearlyConvex_of_min_in_support`, `mu_bound_of_strictlyBilinearlyConvex` |
| §3.2.1 `eq:Aff_map_class`, `eq:Bi_map_class` | `refSquare`, `AffineQuadMap`, `IsoparametricQuadMap` |
| §3.2.1 `π/4` example (`fig:rotation`) | `piQuarterRotMap`, `piQuarterRotMap_vertices`, `piQuarterRot_pullback_xy`, `not_isExactlyRepresentedOnAffine_piQuarterRot` |
| §3.2.1 `thm:exactrep` | `q1Poly2D_comp_affineQuadMap`, `exactRep_q1_affine_iff`, `mem_mappedAffineSpace_q1_iff`, `p1Poly_isExactlyRepresentedOnAffine` |
| §3.2.1 `Cor:Isoparametric` | `corIsoparametric_counterexample`, `corIsoparametric_mesh_counterexample`, `IsoparametricQuadMap.IsAxisAlignedAffine`, `corIsoparametric_sharp_iff`, `mem_mappedIsoSpace_q1_iff`, `not_exactRep_iso_of_nonAffine` |
| §3.2.1 `Cor:GalerkinExact` | `corGalerkinExact`, `corGalerkinExact_of_posDef`, `corGalerkinExact_isCoercive`, `galerkinSolution_innerSL_id_mesh_eq`, `galerkinSolution_innerSL_piQuarterRot_mesh_ne` |
| §3.2.2 `lem:extrema` | `extrema_q1Space2D_rect`, `extrema_q1Space2D_quad4Nodes`, `extrema_q1Space3D_box` |
| §3.2.2 `lem:explicit_weight_2D` | `quad4Weights`, `quad4Weights_pos`, `quad4Weights_sum`, `quad4Weights_liftBilinear2D_sum`, `quad4Weights_unique`, `inf_quad4Weights_eq` |
| §3.2.2 `Thm:Explicit_bound` (`thm:mu4quad`) | `linearEccentricity`, `quad4Nodes_satisfiesBilinearMuBound`, `mu4Quad_bound`, `quad4Nodes_uniform_mu3`, `quad4Nodes_strictlyBilinearlyConvex_and_strictBMP` |
| §3.2.2 3D Lemma & `Rem:3D` | `liftTrilinear3D`, `hex8Weights`, `hex8Weights_unique`, `inf_hex8Weights_eq`, `mu8Hex_satisfiesTrilinearMuBound`, `hex8_uniform_mu7` |
| §3.2.2 Sharpness Example (L1486–1527) | `sharpnessPoly`, `sharpnessExample_eq`, `sharpness_mu_optimal` |
| §4.1.1, §4.4.2 Graded Grids | `gradedCoord`, `graded_boundary_linearEccentricity`, `graded_boundary_mu`, `graded_corner_mu`, `graded_interior_linearEccentricity_lt_half` |
| §4.2.1 `u = 10xy` 4-Quad Test | `twoByTwoIntegration_theorem` |

## Upstream Foundations Reused

This formalization builds directly on `Mathlib`, `TauCeti`, and `PaperLib` canonical carriers:
`EuclideanSpace ℝ (Fin d)`, `FiniteElement.totalDegreePolySubmodule` and
`FiniteElement.coordPolySubmodule` (`PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation`),
`TauCeti.W1p` / `TauCeti.W1p0` and `TauCeti.PDE.energyFormH1` /
`existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq` (`TauCeti.Analysis.PDE.DirichletProblem`),
`IsCoercive.galerkinSolution` (`PaperLib.NumericalAnalysis.FiniteElement.Galerkin`),
`Matrix.galerkinStiffness` / `FiniteElement.existsUnique_galerkin_solution_of_isUnit`
(`PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple`),
`FiniteElement.algebraicStabCoeff` (`PaperLib.NumericalAnalysis.FiniteElement.AlgebraicStabilization`),
and Hahn–Banach separation (`Mathlib.Analysis.LocallyConvex.Separation`).
