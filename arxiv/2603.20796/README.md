# On the Geometry of $G$-Norm (`arXiv:2603.20796`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies encountered when formalizing the compiled source of
Lakshmi Kanta Dey and Subhadip Pal, *On the geometry of $G$-norm* (`arXiv:2603.20796`,
`Paper.tex`).

### 1. Bipolar Theorem Stated Without Absolute Convexity / Circled Hypothesis (Section 2, Theorem 2.5)

- **Source location**: `arXiv:2603.20796`, Section 2 (Preliminaries), `Paper.tex` lines 282–290
  (citing H. H. Schaefer and M. P. Wolff, *Topological Vector Spaces*, 2nd ed., 1999, Theorem IV.1.5).
- **Note**:
  In `Paper.tex` lines 282–285, the polar and bipolar of $A \subset X$ with respect to a subspace
  $\mathcal{X} \subset X^*$ are defined as the *absolute* (symmetric) polars:
  $$A^\circ = \{f \in \mathcal{X} : |f(x)| \le 1 \ \forall x \in A\}, \qquad A^{\circ\circ} = \{x \in X : |f(x)| \le 1 \ \forall f \in A^\circ\}.$$
  Theorem 2.5 (lines 288–290) then states for an arbitrary subset $A \subset X$:
  $$A^{\circ\circ} = \overline{\operatorname{co}}^{\,\sigma(X, \mathcal{X})}(A \cup \{\theta\}).$$
  This identity holds for the *real* (one-sided) polar $\{f \in \mathcal{X} : \Re f(x) \le 1\}$,
  whereas for the absolute polar $|f(x)| \le 1$, the bipolar $A^{\circ\circ}$ is balanced (circled)
  and therefore equals the $\sigma(X, \mathcal{X})$-closed *absolutely convex* (circled convex) hull
  $\overline{\operatorname{aco}}^{\,\sigma(X, \mathcal{X})}(A)$ rather than the closed convex hull of
  $A \cup \{\theta\}$.
- **Counterexample (`not_subspaceBipolar_eq_closure_convexHull_counterexample`)**:
  In `Papers/arxiv_2603_20796/Preliminaries.lean`, over either $\mathbb{K} = \mathbb{R}$ or
  $\mathbb{K} = \mathbb{C}$, take $X = \mathbb{K}$, $\mathcal{X} = X^*$ (`⊤ : Submodule 𝕜 (StrongDual 𝕜 𝕜)`),
  and $A = \{1\}$. Every $f \in A^\circ$ satisfies $|f(-1)| = |{-f(1)}| = |f(1)| \le 1$, so
  $-1 \in A^{\circ\circ}$. On the other hand, $\overline{\operatorname{co}}^{\,\sigma(X, \mathcal{X})}(\{0, 1\}) = [0, 1]$
  is contained in the closed half-space $\{x \in \mathbb{K} : \Re x \ge 0\}$, which excludes $-1$.
  Thus $A^{\circ\circ} \neq \overline{\operatorname{co}}^{\,\sigma(X, \mathcal{X})}(A \cup \{\theta\})$.
- **Amended statements formalized in `Papers/arxiv_2603_20796/Preliminaries.lean`**:
  1. `subspaceBipolar_eq_closedAbsConvexHull`: proves the exact bipolar identity for arbitrary
     $A \subset X$ using the $\sigma(X, \mathcal{X})$-closed absolutely convex hull
     `closedAbsConvexHull 𝕜 (insert 0 (toWeakBilin (subspacePairing 𝒳) '' A))`.
  2. `subspaceBipolar_eq_closure_convexHull_of_unitCircle_smul` (and nonempty variant
     `subspaceBipolar_eq_closure_convexHull_of_unitCircle_smul_nonempty`): proves the paper's
     closed-convex-hull formula whenever $A$ is $S^1$-invariant ($\omega \cdot x \in A$ for all
     $\omega \in S^1$ and $x \in A$). Because the rank-one limit sets $C$ and $\widetilde{C}$ in
     Theorems 3.8 and 3.9 are $S^1$-invariant (`unitCircle_smul_mem_weakStarLimitSet`), all
     subsequent dual unit ball applications in Section 3.1 remain completely valid.

## Source & Attribution

- **Title**: *On the geometry of $G$-norm*
- **Author(s)**: Lakshmi Kanta Dey, Subhadip Pal
- **Copyright**: Copyright © 2026 Lakshmi Kanta Dey, Subhadip Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.20796 (`arXiv:2603.20796v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the compiled LaTeX source of *On the geometry of $G$-norm*
(`arXiv:2603.20796`, March 2026) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry` placeholders and zero external megatheorem axioms.

Every formalizable definition, example, remark, lemma, proposition, and theorem in Sections 1–3
of `Paper.tex` is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` types
(`RCLike 𝕜`, `NormedAddCommGroup`, `NormedSpace`, `InnerProductSpace`, `StrongDual`, `WeakDual`,
`WeakBilin`, `PiLp`, `EuclideanSpace`, `Submodule.starProjection`,
`ContinuousLinearMap.IsPartialIsometry`, singular-value decompositions,
`BishopPhelpsBollobas.normingStates`, `BishopPhelpsBollobas.IsSmoothPoint`,
`NormedSpace.smoothPoints`, `NormedSpace.spatialNumericalRange`, and
`NormedSpace.spatialNumericalRadius`):

- **Seminorm generality**: Throughout the paper, the authors define the relative (semi-)norm
  $\|T\|_G$ (Definition 1.1) and adopt a standing convention assuming it defines a norm. In this
  formalization, `gNorm`, `gSeminorm`, and `GNormSpace G Z` (`SeminormedAddCommGroup`) are
  constructed unconditionally without assuming norm separation, while genuine norm separation is
  isolated as `IsGNorm` (`GNormSpace.normedAddCommGroup`). In particular, `isGNorm_id` shows that
  $G = \mathrm{Id}$ always induces a genuine norm, whereas `not_isGNorm_exampleProjG` notes that
  Example 3.2 (`G(x₁, x₂) = (x₁, 0)` on $\ell_1^2$) induces a proper seminorm even though all
  computed identities and spear properties of Example 3.2 hold unconditionally.
- **Theorem 2.5 statement discrepancy**: The uncircled bipolar identity stated in Section 2
  (Theorem 2.5) does not hold for the absolute polar defined in the paper; see
  `## Formalization Notes` for the formal counterexample
  (`not_subspaceBipolar_eq_closure_convexHull_counterexample`) and the adjusted formulations
  (`subspaceBipolar_eq_closedAbsConvexHull` and
  `subspaceBipolar_eq_closure_convexHull_of_unitCircle_smul`).
- **Open questions**: The three open problems (`Questions 1–3`) posed at the end of Section 3 are
  open research questions in the paper and are not formalized as theorems.

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_2603_20796/Basic.lean) | Section 1 (Introduction) | `unitCircle`, `supportFunctionals` (`BishopPhelpsBollobas.normingStates`), `normAttainingSet`, `classicalNumericalRange` (`NormedSpace.spatialNumericalRange`), `classicalNumericalRadius` (`NormedSpace.spatialNumericalRadius`), `classicalNumericalIndex`, `relNumericalRange` / `Radius`, `IsSpearOperator`, `gNorm` (Def. 1.1), `gSeminorm`, `IsGNorm`, `GNormSpace`, `dualToStrongDual`, `relNumericalIndex` / `One` / `Two`, `IsRelativeSpearOperator` (Def. 1.2) |
| [Preliminaries.lean](Papers/arxiv_2603_20796/Preliminaries.lean) | Section 2 (Preliminaries) | `gSpectrumSet`, `gNormSet`, Prop. 2.1 (`isGreatest_norm_gSpectrumSet`, `isGreatest_gNormSet`), Prop. 2.2 (`gSpectrumSet_eq_seqLimits`, `gNormSet_eq_seqLimits`), Remark 2.3 (`relNumericalRange_eq_seqLimits`), Prop. 2.4 (`*_of_finiteDimensional`), Bipolar Theorem 2.5 (`subspaceBipolar_eq_closedAbsConvexHull`, circled form, counterexample), `gNorm_id`, `isGNorm_id` |
| [RelativeSpear.lean](Papers/arxiv_2603_20796/RelativeSpear.lean) | Section 3 (main results & Thm. 3.14) | Thm. 3.1 (`exists_unitCircle_gNorm_add_eq_iff`, `sSup_gNorm_add_unitCircle_eq_iff`), `IsSpearOperator.isRelativeSpearOperator`, Ex. 3.2 ($\ell_1^2$ projection & `id` witnesses), Thm. 3.3 (`comp_left_of_isometry_surjective`), Lemma 3.4, Prop. 3.5, Thm. 3.6 (`relNumericalIndexTwo_congr_*`), Thm. 3.14 (`gNorm_le_of_comparison_fun`, `gNorm_le_of_phi_tendsto`, `witness_gNorm_le_of_comparison_fun`) |
| [DualSmoothness.lean](Papers/arxiv_2603_20796/DualSmoothness.lean) | Subsection 3.1 | `rankOneDual`, `weakStarLimitSet`, Lemma 3.7 (`sSup_netLimits_eq_sSup_weakStarLimitSet`), Thms. 3.8 & 3.9 (dual unit ball representations), `IsAttainingNet`, `supportNetLimitSet`, Lemma 3.10, `IsSmoothPoint` (`BishopPhelpsBollobas.IsSmoothPoint` & `NormedSpace.smoothPoints` / Gâteaux differentiability bridge), Thm. 3.11 (`isSmoothPoint_gNormSpace_iff`, `isSmoothPoint_gNormSpace_iff_exists_hasDerivAt`), 2D smooth-point witness (`exists_isSmoothPoint_gNormSpace_witness`) |
| [Hilbert.lean](Papers/arxiv_2603_20796/Hilbert.lean) | Subsection 3.2 | Thm. 3.12 (`IsRelativeSpearOperator.isPartialIsometry`), orthogonal splitting & projection distance lemmas, Thm. 3.13 (`tfae_normAttaining_gNorm_eq_sSup`), concrete `EuclideanSpace 𝕜 (Fin 2)` witnesses |
| [../arxiv-2603.20796.lean](Papers/arxiv_2603_20796/) | Sections 1–3 | Root umbrella re-exporting all five paper modules |

## Concrete Non-Vacuity Witnesses

Every main hypothesis bundle in the formalization is verified to be jointly inhabited on
non-degenerate spaces from the paper's domain:

- `isGNorm_id_ellOneTwo`, `isRelativeSpearOperator_id_ellOneTwo`,
  `isRelativeSpearOperator_exampleProjG`, and `witness_gNorm_le_of_comparison_fun`
  (`Papers/arxiv_2603_20796/RelativeSpear.lean`): concrete 2-dimensional $\ell_1^2$ realizations
  of `IsGNorm`, `IsRelativeSpearOperator`, and Theorem 3.14 (with distinct norm-one operators
  `G₁ ≠ G₂` and a punctured-limit comparison function `φ` with `φ(1) ≠ 1`).
- `exists_isSmoothPoint_gNormSpace_witness` (`Papers/arxiv_2603_20796/DualSmoothness.lean`):
  explicit 2-dimensional `EuclideanSpace ℝ (Fin 2)` space ($\dim L(X) = 4$) satisfying `‖G‖ = 1`,
  `IsGNorm`, `‖T‖_G = 1`, `IsSmoothPoint`, and singleton `supportNetLimitSet`.
- `witnessRankOne_isRelativeSpearOperator_and_isPartialIsometry`,
  `witnessProjFin2_normAttaining_and_partialIsometry`,
  `witnessHalfFin2_not_spear_and_normAttaining`, and `witnessIdFin2_normAttaining`
  (`Papers/arxiv_2603_20796/Hilbert.lean`): explicit `EuclideanSpace 𝕜 (Fin 2)` realizations of
  finite-dimensional Hilbert relative spear partial isometries and all three branches of Theorem 3.13
  (including $\operatorname{diag}(1, 1/2)$, which fails partial isometry and relative spearness
  while still attaining $\|\cdot\|_G$ on $M_G$ with $\gamma \le 1/2$).
