# On the Strong Quasiconvexity of Norms and Distance Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Vo Si Trong Long** and **Nguyen Mau Nam**, *On the Strong Quasiconvexity
of Norms and Distance Functions* (`arXiv:2605.25614v2`).

## Formalization Notes

The notes below record minor statement discrepancies observed while formalizing Vo Si Trong Long and
Nguyen Mau Nam, *On the Strong Quasiconvexity of Norms and Distance Functions* (`arXiv:2605.25614v2`,
`LN-Strong_quasiconvexity-260828_to_Arxiv.tex`).

### 1. Boundary value $\mu = 0$ in Proposition 2.2

- **Source location**: `LN-Strong_quasiconvexity-260828_to_Arxiv.tex`, lines 221–232
  (Proposition 2.2, `arXiv:2605.25614v2`), read together with
  Definition 1.1 (lines 119–125).
- **Note**: Definition 1.1 defines a function $f \colon C \to \overline{\mathbb{R}}$ on a
  nonempty convex set $C \subset \mathbb{R}^n$ to be $\sigma$-*quasiconvex* when $\sigma \ge 0$ and
  reserves the term $\sigma$-*strongly quasiconvex* for $\sigma > 0$. Proposition 2.2 assumes the
  midpoint inequality with parameter $\mu \ge 0$ and states that $f$ is $\sigma$-strongly
  quasiconvex on $C$ with $\sigma = 8\mu$. When $\mu = 0$, $\sigma = 8\mu = 0$, so the proof
  establishes $0$-quasiconvexity on $C$, while $\sigma$-strong quasiconvexity holds whenever
  $\mu > 0$.
- **Lean counterexample at $\mu = 0$**:
  `Papers.arxiv_2605_25614.not_isSigmaStronglyQuasiconvexOn_const_zero_closedBall_finTwo` in
  `Papers/arxiv_2605_25614/Norms.lean` verifies that on the nonempty, bounded, closed convex unit
  ball $B = \mathbb{B}^2_1 \subset \mathbb{R}^2$, the continuous constant function $f \equiv 0$
  satisfies the midpoint inequality of Proposition 2.2 with $\mu = 0$, yet is not $\sigma$-strongly
  quasiconvex on $B$ for any $\sigma \in \mathbb{R}$.
- **Sharp formalized statements**: `Papers/arxiv_2605_25614/Norms.lean` proves both sharp versions:
  - `Papers.arxiv_2605_25614.isSigmaQuasiconvexOn_eight_mul_of_midpoint` ($\mu \ge 0 \implies$
    $(8\mu)$-quasiconvexity on $C$), and
  - `Papers.arxiv_2605_25614.isSigmaStronglyQuasiconvexOn_eight_mul_of_midpoint`
    ($\mu > 0 \implies (8\mu)$-strong quasiconvexity on $C$).

## Source & Attribution

- **Title**: *On the Strong Quasiconvexity of Norms and Distance Functions*
- **Author(s)**: Vo Si Trong Long, Nguyen Mau Nam (metadata: V. S. T. Long, N. M. Nam)
- **Copyright**: Copyright © 2026 V. S. T. Long, N. M. Nam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25614 (`arXiv:2605.25614v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, remark, and counterexample in the
compiled preprint (`LN-Strong_quasiconvexity-260828_to_Arxiv.tex`) is formalized in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems
and zero unproved or conditional assumptions. Cited background results used in the paper — including
Jensen's continuous midpoint convexity theorem on $[a, b]$, basepoint independence of the horizon
cone of a closed convex set, the Ball–Carlen–Lieb $(p - 1)$-strong midpoint convexity of
$x \mapsto \|x\|_p^2$ for $1 < p \le 2$, single-valuedness of the Euclidean metric projection onto
closed convex sets, and Vial's quadratic ball-inclusion property for strongly convex sets — are
proved unconditionally.

All paper-specific declarations are placed in `namespace Papers.arxiv_2605_25614` across the four
modules under `Papers/arxiv_2605_25614/`. A minor $\mu = 0$ vs. $\mu > 0$ boundary note on
Proposition 2.2 is documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 1: Introduction and Preliminaries (lines 83–160) | `Papers/arxiv_2605_25614/Basic.lean` | Canonical $\ell_p$-norms (`lpNorm`, `lpSeminorm`) and norm comparison `norm_le_lpNorm` ($1 \le p \le 2$); norm-induced distance `normDist` and ball distance formulas (`normDist_lpClosedBallZero_eq_max`, `infDist_closedBall_zero_eq_max`, `infDist_closedBall_eq_max`); Definition 1.1 (`IsSigmaQuasiconvexERealOn`, `IsSigmaStronglyQuasiconvexERealOn`, `IsSigmaQuasiconvexOn`, `IsSigmaStronglyQuasiconvexOn`); Definition 1.2 (`horizonConeAt`, `horizonCone`, `horizonConeAt_eq_horizonCone`); Theorem 1.3 (`convexOn_Icc_of_midpoint`, `apply_combo_le_of_midpoint_Icc`). |
| Section 2: The $\sigma$-strong quasiconvexity of norm functions (lines 161–484) | `Papers/arxiv_2605_25614/Norms.lean` | Lemma 2.1 (`strong_combo_Icc_zero_one_of_midpoint`); Proposition 2.2 (`isSigmaQuasiconvexOn_eight_mul_of_midpoint` for $\mu \ge 0$, `isSigmaStronglyQuasiconvexOn_eight_mul_of_midpoint` for $\mu > 0$, and $\mu = 0$ witness `not_isSigmaStronglyQuasiconvexOn_const_zero_closedBall_finTwo`); Lemma 2.3 (`isBounded_interval_of_isSigmaStronglyQuasiconvexOn_line`); Lemma 2.4 (`ray_subset_of_seq_tendsto`); Theorem 2.5 (`isBounded_of_isSigmaStronglyQuasiconvexOn_seminorm`); $(p - 1)$-strong midpoint convexity (`lpNorm_sq_midpoint_le`) and Corollary 2.6 (`exists_isSigmaStronglyQuasiconvexOn_lpNorm_iff_isBounded`). |
| Section 3, Part 1: Distance functions to half-planes and balls (lines 495–859) | `Papers/arxiv_2605_25614/DistanceBalls.lean` | Example 3.1 (`leftHalfPlane`, `halfPlaneTestBox`, `infDist_leftHalfPlane_eq_max`, `not_exists_isSigmaStronglyQuasiconvexOn_infDist_leftHalfPlane`); Proposition 3.2 (`infDist_closedBall_zero_combo_le_on_sphere`, `exists_sigma_infDist_closedBall_zero_combo_le_on_sphere`, `exists_isSigmaStronglyQuasiconvexOn_segment_closedBall_zero`, `infDist_closedBall_zero_sphere_and_disjoint_segment`); Example 3.4 (`not_exists_sigma_lpClosedBallZero_top_sphere_finTwo`); Remark 3.5 (`not_exists_sigma_infDist_closedBall_zero_of_mem`); Theorem 3.6 (`exists_bounded_nhds_isSigmaStronglyQuasiconvexOn_normDist_lpClosedBallZero`); Example 3.7 (`not_isSigmaStronglyQuasiconvexOn_of_nhds_lpClosedBallZero_one`, `not_exists_bounded_nhds_isSigmaStronglyQuasiconvexOn_lpClosedBallZero_one`). |
| Section 3, Part 2: Strongly convex sets and projection metric regularity (lines 862–1095) | `Papers/arxiv_2605_25614/StronglyConvex.lean` | Euclidean spindles (`spindleSet`) and Definition 3.8 (`IsVialStronglyConvex`, `IsVialStronglyConvex.convex`, `IsVialStronglyConvex.closedBall_combo_subset`); single-valued Euclidean projection (`euclideanProj`, `eq_euclideanProj_iff_inner_le_zero`); Theorem 3.9 (`infDist_combo_le_on_sphere_of_isVialStronglyConvex`, `exists_sigma_infDist_combo_le_on_sphere_of_isVialStronglyConvex`); Remark 3.10 (`euclideanProj_closedBall_zero_on_sphere`, `norm_euclideanProj_sub_closedBall_zero_on_sphere`, `infDist_combo_le_on_sphere_closedBall_zero`); Example 3.11 (`exists_pair_in_nhds_outside_unitBall_projection_eq`, `not_exists_pos_projection_lower_bound_on_nhds`). |
