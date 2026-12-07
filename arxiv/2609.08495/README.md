# Formalization of `arXiv:2609.08495`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A very short unified proof of Dar's conjecture and Log-Brunn--Minkowski in the plane*
- **Author(s)**: Dongmeng Xi (Department of Mathematics, Shanghai University)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.08495v1 (`arXiv:2609.08495v1`); arXiv math.MG (September 2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of every compiled definition, theorem,
corollary, calculation, and conjecture in `3line-proof-Dar_LBM-generalradii.tex`,
expressed on canonical `ConvexBody (EuclideanSpace ℝ (Fin n))` carriers and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external megatheorems.

Reusable background on relative radii, dilation position, and the planar relative Bonnesen
inequality is provided in the companion `PaperLib` modules
`PaperLib.Geometry.Convex.MixedVolume.RelativeRadii` and
`PaperLib.Geometry.Convex.MixedVolume.Bonnesen`.

Two minor source typos (a missing factor of $2$ in Eq. (1.4) and the implicit regime
$r \le 1 \le R$ in Eq. (1.6)) are repaired with formal counterexamples and complete downstream
proofs; see [Formalization Notes](#formalization-notes).

## Module Map

- `Papers/arxiv_2609_08495.lean`: top-level export importing all paper modules.
- `Papers/arxiv_2609_08495/Defs.lean`: scalar $L_p$-mean `lpMeanVal` and prefactor `lpPrefactor`
  for $p \in [-\infty, 0]$ (including continuity as $p \to 0^-$ and $p \to -\infty$), the $L_p$-mean
  body `lpMeanBody`, the log-combination `logCombinationBody`, Dar's maximal translated intersection
  volume `maxIntersectionVol`, and `IsParallelogramWithParallelSides`.
- `Papers/arxiv_2609_08495/MainTheorem.lean`: faithful three-step proof of Theorem 1.1
  (`main_lp_brunn_minkowski_fin_two`):
  - Step 1 (`lpRatio_le_max_endpoints`, `add_smul_le_lpRatio_smul_lpMeanBody`): quasiconvexity of
    $s \mapsto (s + \mu)/((1 + s^p)/2)^{1/p}$ and support-function bound on $K + \mu L$.
  - Step 2 (`mixedArea_lpMeanBody_le`, `sqrt_volume_mul_le_mixedArea`,
    `volumeReal_add_smul_le_sq_mul_lpMeanBody`): planar mixed-area upper bound and
    Aleksandrov--Fenchel lower bound.
  - Step 3 (`volumeReal_add_smul_ge_bonnesen`): Bonnesen lower bound for $|K + \mu L|$.
- `Papers/arxiv_2609_08495/EqualityCases.lean`: sufficient equality conditions in Theorem 1.1 for
  positive dilates (`main_lp_brunn_minkowski_eq_of_smul`, `main_lp_brunn_minkowski_eq_of_dilate`)
  and equal-area parallelograms with parallel sides at $\mu = 1$
  (`main_lp_brunn_minkowski_eq_of_parallelograms`, non-vacuity witness
  `exists_non_dilate_parallelograms_eq`).
- `Papers/arxiv_2609_08495/Corollaries.lean`:
  - Midpoint and full planar log-Brunn--Minkowski inequalities (`log_brunn_minkowski_half_fin_two`,
    `log_brunn_minkowski_fin_two`, with continuity `continuousOn_volumeReal_logCombinationBody`).
  - Alternative intersection inequality (`inter_volume_ge_min_fin_two` for $r \le 1 \le R$).
  - Planar Dar's inequality in dilation position (`dar_dilationPosition_fin_two`), attainment of
    $M(K, L)$ (`exists_eq_maxIntersectionVol`), and planar Dar's conjecture for arbitrary planar
    convex bodies with nonempty interiors (`dar_conjecture_fin_two`).
  - Formal counterexamples for the two minor source discrepancies
    (`erratum_bo1_literal_counterexample`, `erratum_kcl_unrestricted_counterexample_lt_one`,
    `erratum_kcl_unrestricted_counterexample_gt_one`).
- `Papers/arxiv_2609_08495/GeneralizedRadii.lean`: Section 3 generalized radii `generalizedRadii2`
  and `generalizedRadii3`, inclusion $[r, R] \subseteq \mathcal{B}_2(K, L)$
  (`Icc_relativeRadii_subset_generalizedRadii2`), volume expansion and lower bound for
  $(t_1, t_2) \in \mathcal{B}_3(K, L)$ (`volumeReal_add_ge_of_mem_generalizedRadii3`), nonemptiness
  of $\mathcal{B}_3(K, L)$ via Aleksandrov--Fenchel (`mem_generalizedRadii3_of_af`,
  `generalizedRadii3_nonempty`), the 3D conjecture `XiGeneralizedRadiiConjecture` and its
  implication for 3D midpoint Log-BM (`log_brunn_minkowski_half_fin_three_of_conjecture`), and the
  2D motivation (`motivation_fin_two_m1_ge`, `motivation_fin_two_mixedArea_chain`).

## Formalization Notes

Source file: `3line-proof-Dar_LBM-generalradii.tex` (`arXiv:2609.08495v1`).

Both items below are minor, cleanly repairable discrepancies; all main theorems and corollaries
(Theorem 1.1, planar Log-Brunn--Minkowski, planar Dar's conjecture, and all Section 3 results)
hold as intended and are proved in full.

### 1. Missing factor of $2$ in the planar relative Bonnesen display Eq. (1.4)

- **Location**: `3line-proof-Dar_LBM-generalradii.tex:189` (Eq. (1.4)).
- **Source statement**:
  $$V(K, L) \ge \frac{1}{t}|K| + t|L|, \qquad r \le t \le R.$$
- **Discrepancy**: The left-hand side omits the factor of $2$. At $K = L = B^2$ (unit disk in
  $\mathbb{R}^2$) and $t = 1$, we have $r = R = 1$ and $V(B^2, B^2) = |B^2| < 2|B^2| = |B^2|/1 + 1 \cdot |B^2|$.
- **Formal counterexample**: `Papers.arxiv_2609_08495.erratum_bo1_literal_counterexample`
  (`Papers/arxiv_2609_08495/Corollaries.lean`).
- **Repair**: The standard planar relative Bonnesen inequality is
  $$2 V(K, L) \ge \frac{1}{t}|K| + t|L|, \qquad r \le t \le R,$$
  which is what the paper itself uses immediately below in Eq. (1.5) (line 194) and in Step 3
  (lines 327–330). Proved in `ConvexBody.relative_bonnesen_fin_two`
  (`PaperLib/Geometry/Convex/MixedVolume/Bonnesen.lean`) and applied in
  `Papers.arxiv_2609_08495.volumeReal_add_smul_ge_bonnesen`.

### 2. Implicit regime $r \le 1 \le R$ in the alternative intersection inequality Eq. (1.6)

- **Location**: `3line-proof-Dar_LBM-generalradii.tex:204-207` (Eq. (1.6)) and line 272
  ("When $R \le 1$ or $r \ge 1$, Eq. (1.6) follows trivially.").
- **Source statement**: For planar convex bodies $K, L$ in dilation position,
  $$|K \cap L| \ge \min\left\{\frac{|K|}{R}, r|L|\right\}.$$
- **Discrepancy**: The inequality fails whenever $R < 1$ or $r > 1$ (notice that Theorem 1.1's
  second bullet at line 267 explicitly assumes $r < 1 < R$).
  - For $K = \frac{1}{2} B^2$ and $L = B^2$, the bodies are in dilation position with
    $r = R = \frac{1}{2} < 1$, and
    $|K \cap L| = |K| = \frac{1}{4}|B^2| < \frac{1}{2}|B^2| = \min\{|K|/R, r|L|\}$.
  - For $K = 2 B^2$ and $L = B^2$, the bodies are in dilation position with $r = R = 2 > 1$, and
    $|K \cap L| = |L| = |B^2| < 2|B^2| = \min\{|K|/R, r|L|\}$.
- **Formal counterexamples**: `Papers.arxiv_2609_08495.erratum_kcl_unrestricted_counterexample_lt_one`
  and `Papers.arxiv_2609_08495.erratum_kcl_unrestricted_counterexample_gt_one`
  (`Papers/arxiv_2609_08495/Corollaries.lean`).
- **Repair**:
  1. Eq. (1.6) holds under the sharp additional hypothesis $r \le 1 \le R$ (from Theorem 1.1 at
     $p = -\infty$ and $\mu = r(R-1)/(1-r)$ when $r < 1 < R$, and directly from $K \subseteq L$
     or $L \subseteq K$ when $R = 1$ or $r = 1$); proved in
     `Papers.arxiv_2609_08495.inter_volume_ge_min_fin_two`.
  2. When $R \le 1$ (so $K \subseteq L$ and $|K \cap L| = |K|$) or $r \ge 1$ (so $L \subseteq K$
     and $|K \cap L| = |L|$), the dilation-position Dar inequality Eq. (1.7) reduces directly
     to the planar Brunn--Minkowski inequality $|K + L|^{1/2} \ge |K|^{1/2} + |L|^{1/2}$. Thus both
     Eq. (1.7) (`Papers.arxiv_2609_08495.dar_dilationPosition_fin_two`) and planar Dar's
     conjecture Eq. (1.1) (`Papers.arxiv_2609_08495.dar_conjecture_fin_two`) hold
     unconditionally for all planar convex bodies with nonempty interiors.
