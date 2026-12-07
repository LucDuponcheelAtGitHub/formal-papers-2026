# Splitting Six Points on the Riemann Sphere by Three Disjoint Discs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: Matvey Smirnov, *"Any six points on the Riemann sphere can be split into three pairs by a triple of disjoint discs"*, `arXiv:2604.00351` (`2026-04-01`, `Kukumber_4.tex`).

### 1. Note

#### 1.1 Lemma 4.3 `(ii)` (`\label{lemConvexHullDescription}`, lines 381 and 394–396)

**Printed statement.** For closed discs $F_j = c_j + r_j \overline{\mathbb{D}}$ ($r_1, r_2 > 0$), $c(t) = t c_1 + (1 - t) c_2$, and $r(t) = t r_1 + (1 - t) r_2$, Lemma 4.3 `(ii)` writes the tangency condition on $\partial \operatorname{conv}(F_1 \cup F_2) \setminus (F_1 \cup F_2)$ as
$$\mathrm{Re}(a(c_1 - c_2)) = r_2 - r_1$$
for $z = c(t) + r(t) a$ with $t \in (0, 1)$ and $|a| = 1$ (and differentiates $f(t) = |z - c(t)|^2 - r(t)^2$ in line 394 to the same unconjugated real part).

**Discrepancy.** Because the inner product on $\mathbb{C} \cong \mathbb{R}^2$ is $\langle u, v \rangle = \mathrm{Re}(\overline{u} v) = \mathrm{Re}(u \overline{v})$ rather than $\mathrm{Re}(u v)$, the derivative identity is
$$f'(t_0) = 2\bigl(\mathrm{Re}(\overline{a}(c_1 - c_2)) + (r_1 - r_2)\bigr)\,r(t_0),$$
so the tangency condition requires $\mathrm{Re}(\overline{a}(c_1 - c_2)) = r_2 - r_1$ (equivalently $\mathrm{Re}(a(\overline{c_1 - c_2})) = r_2 - r_1$). When $(c_1 - c_2) \notin \mathbb{R}$, the unconjugated equation fails.

**Lean counterexample and repair (`ConvexHullDiscs.lean`).**
- Counterexample: [`erratum1_lemConvexHullDescription_counterexample`](Papers/arxiv_2604_00351/ConvexHullDiscs.lean) takes $c_1 = 0$, $r_1 = 1$, $c_2 = 3i$, $r_2 = 2$, and the frontier point $z = \sqrt{2} + i \in \partial \operatorname{conv}(F_1 \cup F_2) \setminus (F_1 \cup F_2)$, proving that no $t \in (0, 1)$ and unit complex number $a$ satisfy $z = c(t) + r(t) a$ and $\mathrm{Re}(a(c_1 - c_2)) = r_2 - r_1$.
- Repair: [`lemConvexHullDescription_ii`](Papers/arxiv_2604_00351/ConvexHullDiscs.lean) establishes the boundary parameterization with `(conj a * (c₁ - c₂)).re = r₂ - r₁`, and [`lemConvexHullDescription_ii_of_im_eq_zero`](Papers/arxiv_2604_00351/ConvexHullDiscs.lean) recovers the unconjugated formula in the case `(c₁ - c₂).im = 0` used in Lemma 5.6.

---

#### 1.2 Lemma 4.7 (`\label{lemCriterionForDiscOOnDiameter}`, line 442)

**Printed statement.** For $z_1, z_2, z_3 \in \mathbb{C}$, Lemma 4.7 states:
$$z_3 \in F(z_1, z_2) \iff \mathrm{Re}\bigl((z_3 - z_1)(\overline{z_3} - \overline{z_2})\bigr) > 0.$$

**Discrepancy.** Since
$$\left|z_3 - \frac{z_1 + z_2}{2}\right|^2 - \left|\frac{z_1 - z_2}{2}\right|^2 = \mathrm{Re}\bigl((z_3 - z_1)(\overline{z_3} - \overline{z_2})\bigr),$$
the right-hand side is strictly positive if and only if $z_3 \notin F(z_1, z_2)$, and nonpositive ($\le 0$) if and only if $z_3 \in F(z_1, z_2)$. Both the proof at line 447 (`0 \notin F(1, z_2)`) and the downstream applications in Lemmas 4.8 and 4.9 use the corrected direction.

**Lean counterexample and repair (`DiameterDiscs.lean`).**
- Counterexample: [`erratum2_lemCriterionForDiscOOnDiameter_counterexample`](Papers/arxiv_2604_00351/DiameterDiscs.lean) shows $0 \in \mathrm{diamDisc}(-1, 1)$ while $\mathrm{Re}((0 - (-1))(\overline{0} - \overline{1})) = -1 \le 0$.
- Repair: [`mem_diamDisc_iff`](Papers/arxiv_2604_00351/DiameterDiscs.lean) (`z₃ ∈ diamDisc z₁ z₂ ↔ ((z₃ - z₁) * (conj z₃ - conj z₂)).re ≤ 0`) and [`notMem_diamDisc_iff`](Papers/arxiv_2604_00351/DiameterDiscs.lean) (`z₃ ∉ diamDisc z₁ z₂ ↔ 0 < ((z₃ - z₁) * (conj z₃ - conj z₂)).re`).

### 2. Proof-Step Discrepancies (Statements Hold as Printed)

The following intermediate expressions or inequalities in the proofs of `Kukumber_4.tex` do not hold as written; in each case the lemma statement itself is true and is proved in the formalization by valid arguments.

#### 2.1 Lemma 5.3 `(i)` proof (lines 659–671 and 696)

- At line 659, for $\alpha \in [q(r), \pi - q(r)]$ and $\beta \in [q(\rho), \pi - q(\rho)]$, the paper writes $\cos(\alpha - \beta) \ge \cos(q(r) + q(\rho))$, omitting the minus sign in $\cos(\pi - (q(r) + q(\rho))) = -\cos(q(r) + q(\rho))$. Substituting the unnegated bound into lines 667–670 produces the printed function $f(t)$ whose value at $r = 2$ and $t = 10 - r^2 = 6$ is $16$ rather than $4$, witnessed by [`lemPropertiesOfIntersectingCirclesInvolved_printed_f_witness`](Papers/arxiv_2604_00351/IntersectingDiscs.lean). (Line 696 also prints $\tilde h(r, \delta) \le \tilde h(r, 1)$ where $\ge$ is intended from the preceding line.)
- The statement of Lemma 5.3 holds as printed and is proved in [`IntersectingDiscs.lean`](Papers/arxiv_2604_00351/IntersectingDiscs.lean) (`lemPropertiesOfIntersectingCirclesInvolved_i`, `_re_bound`, and `_ii`).

#### 2.2 Lemma 5.6 proof (lines 877 and 912)

- At line 877, on the parameter region $P = \{(c, r) : 1 \le r < \sqrt{2},\; 0 < c \le r + 1,\; c^2 - (\sqrt{3} - r)^2 > 2\}$, the proof asserts $c \ge 3 - r^2$ and deduces $\mathrm{Re}(a(c, r)) \le 1/(1 + \sqrt{3})$. Both inequalities fail at $(c, r) = (8/5, 1) \in P$ ($8/5 < 2 = 3 - 1^2$), witnessed by [`lemNotInConvIfIntersects_line877_witness`](Papers/arxiv_2604_00351/ConvCoveringBound.lean).
- At line 912, the proof asserts $\mathrm{Re}(a(c, r)) \ge \mathrm{Re}(b(c, r))$ across $P$; this fails at $(c, r) = (2, 1) \in P$, where $(\sqrt{3} - 1)/2 < (3 + 4 - 1)/(4\sqrt{3}) = \sqrt{3}/2$, witnessed by [`lemNotInConvIfIntersects_line912_witness`](Papers/arxiv_2604_00351/ConvCoveringBound.lean).
- The proof of Lemma 5.6 also contains routine typesetting slips ($r^3$ for $r^2$ in lines 827, 835, 853 and $\mathrm{Re}(z) \ge 0$ for $\mathrm{Im}(z) \ge 0$ in line 859); the lemma statement itself holds across all of $P$ and is proved without these intermediate inequalities in [`lemNotInConvIfIntersects`](Papers/arxiv_2604_00351/ConvCoveringBound.lean).

#### 2.3 Lemma 5.8 proof (line 980)

- At line 980, the numerator $(3 + 2\sqrt{3}) - (1 + \sqrt{3})(2 + 2\sqrt{3})$ equals $-5 - 2\sqrt{3}$, so the displayed quotient evaluates to $-1$ rather than $1$, witnessed by [`lemIfSqrt3AndNotSplittableByAStripThenHalfPlane_line980_witness`](Papers/arxiv_2604_00351/SqrtThreeCase.lean). The value $-1$ is what is needed in line 982 to apply Lemma 3.8.

## Source & Attribution

- **Title**: *Any six points on the Riemann sphere can be split into three pairs by a triple of disjoint discs*
- **Author(s)**: Matvey Smirnov
- **Copyright**: Copyright © 2026 Matvey Smirnov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00351 (`arXiv:2604.00351v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Matvey Smirnov, *"Any six points on the Riemann sphere can be split into three pairs by a triple of disjoint discs"*, `arXiv:2604.00351` (`2026-04-01`, `Kukumber_4.tex`), in Lean 4 under `namespace Papers.arxiv_2604_00351`.

All formalizable definitions, lemmas, propositions, and main theorems (Theorems 1.1–1.3 and every Section 2–5 auxiliary lemma and proposition) are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`s and zero custom axioms. Two statement discrepancies in the source text (Lemma 4.3 `(ii)` and Lemma 4.7) are documented with compiling counterexamples and amended statements in `## Formalization Notes`, alongside formal witnesses for intermediate proof-step arithmetic/inequality discrepancies in Lemmas 5.3 `(i)`, 5.6, and 5.8 whose lemma statements hold as printed.

## Carriers and Dependencies

The formalization uses canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:
- The Riemann sphere is modeled by `OnePoint ℂ` (`Mathlib`), with Möbius transformations acting via `GL (Fin 2) ℂ` (`TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius`) and triple transitivity via `OnePoint.exists_smul_zero_one_infty_eq` (`TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity`).
- The Euclidean 2-sphere `S² ⊂ ℝ³` is modeled by `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, linked to `OnePoint ℂ` via `OnePoint.homeomorphSphere` (`TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere`) and spherical caps `Metric.closedSphericalCap` / `Metric.openSphericalCap` (`PaperLib.Geometry.Sphere.Cap`).
- Convex hulls and separation use `convexHull ℝ` and `geometric_hahn_banach_closed_point` (`Mathlib`), and circle rotations use `Circle` (`Mathlib`).

## Section-to-Module Map

| Source section | Contents | Lean module |
|:--- |:--- |:--- |
| Barrel | Public exports for all paper modules | [`Papers/arxiv_2604_00351.lean`](Papers/arxiv_2604_00351/) |
| Section 1 | Unit discs, Möbius discs, quadratic circline regions, 3-case Euclidean classification | [`Discs.lean`](Papers/arxiv_2604_00351/Discs.lean) |
| Section 1 | `S²` spherical cap & chordal ball correspondence, open-disc thickening, conjugation symmetry | [`SphereCorrespondence.lean`](Papers/arxiv_2604_00351/SphereCorrespondence.lean) |
| Sections 2–4 | `IsSplittable`, `lemProjectiveInvarianceSplittable`, `omegaSet`, `IsDistinguished`, `propReductionToSharp`, `lemFinishingSplitting`, `IsSplittableByStrip`, `halfStrip`, `ApproxCollinear`, `diamDisc`, `IsWellSeparatedFromZero` | [`Defs.lean`](Papers/arxiv_2604_00351/Defs.lean) |
| Section 3 | `propSplittingIfAsterisk`, `lemArcsin_i`, `lemArcsin_ii`, `lemIfLargeImaginaryOppositeSignsThenNotApprox` | [`StripSplitting.lean`](Papers/arxiv_2604_00351/StripSplitting.lean) |
| Section 3 | `lemIfNotAsteriskThenNoOppositeStrips` (angular measure bound & intersecting segment criterion) | [`StripCovering.lean`](Papers/arxiv_2604_00351/StripCovering.lean) |
| Section 3 | `propIfSharpNotAsteriskThenStrips`, `propIfSharpNotAsteriskThenCases` | [`StripCases.lean`](Papers/arxiv_2604_00351/StripCases.lean) |
| Sections 4–5 | `lemConvexHullDescription_i`, `lemConvexHullDescription_ii` (+ `erratum1_lemConvexHullDescription_counterexample`), `lemBiggestDoesNotBelongToConvexHull`, `lemConvexCovering` | [`ConvexHullDiscs.lean`](Papers/arxiv_2604_00351/ConvexHullDiscs.lean) |
| Section 4 | `lemComparisonInStrip`, `lemEqualImagPartsInStrip`, `mem_diamDisc_iff`, `notMem_diamDisc_iff` (+ `erratum2_lemCriterionForDiscOOnDiameter_counterexample`), `lemInSameStrip`, `lemLargestNotInTheSameStrip` | [`DiameterDiscs.lean`](Papers/arxiv_2604_00351/DiameterDiscs.lean) |
| Section 4 | `lemDeformedCircleInImpersandCase` | [`DeformedDisc.lean`](Papers/arxiv_2604_00351/DeformedDisc.lean) |
| Section 4 | `lemIfSharpAndImpersandPartialThenSplittable_i`, `_ii`, `propIfWellSeparatedThenSplittable` | [`WellSeparated.lean`](Papers/arxiv_2604_00351/WellSeparated.lean) |
| Section 5 | `lemIfSqrt3AndNotSplittableByAStripThenHalfPlane`, `triRot`, `splittable_embedWithPmOneInfty_of_sqrt3I_mem`, `splittable_embedWithPmOneInfty_of_neg_sqrt3I_mem`, line-980 witness | [`SqrtThreeCase.lean`](Papers/arxiv_2604_00351/SqrtThreeCase.lean) |
| Section 5 | `lemPropertiesOfIntersectingCirclesBasic_i`–`_iv`, `lemAnglesOfSmallAbsoluteValuesOutsideOmega`, `lemPropertiesOfIntersectingCirclesInvolved_i`, `_re_bound`, `_ii`, printed-`f` witness | [`IntersectingDiscs.lean`](Papers/arxiv_2604_00351/IntersectingDiscs.lean) |
| Section 5 | `discFPlus`, `discFMinus`, `lemDeformedUnitCircle` | [`DeformedUnitCircle.lean`](Papers/arxiv_2604_00351/DeformedUnitCircle.lean) |
| Section 5 | `lemNotInConvIfIntersects`, line-877 and line-912 witnesses | [`ConvCoveringBound.lean`](Papers/arxiv_2604_00351/ConvCoveringBound.lean) |
| Sections 1 & 5 | `propIfNotSqrt3ThenSplittable`, `thMain`, `thMainAlt`, `thMainAltAlt_closed`, `thMainAltAlt_open`, non-vacuity examples | [`MainTheorem.lean`](Papers/arxiv_2604_00351/MainTheorem.lean) |
