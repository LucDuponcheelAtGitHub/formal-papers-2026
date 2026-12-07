# Extreme Points and Faces in the Moment Problem (`arXiv:2606.21391v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Didier Henrion, Martin Kružík, and Stephan Weis,
*"Extreme points and faces in the moment problem"* (`arXiv:2606.21391v1`).

## Source & Attribution

- **Title**: *Extreme points and faces in the moment problem*
- **Author(s)**: Didier Henrion, Martin Kružík, Stephan Weis
- **Copyright**: Copyright © 2026 Didier Henrion, Martin Kružík, Stephan Weis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.21391 (`arXiv:2606.21391v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and mathematical counterexamples across
Sections 2–4 of `arXiv:2606.21391v1` (Sections 1 and 5 are narrative overview and concluding
discussion) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero external megatheorem axioms and zero open-conjecture hypotheses. All paper-specific
declarations reside in `namespace Papers.arxiv_2606_21391` and are re-exported by
`Papers/arxiv_2606_21391.lean`.

## Section-to-Module Mapping

| Paper Section | Module(s) | Formalized Content |
|:--- |:--- |:--- |
| Section 2: *Extreme points under affine constraints* | `AffineConstraints.lean` | Minimal convex faces $F_K(x)$ (`minFace`), Alfsen's ray-extension characterization $F_K(x) = S_K(x)$ (`minFace_eq_rayExtSet`), Dubins' internal points (`IsDInternalPoint`, `isDInternalPoint_minFace`), and the injectivity criterion characterizing extreme points of affinely constrained convex sets (`mem_extremePoints_constraintSet_iff_injOn_minFace`). |
| Section 3: *Extreme points under finitely many affine constraints* | `Simplices.lean`, `FiniteConstraints.lean` | Linear compactness (`IsLinearlyCompact`), Kendall's finite-dimensional compactness theorem (`IsLinearlyCompact.isCompact_of_finiteDimensional`), $k$-neighborliness (`IsNeighborly`), Choquet simplices via Riesz lattice cones (`IsChoquetSimplex`) and $k$-simplices (`IsKSimplex`), facial permanence properties, the Weizsäcker–Winkler characterization (`affIndepConstraintSet`, `extremePoints_constraintSet_subset_affIndepConstraintSet`, `affIndepConstraintSet_subset_extremePoints_constraintSet`), and planar/compact sharpness counterexamples. |
| Section 4.1: *Extreme points under moment constraints* | `ProbabilitySimplex.lean`, `MomentExtremePoints.lean` | Probability simplex `probSimplex X` in `SignedMeasure X`, Yosida–Hewitt's theorem (`isChoquetSimplex_probSimplex`), two-valued extreme points and the co-countable counterexample on $\mathbb{R}$, countably generated / second-countable Dirac identification, increasing-net supremum faces (`isConvexFace_probSimplex_netSupremumFace`), Topsøe's theorem on $\tau$-smooth and Radon Borel probability measures (`extremePoints_tauSmoothProbSet_eq_pointMeasures`, `extremePoints_radonProbSet_eq_pointMeasures`), moment maps and integrable faces (`momentMap`, `integrableProbSet`, `momentConstraintSet`, `finMomentSet`, `affIndepMomentSet`), necessary and sufficient extreme-point characterizations, finitely atomic faces, and Karr's theorem (`extremePoints_momentConstraintSet_probSimplex_eq_of_compact_metric`). |
| Section 4.2: *Linear programs on measures* | `RichterTchakaloff.lean`, `MeasureLP.lean` | Measure-space Richter–Tchakaloff theorem without topological assumptions (`richter_tchakaloff_fin`, `exists_finAtomic_moment_and_erealMeasureIntegral_eq`), extended-real signed-measure integration (`erealIntegral`), generalized moment optimal values (`optVal`, `optValFin`, `optValAffIndep`, `optValExt`), Bauer's inequality on `finMomentSet`, equality $g(C) = g_{\mathrm{fin}}(C) = g_{\mathrm{ai}}(C) = g_{\mathrm{ext}}(C)$ when $P_1 \subseteq Q$ (`optVal_eq_optValFin_eq_optValAffIndep_eq_optValExt`), Weizsäcker–Winkler's Radon specialization (`optVal_radonProbSet_eq`), and both sharpness examples (open Bernoulli segment and Lebesgue-absolutely-continuous measures on $[0, 1]$). |
| Section 4.3: *Moment problems and convex envelopes* | `MatrixMinors.lean`, `ConvexEnvelopes.lean` | Epigraphical extended-real convexity (`IsExtendedConvex`), $p$-convexity and $p$-convex envelopes (`IsPConvex`, `pConvexEnvelope`, `convexHullFun`), $m \times n$ matrix minors (`matrixMinors` into $\mathbb{R}^{\binom{m+n}{m}-1}$) and polyconvexity (`IsPolyconvex`, `polyconvexEnvelope`), optimal value functions as $p$-convex envelopes (`isExtendedConvex_optValFin_singleton`, `pConvexEnvelope_eq_optValFin_singleton`), Rockafellar's $(d + 1)$-point convex-hull formulas, Dacorogna's $(d + 1)$-matrix representation (`polyconvexEnvelope_eq_sInf_fin_comb`), $\mathrm{ext}\,G(q) = G_{\mathrm{ai}}(q)$ on matrix space (`extremePoints_momentConstraintSet_probSimplex_matrixMinors_eq`), and the extreme-point and Borel moment-LP representations of the polyconvex envelope (`polyconvexEnvelope_eq_optVal_and_optValExt`). |
