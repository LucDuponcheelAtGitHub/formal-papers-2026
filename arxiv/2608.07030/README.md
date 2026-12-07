# A short note on Meyers' theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. A. Perelmuter, *"A short note on Meyers' theorem"* (`arXiv:2608.07030`).

## Formalization Notes

One minor discrepancy is logged in Remark 1 (`MeyersImprove.tex`, line 81): the literal inequality
$\|\mathbf{T}\|_{p,p} \le 7p - 13$ fails for $1 < p < 2$ (disproved at $p = 3/2$ in
`Papers.arxiv_2608_07030.remark1_literal_bound_false`) and is repaired using
$p^* = \max(p, p/(p - 1))$.

Source: M. A. Perelmuter, *"A short note on Meyers' theorem"*, `arXiv:2608.07030`
(`MeyersImprove.tex`).

1. **Remark 1 (`MeyersImprove.tex`, line 81, `arXiv:2608.07030`) — missing $p^*$ (or $p \ge 2$ restriction) in $\|\mathbf{T}\|_{p,p} \le 7p - 13$**:
   - *Source statement*: Remark 1 states that combining $\|\mathbf{T}\|_{p,p} \le 6(p^* - 1)$ with the Riesz--Thorin theorem yields $\|\mathbf{T}\|_{p,p} \le 7p - 13$ (citing Iwaniec--Sbordone 2001, Lemma 9.1), without specifying $p \ge 2$ or writing $p^*$.
   - *Counterexample*: For $1 < p < 2$ (and in particular for $1 < p < 13/7$), the right-hand side $7p - 13$ is negative (e.g., at $p = 3/2$, $7(3/2) - 13 = -5/2 < 0 \le \|\mathbf{T}\|_{3/2,3/2}$), so the literal bound fails for all $d \ge 2$. Proved under standard Lean axioms in `Papers.arxiv_2608_07030.remark1_literal_bound_false`.
   - *Adjusted formulation*: Replacing $p$ by $p^* = \max(p, p/(p - 1))$ gives the duality-symmetric linear bound $7p^* - 13 = 7(p^* - 2) + 1$ (valid for all $1 < p < \infty$ and agreeing with $7p - 13$ on $[2, \infty)$), whose threshold $7p^* - 13 < (K + 1)/(K - 1)$ is algebraically equivalent to $p \in \bigl(\frac{14K - 12}{7K - 5}, \frac{14K - 12}{7K - 7}\bigr)$ (`Papers.arxiv_2608_07030.remark1_bound_lt_ellipticRatio_iff`; interpolation gap proved in `Papers.arxiv_2608_07030.remark1_gap_nonneg`).

## Source & Attribution

- **Title**: *A short note on Meyers' theorem*
- **Author(s)**: M. A. Perelmuter
- **Copyright**: Copyright © 2026 M. A. Perelmuter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07030 (`arXiv:2608.07030v1`, v1); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The abstract and Section 1 of `MeyersImprove.tex` (lines 30, 34--57) introduce the divergence-form
elliptic Dirichlet problem on open bounded $C^2$ domains $\Omega \subset \mathbb{R}^d$ ($d \ge 2$),
and line 59 reduces all subsequent definitions, operators, and arguments to the whole-space case
$\Omega = \mathbb{R}^d$ (*"For simplicity, below we will consider the case $\Omega = \mathbb{R}^d$,
but everything stated below easily extends to the case of domains with an appropriately smooth
boundary"*). Following the paper's $\Omega = \mathbb{R}^d$ reduction, this package formalizes the
definitions, conjectures, propositions, lemmas, remarks, and main theorem of `arXiv:2608.07030` in
the whole-space setting $\Omega = \mathbb{R}^d$ on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

- **Canonical carriers**:
  - Euclidean domain `EuclideanSpace ℝ (Fin d)` ($d \ge 2$) with Lebesgue measure `volume`.
  - $L^p$ Riesz transforms `MeasureTheory.rieszTransformLp` / `MeasureTheory.rieszTransformRealLp`
    extending `TauCeti.rieszTransform`, the vector and matrix Riesz tensor operators
    `MeasureTheory.rieszTensorVectorLp` and `MeasureTheory.rieszTensorMatrixLp` (with Frobenius norm
    on `EuclideanSpace ℝ (Fin d × Fin d)`), and the Riesz reflection
    `MeasureTheory.rieszReflectionLp` ($\mathbf{T} = \mathbf{I} + 2(\mathcal{R} \otimes \mathcal{R})$).
  - Whole-space Sobolev space `TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p`,
    measurable symmetric uniformly $K$-elliptic matrix fields
    `EllipticPDE.IsSymmetricUniformlyElliptic` (guarded by $K \ge 1$), weak divergence-form
    solutions `EllipticPDE.IsWeakDivSolution`, and whole-space Meyers exponents
    `EllipticPDE.IsMeyersExponent` (capturing $K \ge 1$, the uniform a priori $L^p$ gradient
    estimate, and $L^2 \to L^p$ higher integrability).

- **Scope notes**:
  - Proposition 1 (Eq. (5), quoting G. Cassese, `arXiv:2603.22431`, Proposition 4.1)
    is proved **unconditionally** under standard Lean axioms in
    `PaperLib.Analysis.HarmonicAnalysis.RieszMatrixBound`
    (`PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_opNorm_le`,
    `PaperLib.HarmonicAnalysis.rieszTensorMatrixSharpBound`) via backward heat-extension discrete
    Rademacher martingales, Wang's regularized Burkholder Hessian inequality, Plancherel's theorem,
    and $L^p$–$L^{p'}$ duality. Accordingly, `proposition1_rieszTensorMatrix_bound`,
    `casseseProposition41`, Proposition 2 (`proposition2_rieszTensorVector_bound`),
    `rieszTensorVectorComplex_bound`, `rieszReflection_triangle_bound`,
    `rieszReflectionComplex_triangle_bound`, Lemma 1 (`lemma1_rieszReflection_bound`), Remark 2
    (`remark2_rieszReflection_interpol_255`, `remark2_meyers_interval`), and headline Theorem 1
    (`theorem1_meyers_interval`, `theorem1_gradient_estimate`, `theorem1_higher_integrability`) are
    all proved **unconditionally** under standard Lean axioms.
  - The Iwaniec--Sbordone Meyers regularity criterion Eq. (4) (citing Iwaniec--Sbordone
    2001, Section 11), the $L^2$ isometry and involution properties of $\mathbf{T}$, Hilbert-space
    Riesz--Thorin interpolation, the calculus proof of Lemma 1, the Remark 1 interpolation gap and
    threshold equivalence, the strict interval improvement over Eq. (3), and the anisotropic
    non-vacuity witness are all proved unconditionally under standard Lean axioms.
  - Remark 1 is an expository historical remark in Section 1 summarizing how Iwaniec and Sbordone
    derived Eq. (3) from Bañuelos--Lindeman (1997). We formalize its underlying $L^2$--$L^7$
    interpolation gap inequality (`remark1_gap_nonneg`), the counterexample to the literal $7p - 13$
    formula on $(1, 2)$ (`remark1_literal_bound_false`), and the algebraic equivalence yielding
    Eq. (3) (`remark1_bound_lt_ellipticRatio_iff`) without axiomatizing or passing
    Bañuelos--Lindeman as a callback.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2608_07030.MeyersIntervalConjecture` (`EllipticPDE.MeyersIntervalConjecture`)
    and `Papers.arxiv_2608_07030.IwaniecSbordoneConjecture91`
    (`MeasureTheory.IwaniecSbordoneConjecture91`) — Conjectures 1 and 2 of `MeyersImprove.tex`,
    defined as `Prop` predicates (the latter used as an explicit hypothesis in
    `conjecture91_implies_optimal_meyers_inclusion`).

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib.Analysis.Interpolation.HilbertRieszThorinLp`: extension of Hilbert-space-valued
  Riesz--Thorin interpolation from simple functions to bounded $L^2$ and $L^p$ operators.
- `PaperLib.Analysis.HarmonicAnalysis.RieszTransformLp`: $L^p$ extensions of `TauCeti.rieszTransform`,
  real-valued $L^p$ Riesz transforms, duality, and `MeasureTheory.conjugateMax` ($p^*$).
- `PaperLib.Analysis.HarmonicAnalysis.RieszTensorReflection`: vector and matrix Riesz tensor
  operators, the Riesz reflection $\mathbf{T} = \mathbf{I} + 2(\mathcal{R} \otimes \mathcal{R})$,
  involution, $L^2$ isometry, duality, Riesz--Thorin log-convexity, and the canonical predicates
  `RieszTensorMatrixSharpBound` and `IwaniecSbordoneConjecture91`.
- `PaperLib.Analysis.HarmonicAnalysis.BurkholderRegularizedHessian`, `BurkholderWalkBound`:
  regularized Burkholder potential, Wang's Hessian inequality, Taylor discretization bounds, and
  the discrete Burkholder $L^p$ inequality for differentially subordinate Rademacher martingales.
- `PaperLib.Analysis.HarmonicAnalysis.RademacherWalk`, `HeatExtensionSchwartz`,
  `HeatWalkProcesses`, `HeatWalkMoments`, `HeatPairingLimit`, `HeatWalkPairing`: backward
  heat-extension martingales $(M_N, N_N)$, moment bounds, $L^r$ convergence, Plancherel pairing
  limits, and uniform spatial-tail estimates.
- `PaperLib.Analysis.HarmonicAnalysis.RieszMatrixBound`: unconditional proof of the sharp $L^p$
  matrix Riesz tensor bound $\lVert (\mathcal{R} \otimes \mathcal{R})_{M_d} \rVert_{L^p \to L^p}
  \le p^* - 1$ (`PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_opNorm_le` and
  `PaperLib.HarmonicAnalysis.rieszTensorMatrixSharpBound`) under standard Lean axioms.
- `PaperLib.Analysis.PDE.HarmonicLiouvilleLp`: $L^p$ Liouville theorem for weakly harmonic
  functions and spectral Cayley contraction estimates for symmetric $K$-elliptic matrices ($K \ge 1$).
- `PaperLib.Analysis.PDE.MeyersRegularity`: `IsSymmetricUniformlyElliptic`, `IsWeakDivSolution`,
  `IsMeyersExponent`, `MeyersIntervalConjecture`, action of $\mathbf{T}$ on weak gradients and
  weakly divergence-free fields, the whole-space Iwaniec--Sbordone Meyers regularity theorem, and
  an anisotropic non-vacuity witness.

### Paper Modules (`Papers/arxiv_2608_07030/`)

- `Papers.arxiv_2608_07030.RieszBounds`: Conjecture 2 (`IwaniecSbordoneConjecture91`),
  unconditional Proposition 1 (`proposition1_rieszTensorMatrix_bound`, `casseseProposition41`),
  unconditional Proposition 2 (`proposition2_rieszTensorVector_bound`), two-column isometric
  complexification (`rieszTensorVectorComplex_bound`), and triangle-inequality bounds
  (`rieszReflection_triangle_bound`, `rieszReflectionComplex_triangle_bound`).
- `Papers.arxiv_2608_07030.Interpolation`: the concavity/convexity and tangent-line calculus proof
  of Lemma 1 (`lemma1Gap`, `lemma1Gap_nonneg`, `rieszReflection_interpol_26_of_complex_bound`),
  Remark 1 interpolation gap and counterexample (`remark1_gap_nonneg`,
  `remark1_literal_bound_false`), and Remark 2
  (`remark2_rieszReflection_interpol_255_of_complex_bound`).
- `Papers.arxiv_2608_07030.MainResult`: Conjecture 1 (`MeyersIntervalConjecture`), $L^2$ isometry
  (`rieszReflection_L2_isometry`, `rieszReflection_opNorm_two`), Eq. (4)
  (`iwaniecSbordone_meyers_criterion`), unconditional Lemma 1 (`lemma1_rieszReflection_bound`),
  unconditional Theorem 1 (`theorem1_meyers_interval`, `theorem1_gradient_estimate`,
  `theorem1_higher_integrability`), Remark 1 threshold equivalence
  (`remark1_bound_lt_ellipticRatio_iff`), unconditional Remark 2 bounds and refinement
  (`remark2_rieszReflection_interpol_255`, `remark2_meyers_interval`,
  `remark2_interval_strict_improvement`), strict interval comparison
  (`perelmuter_interval_strict_improvement`), and non-vacuity (`exists_nontrivial_weakDivSolution`).
- `Papers.arxiv_2608_07030`: top-level export module.

## Paper-to-Lean Correspondence

| Paper item (`MeyersImprove.tex`) | Lean declaration (`Papers.arxiv_2608_07030`) |
| --- | --- |
| Conjecture 1 (Section 1, lines 48--50; $\Omega = \mathbb{R}^d$) | `MeyersIntervalConjecture` |
| $L^2$ isometry of $\mathbf{T}$ (Section 1, line 69) | `rieszReflection_L2_isometry`, `rieszReflection_opNorm_two` |
| Iwaniec--Sbordone criterion Eq. (4) (Section 1, lines 70--73) | `iwaniecSbordone_meyers_criterion` |
| Conjecture 2 (Section 1, lines 75--78) | `IwaniecSbordoneConjecture91`, `conjecture91_implies_optimal_meyers_inclusion` |
| Remark 1 & Eq. (3) (Section 1, lines 53--57, 79--83) | `remark1_gap_nonneg`, `remark1_literal_bound_false`, `remark1_bound_lt_ellipticRatio_iff` |
| Strict improvement over Eq. (3) (Section 1, line 84) | `perelmuter_interval_strict_improvement` |
| Theorem 1 (Section 2, lines 87--89; $\Omega = \mathbb{R}^d$) | `theorem1_meyers_interval`, `theorem1_gradient_estimate`, `theorem1_higher_integrability` |
| Proposition 1 / Eq. (5) (Section 2, lines 90--99) | `proposition1_rieszTensorMatrix_bound`, `casseseProposition41` |
| Proposition 2 / Eq. (6) (Section 2, lines 100--114) | `proposition2_rieszTensorVector_bound` |
| Triangle inequality (Section 2, lines 115--118) | `rieszReflection_triangle_bound`, `rieszReflectionComplex_triangle_bound` |
| Lemma 1 / Eq. (7) (Section 2, lines 120--154) | `lemma1Gap`, `lemma1Gap_nonneg`, `lemma1_rieszReflection_bound` |
| Remark 2 (Section 2, lines 155--157) | `remark2_rieszReflection_interpol_255`, `remark2_meyers_interval`, `remark2_interval_strict_improvement` |
| Non-vacuity witness | `exists_nontrivial_weakDivSolution` |
