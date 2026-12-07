# (In)finiteness of Slopes for Monge–Ampère Equations at Flat Boundary Pieces (`arXiv:2610.12165`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xin Nie, *(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces* (`arXiv:2610.12165v2`, math.AP, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

## Scope

Every definition, lemma, proposition, theorem, and corollary in `Infiniteness_of_slopes.tex` is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (Euclidean spaces `EuclideanSpace ℝ (Fin n)`, Lebesgue measure `volume`, Aleksandrov Monge–Ampère measure `TauCeti.mongeAmpereMeasure`, boundary subdifferentials `TauCeti.relSubdiff`, and unweighted Aleksandrov Dirichlet solutions `TauCeti.IsAlexandrovDirichletSolution`):

- **Theorem A**: For any bounded convex domain $\Omega \subset \mathbb{R}^n$ with a $d$-dimensional flat boundary piece $F \subset \partial\Omega$ ($0 \le d < n$) and affine hull $L = \mathrm{Aff}(F)$:
  1. (`theorem_A_part1`, plus `theorem_A_part1_d0` and `theorem_A_alpha_zero`) Any convex $u \in C(\overline{\Omega})$ vanishing on $F$ and satisfying $\det D^2 u \ge M \mathrm{dist}(\cdot, L)^\alpha$, $\det D^2 u \ge M \mathrm{dist}(\cdot, \partial\Omega)^\alpha$, or ($u < 0$ and $\det D^2 u \ge M (-u)^\alpha$) in $\Omega$ with $\alpha \le 2d - n$ and $M > 0$ has infinite slope at $F$.
  2. (`theorem_A_part2`, plus frontier-distance corollary `theorem_A_part2_frontier_dist`) When $\alpha \le 2d - 2n$ and $M > 0$, no convex $u \in C(\overline{\Omega})$ satisfies $\det D^2 u \ge M \mathrm{dist}(\cdot, L)^\alpha$ in $\Omega$.
- **Theorem B**: For any bounded convex domain $\Omega \subset \Gamma \subset \mathbb{R}^n$ inside an affine convex cone $\Gamma$ with $d$-dimensional ridge $L$ containing $x_0 \in \partial\Omega$:
  1. (`theorem_B_part1`, plus `theorem_B_part1_dist_subspace`, `theorem_B_part1_neg_u`, and codimension-one corollary `theorem_B_part1_frontier_dist_codim_one`) Any convex $u \in C(\overline{\Omega})$ vanishing on $\partial\Omega$ and satisfying $\det D^2 u \le M \mathrm{dist}(\cdot, L)^\alpha$ or ($u < 0$ and $\det D^2 u \le M (-u)^\alpha$) in $\Omega$ with $\alpha > 2d - n$ and $M > 0$ has finite slope at $x_0$.
  2. (`theorem_B_part2`, `theorem_B_part2_restrict`) For $\alpha > 2d - 2n$, $M > 0$, and any measurable $g : \Omega \to \mathbb{R}_{\ge 0}$ with $g(x) \le M \mathrm{dist}(x, L)^\alpha$ on $\Omega$, the Dirichlet problem $\det D^2 u = g$ in $\Omega$, $u|_{\partial\Omega} = 0$ admits a unique Aleksandrov Dirichlet solution $u \in C(\overline{\Omega})$.
- **Corollary C & Motivating Polytope Answer**: Sharp existence threshold $\alpha > 2d - 2n$ and sharp finite-slope threshold $\alpha > 2d - n$ for $\det D^2 u \asymp \mathrm{dist}(\cdot, L)^\alpha$ (`corollary_C_part1`) and for nonzero solutions of $\det D^2 u \asymp (-u)^\alpha$ (`corollary_C_part2`, `corollary_C`), together with the bounded convex polytope face characterization (`polytope_face_hasFiniteSlopeOn_iff`).
- **Explicit 3D unit-cube examples**: Concrete instantiations on the 3D open unit cube $\Omega = (0, 1)^3 \subset \mathbb{R}^3$ along its 1D edge $F = [0, 1] \times \{0\} \times \{0\}$ ($n = 3$, $d = 1$) at the critical exponents $\alpha = -1$, $\alpha = -4$, and $\alpha = 0$.

Purely expository remarks (historical literature survey, heuristic logarithmic expectations, and the open problem at the end of Section 5.2) are not theorem statements and are not formalized.

## Module Structure

- `Papers/arxiv_2610_12165.lean` — Top-level entry point importing all modules of `Papers.arxiv_2610_12165`.
- `Papers/arxiv_2610_12165/Defs.lean` — Bounded convex domains, flat boundary pieces, finite/infinite slopes, convex cones and ridges, affine isometric splittings, Monge–Ampère measure transport, and Lemma 3.5.
- `Papers/arxiv_2610_12165/Preliminaries.lean` — Section 2: Alexandrov maximum principle (Lemma 2.1), comparison principle (Lemma 2.2), Dirichlet existence (Lemma 2.3), Monge–Ampère stability (Lemma 2.4), Rockafellar uniform convergence (Lemma 2.5), Proposition 2.6, flat-piece slope propagation, and Lemma 2.9 (subcritical comparison principle).
- `Papers/arxiv_2610_12165/DirectionalDerivatives.lean` — Section 3: Remarks 3.2–3.3, Lemma 3.4, Proposition 3.1, and Proposition 3.7.
- `Papers/arxiv_2610_12165/InfiniteSlope.lean` — Section 3: Theorem A(1) for $d = 0$ and general $0 \le d < n$.
- `Papers/arxiv_2610_12165/Nonexistence.lean` — Section 4: Lemma 4.1, Theorem A(2), and its frontier-distance corollary.
- `Papers/arxiv_2610_12165/Barriers.lean` — Section 5.1: Lemma 5.1, Lemma 5.2, and Lemma 5.3.
- `Papers/arxiv_2610_12165/FiniteSlope.lean` — Section 5.2: Theorem B(1) (subspace-distance and negative-potential cases) and the codimension-one frontier-distance corollary.
- `Papers/arxiv_2610_12165/Existence.lean` — Section 5.3: Lemma 5.4 and Theorem B(2).
- `Papers/arxiv_2610_12165/MainResults.lean` — Section 1.2: combined `theorem_A`, `theorem_B`, `corollary_C`, `polytope_face_hasFiniteSlopeOn_iff`, and 3D unit-cube examples.

General reusable prerequisites developed alongside this formalization reside in `PaperLib.Analysis.Convex.RockafellarConvergence` (Rockafellar's Theorem 10.8 in finite dimensions) and `PaperLib.Analysis.PDE.AlexandrovDirichlet.ConvexData` (existence and stability of unweighted Aleksandrov Dirichlet solutions for convex-extendable boundary data on arbitrary bounded convex domains).

## Source & Attribution

- **Title**: *(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces*
- **Author(s)**: Xin Nie
- **Copyright**: Copyright © 2026 Xin Nie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12165 (`arXiv:2610.12165v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Xin Nie, *(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces* (`arXiv:2610.12165v2`, `Infiniteness_of_slopes.tex`).

All 19 compiled theorems, propositions, lemmas, and corollaries of the paper are formalized faithfully with no mathematical divergences. Minor formalization conventions include:

- **Dimension range**: Theorems A, B, and Corollary C are stated for all integers $0 \le d < n$, slightly generalizing the paper's standing assumption $n \ge 2$ to include $n = 1, d = 0$.
- **Domain-only measurability in Theorem B(2)**: Measurability of the density $g : \Omega \to \mathbb{R}_{\ge 0}$ is stated via `Measurable (Ω.domRestrict g)` so that values of $g$ outside $\Omega$ are unconstrained, matching the paper's formulation.
- **Two-cones estimate (Lemma 3.5)**: Formalized both unconditionally in `ℝ≥0∞` via `Metric.infEDist` (covering the case $\Gamma' = \mathbb{R}^n$) and in `ℝ` via `Metric.infDist` when $\Gamma' \ne \mathbb{R}^n$.
- **Linear algebra criteria (Lemma 5.1)**: Unnecessary symmetry or invertibility side conditions on matrix blocks are omitted where not required by the proof.
