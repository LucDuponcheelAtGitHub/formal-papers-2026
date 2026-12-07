# On Fixed Point Results in Metric Spaces for Large Triangle-Perimeter Contractions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ovidiu Popescu**, *On fixed point results in metric spaces for large triangle-perimeter contractions* (`arXiv:2605.13147v1`).

## Formalization Notes

The following statement discrepancies and formalization notes were recorded while formalizing the compiled LaTeX source (`Large_triangles.tex`) of Ovidiu Popescu, *On fixed point results in metric spaces for large triangle-perimeter contractions* (`arXiv:2605.13147v1`, posted 2026-05-13). None alters the validity of Popescu's main fixed-point theorem, uniqueness remark, or separating example in Section 3.

### 1. Parenthetical Characterization of Prime-Period-2 Exclusion in Theorem 2.2

- **Source location**: `arXiv:2605.13147v1`, Section 2, Theorem 2.2 (`Large_triangles.tex`, line 140).
- **Note**: In recalling Petrov's theorem, the condition *"has no periodic points of prime period $2$"* is glossed parenthetically as `(i.e. T^2 x ≠ x, for every x ∈ X)`. Taken literally, $\forall x \in X,\; T^2 x \neq x$ also rules out fixed points (since $T p = p$ implies $T^2 p = p$), whereas excluding periodic points of prime (minimal) period $2$ means $\forall x \in X,\; T^2 x = x \implies T x = x$ (`Function.minimalPeriod T x ≠ 2`, consistent with how the condition is applied in the proof of Theorem 3.1 on line 222).
- **Lean witness**: `Papers.arxiv_2605_13147.not_exists_isTrianglePerimeterContraction_forall_iterate_two_ne` (`Papers/arxiv_2605_13147/Preliminaries.lean`) proves that on any complete metric space $X$ satisfying `3 ≤ ENat.card X`, no triangle-perimeter contraction can satisfy $\forall x \in X,\; T^{[2]}(x) \neq x$.
- **Formalized statement**: `Papers.arxiv_2605_13147.petrov_exists_isFixedPt_and_ncard_le_two` formalizes Theorem 2.2 using `∀ x : X, Function.minimalPeriod T x ≠ 2`.

### 2. Unbound Parameter in Clause (i) and Pairwise Distinctness in Clause (ii) of Definition 2.3

- **Source location**: `arXiv:2605.13147v1`, Section 2, Definition 2.3 (`\label{largeP}`, `Large_triangles.tex`, lines 145–155) and Remark 2.2 (lines 157–159).
- **Note**:
  1. Clause (i) of Definition 2.3 is printed as *"for all pairwise distinct points $x, y, z \in X$, $P(Tx, Ty, Tz) \le \alpha P(x, y, z)$"* with an unquantified symbol $\alpha$, whereas Remark 2.2 (line 158) and every invocation of clause (i) in Section 3 (lines 222–223, 240–242, 265–268, 271–272) state and use the strict perimeter decrease $P(Tx, Ty, Tz) < P(x, y, z)$ for pairwise distinct $x, y, z \in X$.
  2. Clause (ii) of Definition 2.3 omits repeating from clause (i) that $x, y, z \in X$ are pairwise distinct. If clause (ii) is required for arbitrary (possibly coinciding) triples $x, y, z \in X$, setting $z = y$ gives $2 d(Tx, Ty) = P(Tx, Ty, Ty) \le \delta(\varepsilon) P(x, y, y) = 2 \delta(\varepsilon) d(x, y)$ whenever $d(x, y) \ge \varepsilon$, forcing every such mapping to be a Burton large contraction and contradicting Remark 2.4 (`natHalfFloorMap`), Example 3.1 (`mesmouliCounterexampleMap`), and Example 3.2 (`popescuSepMap`).
- **Lean witness**: `Papers.arxiv_2605_13147.isLargeContraction_of_unrestricted_max_dist_bound` (`Papers/arxiv_2605_13147/Preliminaries.lean`) proves on any metric space (including spaces with `3 ≤ ENat.card X` such as `ℕ` and `popescuSepSet`) that imposing clause (ii) without pairwise distinctness implies `IsLargeContraction T`, whereas `not_isLargeContraction_natHalfFloorMap` and `not_isLargeContraction_popescuSepMap` show that `natHalfFloorMap` and `popescuSepMap` are not Burton large contractions.
- **Amended definition**: `Papers.arxiv_2605_13147.IsLargeTrianglePerimeterContraction` (`Papers/arxiv_2605_13147/Preliminaries.lean`) states strict inequality $P(Tx, Ty, Tz) < P(x, y, z)$ in clause (i) and quantifies clause (ii) over pairwise distinct triples $x, y, z \in X$, matching Remark 2.2 (`isLargeTrianglePerimeterContraction_iff_forall_pos_exists_delta`) and all results in Section 3.

### 3. Quoted Literature Claims Refuted Within the Paper (Theorem 2.3 and Example 2.2)

- **Source location**: `arXiv:2605.13147v1`, Section 2, Theorem 2.3 (`Large_triangles.tex`, lines 163–167) and Example 2.2 (`\label{Ex2.2}`, lines 180–183).
- **Note**: Section 2 reproduces two claims from M. B. Mesmouli, L. F. Iambor, and T. S. Hassan (*Mathematics* 2026, 14, 457) specifically in order to refute them:
  1. Theorem 2.3 states that every large triangle-perimeter contraction with a bounded orbit on a complete metric space ($|X| \ge 3$) has a unique fixed point; Popescu notes on line 161 that this fails without an auxiliary condition and disproves it in Example 3.1 (lines 205–209).
  2. Example 2.2 quotes the claim that $T(n) = \lfloor n / 2 \rfloor$ on $\mathbb{N}_0$ fails Petrov's uniform triangle-perimeter contraction condition; Popescu disproves this in Remark 2.4 (lines 188–197) by showing $P(Tm, Tn, Tp) \le \frac{3}{4} P(m, n, p)$ for all pairwise distinct $m, n, p \in \mathbb{N}_0$.
- **Lean witnesses**: `Papers.arxiv_2605_13147.not_forall_mesmouli_exists_isFixedPt` and `Papers.arxiv_2605_13147.not_forall_mesmouli_fixed_point_claim` (`Papers/arxiv_2605_13147/MainResult.lean`) refute Theorem 2.3 on `threePointRealSet`, and `Papers.arxiv_2605_13147.isTrianglePerimeterContractionWith_natHalfFloorMap` (`Papers/arxiv_2605_13147/Preliminaries.lean`) proves the uniform constant $3 / 4$ on `ℕ`.

### 4. Equality Signs in Displayed Upper-Bound Chains in Example 3.2, Item 3

- **Source location**: `arXiv:2605.13147v1`, Section 3, Example 3.2, Item 3 (`Large_triangles.tex`, lines 306, 310, 314, and 317).
- **Note**: In the four subcases where at least one vertex lies in $\{4n, 4n + 1 : n \ge 1\}$, after noting $d(Tx, Ty) < 1$, $d(Ty, Tz) < 1$, and $d(Tx, Tz) < 1$ (so $P(Tx, Ty, Tz) < 3$, and in the last two subcases also $P(x, y, z) \ge 8$), the displayed formulas print `=` in place of `<`:
  $$\frac{P(Tx, Ty, Tz)}{P(x, y, z)} = \frac{3}{8n - 2x} \le \frac{1}{2}, \qquad \frac{P(Tx, Ty, Tz)}{P(x, y, z)} = \frac{3}{8n + 2 - 2x} \le \frac{1}{2}, \qquad \frac{P(Tx, Ty, Tz)}{P(x, y, z)} = \frac{3}{8} < \frac{1}{2}.$$
  For instance, at $x = 0$, $y = 1$, $z = 4$ ($n = 1$), $T(0) = 0$, $T(1) = 1 / 2$, and $T(4) = 0$, so $P(T0, T1, T4) / P(0, 1, 4) = 1 / 8 < 3 / 8$.
- **Amended statements**: `ratio_popescuSepMap_lt_of_le_one_eq_four_mul`, `ratio_popescuSepMap_lt_of_le_one_eq_four_mul_add_one`, `ratio_popescuSepMap_lt_of_le_one_mem_tail`, and `ratio_popescuSepMap_lt_of_mem_tail` (`Papers/arxiv_2605_13147/SeparatingExample.lean`) prove the strict `<` inequalities and the resulting $\le 1 / 2$ contraction bound used in `isLargeTrianglePerimeterContraction_popescuSepMap`.

## Source & Attribution

- **Title**: *On fixed point results in metric spaces for large triangle-perimeter contractions*
- **Author(s)**: Ovidiu Popescu (Faculty of Mathematics and Computer Science, Transilvania University of Brașov)
- **Copyright**: Copyright © 2026 Ovidiu Popescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13147 (`arXiv:2605.13147v1`, posted 2026-05-13); arXiv `math.DS` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2605_13147.lean` and `Papers/arxiv_2605_13147/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2605.13147v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark, example, counterexample, and theorem in `arXiv:2605.13147v1` is formalized and proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems, no unproven conjecture assumptions, and no unformalized sections:

- **Burton's large contractions and Petrov's triangle-perimeter contractions (Section 2)**:
  - Burton's definition of large contractions (`IsLargeContraction`), equivalence with the away-from-zero contraction modulus condition alone on metric spaces (`isLargeContraction_iff_forall_pos_exists_delta`), and Burton's fixed-point theorem for bounded Picard orbits on complete metric spaces (`IsLargeContraction.existsUnique_isFixedPt_of_bdd_orbit`).
  - Petrov's fixed-point theorem on complete metric spaces satisfying `3 ≤ ENat.card X` (`petrov_exists_isFixedPt_and_ncard_le_two`), built on the metric triangle perimeter functional `trianglePerimeter` and `IsTrianglePerimeterContraction` from `PaperLib.Topology.FixedPoint.TrianglePerimeter`.
  - Large triangle-perimeter contractions (`IsLargeTrianglePerimeterContraction`), equivalence with condition (ii) alone on metric spaces (`isLargeTrianglePerimeterContraction_iff_forall_pos_exists_delta`), inclusion of both Burton's large contractions and Petrov's uniform triangle-perimeter contractions, and analysis of the two examples $T(x) = x / (1 + x)$ on $[0, 1)$ (`mesmouliIcoMap`) and $T(n) = \lfloor n / 2 \rfloor$ on $\mathbb{N}$ (`natHalfFloorMap`).
- **Counterexample, Popescu's main fixed-point theorem, and uniqueness criterion (Section 3)**:
  - Complete three-point metric subspace $X = \{0, 1, 2\} \subset \mathbb{R}$ (`threePointRealSet`) and self-map $T(0) = 1$, $T(1) = 0$, $T(2) = 1$ (`mesmouliCounterexampleMap`), refuting the unconditioned fixed-point claim of Mesmouli, Iambor, and Hassan (2026) (`not_forall_mesmouli_exists_isFixedPt`, `not_forall_mesmouli_fixed_point_claim`).
  - Popescu's main fixed-point theorem (`IsLargeTrianglePerimeterContraction.exists_isFixedPt_and_ncard_le_two`) and its four-step proof: strict decrease of consecutive iterate triangle perimeters and orbit injectivity (`strictAnti_trianglePerimeter_iterate`, `injective_iterate_of_not_isFixedPt`), Cauchy convergence of bounded Picard orbits (`cauchySeq_iterate_of_bdd_orbit`), the fixed-point property of orbit limits (`isFixedPt_of_tendsto_iterate`), and the sharp cardinality bound $|\mathrm{Fix}(T)| \le 2$ (`ncard_fixedPoints_le_two`, `exists_complete_isLargeTrianglePerimeterContraction_two_fixedPoints`).
  - Fixed-point uniqueness whenever a Picard orbit converges to $x^*$ while avoiding $x^*$ at every step (`IsLargeTrianglePerimeterContraction.existsUnique_isFixedPt_of_tendsto_iterate_ne`).
- **Separating space and strict broadness over Burton and Petrov (Section 3 & Section 4)**:
  - Complete metric subspace $X = [0, 1] \cup \{4n, 4n + 1 : n \ge 1\} \subseteq \mathbb{R}$ (`popescuSepSet`) and piecewise self-map `popescuSepMap`, proving `isLargeTrianglePerimeterContraction_popescuSepMap`, `not_isLargeContraction_popescuSepMap`, `not_isTrianglePerimeterContraction_popescuSepMap`, and `exists_complete_largeTrianglePerimeter_not_large_not_petrov`, together with direct instantiations of Popescu's main fixed-point theorem and uniqueness criterion (`popescuSepMap_exists_isFixedPt_and_ncard_le_two`, `popescuSepMap_existsUnique_isFixedPt`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2605.13147v1`) | Lean Module | Key Declarations (in `Papers.arxiv_2605_13147`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2605_13147.lean` | Re-exports all three paper modules below |
| §1 Introduction & §2 Preliminaries (Defs. 2.1–2.3, Thms. 2.1–2.2, Rems. 2.1–2.4, Exs. 2.1–2.2) | `Papers/arxiv_2605_13147/Preliminaries.lean` | `IsLargeContraction`, `isLargeContraction_iff_forall_pos_exists_delta`, `IsLargeContraction.existsUnique_isFixedPt_of_bdd_orbit`, `petrov_exists_isFixedPt_and_ncard_le_two`, `IsLargeTrianglePerimeterContraction`, `isLargeTrianglePerimeterContraction_iff_forall_pos_exists_delta`, `IsLargeContraction.isLargeTrianglePerimeterContraction`, `mesmouliIcoMap`, `isLargeContraction_mesmouliIcoMap`, `natHalfFloorMap`, `isTrianglePerimeterContractionWith_natHalfFloorMap` |
| §2 Quoted Thm. 2.3 & §3 Main result (Ex. 3.1, Thm. 3.1, Rem. 3.1) | `Papers/arxiv_2605_13147/MainResult.lean` | `threePointRealSet`, `mesmouliCounterexampleMap`, `not_forall_mesmouli_exists_isFixedPt`, `not_forall_mesmouli_fixed_point_claim`, `IsLargeTrianglePerimeterContraction.cauchySeq_iterate_of_bdd_orbit`, `IsLargeTrianglePerimeterContraction.isFixedPt_of_tendsto_iterate`, `IsLargeTrianglePerimeterContraction.exists_isFixedPt_and_ncard_le_two`, `IsLargeTrianglePerimeterContraction.existsUnique_isFixedPt_of_tendsto_iterate_ne` |
| §3 Separating example (Ex. 3.2) & §4 Conclusions | `Papers/arxiv_2605_13147/SeparatingExample.lean` | `popescuSepSet`, `popescuSepMap`, `popescuSepDelta`, `not_isLargeContraction_popescuSepMap`, `not_isTrianglePerimeterContraction_popescuSepMap`, `isLargeTrianglePerimeterContraction_popescuSepMap`, `exists_complete_largeTrianglePerimeter_not_large_not_petrov`, `popescuSepMap_exists_isFixedPt_and_ncard_le_two`, `popescuSepMap_existsUnique_isFixedPt` |

See `## Formalization Notes` for statement discrepancies and formalization notes recorded for `arXiv:2605.13147v1`.
