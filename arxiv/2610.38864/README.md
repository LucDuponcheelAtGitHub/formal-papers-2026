# All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$ (`arXiv:2610.38864v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$*
- **Author(s)**: Daniel Kalmanovich, Gabriel Nivasch
- **Copyright**: Copyright © 2026 Daniel Kalmanovich, Gabriel Nivasch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.38864 (`arXiv:2610.38864v1`); arXiv cs.CG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems,
corollaries, and proofs of Daniel Kalmanovich and Gabriel Nivasch, *"All-even sets in
$\mathbb{R}^2$ and $\mathbb{R}^3$"* (`arXiv:2610.38864v1`), compiled from
`AE_paper_v4.tex`. Every declaration in
`Papers/arxiv_2610_38864/` lives inside `namespace Papers.arxiv_2610_38864` and is built
on canonical `EuclideanGeometry` carriers from `PaperLib.Geometry.Euclidean.AllEven`.
As in Section 5.4 of the source paper, general separations between $P_k$ and $P_{k+1}$ for
$k \ge 4$ are omitted by the source text itself, while the explicit separations $Q_7$ ($C$ vs.
$M$) and $Q_6$ ($P_4$ vs. $P_3$) are formalized in full.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `EuclideanGeometry.SeoaneSepulvedaConjecture`,
  `EuclideanGeometry.KalmanovichNivaschLineConjecture`, and the Section 9 questions on monotone
  contagion $M$, triangle contagion $C$, direction contagion $P_k$, rigidity-matrix rank
  $n - 3$, and arbitrary even parallel-line bounds $n_A(\ell) \le 2b$ appear solely as explicit
  `Prop` hypotheses inside proven equivalence and implication theorems.

## Module Map

### Upstream `PaperLib` Carriers
- `PaperLib.Geometry.Euclidean.AllEven.Defs` — `planeProjectionCount` ($m_S$),
  `lineProjectionCount` ($n_S$), `secantDirections` ($D(S)$), `SinglyDetermines`,
  `IsAllEven`, `IsLineAllEven`, `embedFinTwo`, `IsAdmissibleHeight`, `liftPoint`,
  `liftPointSet`, `IsHeightRigid`, `SeoaneSepulvedaConjecture`,
  `KalmanovichNivaschLineConjecture`.
- `PaperLib.Geometry.Euclidean.AllEven.Basic` — parity, coplanarity, central-symmetry,
  planar equivalence, 3D hyperplane vs. line parity, and dimension-monotonicity lemmas.
- `PaperLib.Geometry.Euclidean.AllEven.Obstructions` — singly-determined direction
  obstructions, the four-line / four-plane lower bounds, conjecture implication, affine
  invariance, and height-lift parity preservation.
- `PaperLib.Geometry.Euclidean.AllEven.Witnesses` — `unitSquare`, `nonRigidQuad`,
  `unitTriangle`, and non-collinear triple height-rigidity.

### Paper Modules (`Papers/arxiv_2610_38864/`)
- `Papers.arxiv_2610_38864.RigidityReduction` — Sections 1–3: planar characterization,
  `four_le_card_of_isAllEven`, `noncollinear_of_isAllEven`, admissible lift properties, generic
  no-new-parallelisms projection (`exists_surjective_linearMap_no_new_parallelisms`), and the
  rigidity reduction (`kalmanovichNivaschLineConjecture_iff_forall_isAllEven_isHeightRigid`).
- `Papers.arxiv_2610_38864.RigidityMatrix` — Section 4: `rigidityMatrix`,
  `directionalRigidityMatrix`, directional rank ($\mathrm{rank}\, R_\ell(A) = n - n_A(\ell) - 1$),
  all-even directional rank parity, combinatorial reconstruction, overlapping parallelogram
  blocks, affine reconstruction, and the $\mathrm{rank}\, R(A) = n - 3$ conjecture equivalence.
- `Papers.arxiv_2610_38864.Contagion` — Sections 5.1–5.2: contagious and monotonically
  contagious triangles ($C$, $M$), partition-merge confluence, $k$-direction contagion ($P_k$),
  monotonicity $P_k \implies P_{k+1}$, height-rigidity proofs, and $4$-point characterization.
- `Papers.arxiv_2610_38864.ContagionSeparation` — Sections 5.3–5.4: equivalence $C \iff P_3$,
  $P_{|A|} \iff \mathrm{IsHeightRigid}$, and verified separation witnesses `sepQ7` and `sepQ6`.
- `Papers.arxiv_2610_38864.Constructions.Cyclotomic` — Section 6.1 & Figure 1: regular $n$-gon
  `regGon` / `cycSet`, cyclotomic parallelism $i + j = k + l$, $P_{(4m+1)(4k+3)} \setminus
  P_{4k+3}$ (including $P_{15} \setminus P_3$), and $(4k+1)$-fold word repetition.
- `Papers.arxiv_2610_38864.Constructions.CyclotomicTable` — Table 1 & Section 6.3
  (cyclotomic): `IsAuxContagiousPair`, monotone contagion of $P_{mk} \setminus P_k$ ($m \ge 5$),
  repetition theorem `isMonotoneContagiousTriangle_repeat_cyclic_of_aux`, and full verification
  for all $12$ Table 1 sets and their $(4k+1)$-fold infinite families.
- `Papers.arxiv_2610_38864.Constructions.IntegerGrid` — Sections 6.2 & 6.3 (integer grid):
  `gridS8`, `gridS10`, `gridS10'`, `gridS14`, `gridS16`, `gridS18`, and the infinite family
  `gridAk` ($A_k$, cardinality $10k + 10$) proved all-even, monotonically contagious, and
  height-rigid.
- `Papers.arxiv_2610_38864.AllowableSequences.Table2` — Appendix A: flip-vector sequences,
  dihedral rotation/mirror equivalence, exact $57$-sequence enumeration on $6$ points, and
  reduction to the five Table 2 sequences `seq0`–`seq4`.
- `Papers.arxiv_2610_38864.AllowableSequences.SweepAction` — Appendix A: planar half-turn
  sweep rotations, reflections, critical angles, and flip-index action lemmas.
- `Papers.arxiv_2610_38864.AllowableSequences.Extraction` — Appendix A: extraction of valid
  non-single-pair flip-vector sequences from planar sets without singly-determined directions.
- `Papers.arxiv_2610_38864.AllowableSequences.Enumeration` — Appendix A: geometric symmetry
  transport (`rotate1`, `mirrorSeq`) showing every $6$-point set with no singly-determined
  direction is affinely equivalent to a realization of one of `seq0`–`seq4`.
- `Papers.arxiv_2610_38864.AllowableSequences.Realizability` — Appendix A & Section 8:
  non-realizability of `seq1` and `seq3`, collinearity of `seq0`, unique affine realizability
  of `seq2` (`regHexagonSet`) and `seq4` (`regHeptagonMinusSet`), $6$-point classification, and
  non-existence of $6$-point planar all-even sets.
- `Papers.arxiv_2610_38864.SixLineSetup` — Section 8 setup: `verticalFiberSet`, lifting of
  singly-determined directions, coordinate reduction to $k \in \{4, 6\}$, and $k = 4$ exclusion.
- `Papers.arxiv_2610_38864.SixLineHeptagon` — Section 8.1: heptagon trigonometric identities
  ($b = a + 1$), crossed-trapezoid width relations, second-lowest point descent, and exclusion
  of line-all-even vertical fiber sets over $G = P_7 \setminus \{p_0\}$.
- `Papers.arxiv_2610_38864.SixLineHexagon` — Section 8.2: real-exponent polynomial ring
  $\mathbb{F}_2[\mathbb{R}]$, sub-direction pair-count identities, and exclusion of
  line-all-even vertical fiber sets over the regular hexagon $H = P_6$.
- `Papers.arxiv_2610_38864.SixLineTheorem` — Sections 7, 8, and 9: Section 7 bounds,
  assembly of the Six-Line Theorem (`isHeightRigid_of_lineProjectionCount_le_six`), the
  $n_A(\ell) \ge 8$ and $|A| \ge 10$ corollaries, Section 9 conjecture implications, and joint
  witnesses on `gridAk`.
- `Papers/arxiv_2610_38864.lean` — Root module re-exporting all 16 paper modules.
