# Formalization of *Recursive Patterns in the Chocolate Game*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomoro Okubo, Yuzuri Kashiwagi, and Nobumitsu Niida,
*"Recursive Patterns in the Chocolate Game"* (`arXiv:2602.20182`).

## Source & Attribution

- **Title**: *Recursive Patterns in the Chocolate Game*
- **Author(s)**: Tomoro Okubo, Yuzuri Kashiwagi, Nobumitsu Niida
- **Copyright**: Copyright © 2026 Tomoro Okubo, Yuzuri Kashiwagi, Nobumitsu Niida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.20182 (`arXiv:2602.20182v1` v2, submitted 2026-02-20, updated 2026-02-25); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, lemmas, and theorems in Sections 2–5 of
`main.tex` (`arXiv:2602.20182` v2, submitted 2026-02-20, updated 2026-02-25) are
formalized in Lean 4 inside `namespace Papers.arxiv_2602_20182` with zero `sorry`s.

Section 6 (*A Relation of Our Presentation of P-positions and a Nim with a Pass*) and the *Future
Work* section in `main.tex` consist of qualitative commentary and
experimental figures with no formal mathematical definitions, propositions, or theorems, and
therefore have no corresponding Lean declarations.

Three minor statement and proof-step discrepancies identified during formalization (in Definition
5.1, the scaling factor inside the proof of Theorem 5.2, and the domain bound on half-integer
cross-sections in Section 5) are repaired and proved sharp with explicit counterexamples; see
[Formalization Notes](#formalization-notes).

## Shared Mathematical Foundations

- Game digraphs, Sprague–Grundy values (`Digraph.grundy`), four-pile Nim heaps
  (`Digraph.nimHeap`, `Digraph.cartSum`), and Conway pre-games (`Digraph.toPGame`) from
  `PaperLib.Combinatorics.ImpartialGame.Grundy`.
- Euclidean congruence (`Set.AreCongruent`) and geometric similarity (`Set.AreSimilar`) in
  `EuclideanSpace ℝ (Fin d)` from `PaperLib.Geometry.Euclidean.TwoDistance.Basic`.
- Contracting similarities, hyperbolic iterated function systems, Hutchinson–Barnsley attractors,
  and Hausdorff-metric convergence from `PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson`.
- 2-adic valuation via `Nat.factorization` and `padicValNat`.

## Module Structure

- [`../arxiv_2602_20182.lean`](Papers/arxiv_2602_20182/): Umbrella re-exporting all 10 formalization
  modules.
- [`Basic.lean`](Papers/arxiv_2602_20182/Basic.lean): Section 2 — rectangular chocolate game digraph `chocolateGame`,
  boards `board`, P-positions `pPositions`, geometric patterns `pattern`, cell values `cellValue`,
  square indicators `squareValue`, four-pile Nim Grundy/Conway equivalence, and the Nim criterion
  `nimCriterion` (Definitions 2.1–2.2, Theorem 2.3).
- [`SymmetryAndDoubling.lean`](Papers/arxiv_2602_20182/SymmetryAndDoubling.lean): Section 3.1–3.3 — reflection and
  transpose symmetries (`pPositions_symmetry`, `pattern_symmetry`), diagonal and anti-diagonal
  P-positions (`mem_pPositions_diag`, `mem_pPositions_antiDiag`), and doubling self-similarity
  `pattern (2 * m) (2 * m) = scaleSet 2 (pattern m m)` (`pattern_two_mul`,
  `pattern_areSimilar_two_mul`) (Propositions 3.1–3.2, Theorem 3.3).
- [`RecursiveStructure.lean`](Papers/arxiv_2602_20182/RecursiveStructure.lean): Section 3.4 — binary block decomposition
  of `pPositions m m` and `pattern m m` for `m = 2 ^ p + s` (`s < 2 ^ p`, `t = 2 ^ p - s`) into
  four corner copies of size `s` and one central copy of size `t` (`pPositions_decomposition`,
  `pattern_decomposition`, `pattern_decomposition_binary`) (Theorem 3.4).
- [`Recurrence.lean`](Papers/arxiv_2602_20182/Recurrence.lean): Section 4.1–4.2 — P-position counting function `pCount`,
  2-adic valuation `twoVal`, parity recurrences `pCount (2 * m) = 4 * pCount m` (`pCount_two_mul`)
  and `pCount (2 * m + 1) = pCount m + pCount (m + 1)` (`pCount_two_mul_add_one`), and binary
  block count `pCount_two_pow_add` (Lemma 4.1).
- [`Enumeration.lean`](Papers/arxiv_2602_20182/Enumeration.lean): Section 4.3–4.4 — odd-index sum
  `∑ m ∈ Finset.Icc 1 (2 ^ (n - 1)), pCount (2 * m - 1) = 6 ^ (n - 1)` (`sum_pCount_odd`), strict
  prefix sum (`sum_pCount_sub_one`), and total sum
  `∑ m ∈ Finset.Icc 1 (2 ^ n), pCount m = (4 ^ n + 6 ^ n) / 2` (`sum_pCount`, `sum_pCount_real`)
  (Theorems 4.2–4.3).
- [`CellularAutomatonAlgebra.lean`](Papers/arxiv_2602_20182/CellularAutomatonAlgebra.lean): 2-adic valuation, carry, and
  five-term XOR parity algebra plus unrestricted board symmetries supporting the cellular automaton
  characterization.
- [`CellularAutomaton.lean`](Papers/arxiv_2602_20182/CellularAutomaton.lean): Section 5 — second-order cellular automaton
  `caState` and parity characterization `pPositions m m = {p | Int.ModEq 2 (caState p.1 p.2 m) 1}`
  (`mem_pPositions_iff_caState_mod_two`, `pPositions_eq_caState_odd`) (Theorem 5.4).
- [`SierpinskiOctahedron.lean`](Papers/arxiv_2602_20182/SierpinskiOctahedron.lean): Section 5 — regular octahedra
  `octahedron`, geometric operation `octahedronOp` and its six-octahedron decomposition
  `octahedronOp_eq_iUnion`, six-map IFS `sierpinskiOctahedronIFS`, order-`n` Sierpinski octahedra
  `sierpinskiOctahedron`, constituent centers `octahedronWordCenter`, iterative geometric-operation
  bridge `iUnion_octahedronOp_eq_sierpinskiOctahedron_succ`, horizontal cross-sections
  `sectionReal` / `sectionH`, and Definition 5.1 disproofs (`card_octahedronFaces`,
  `faceTetrahedron_zero_one_injective`, `ncard_range_faceTetrahedron_zero_one`,
  `octahedronOp_ne_diff_six_openFaceTetrahedron`, `octahedronOp_ne_diff_six_faceTetrahedron`,
  `octahedronOp_not_eq_diff_closed_faceTetrahedron`) (Definition 5.1).
- [`SierpinskiSections.lean`](Papers/arxiv_2602_20182/SierpinskiSections.lean): Section 5 — rotated affine embedding
  `phiMap`, vertical reflection `reflectZ`, geometric similarity `Set.AreSimilar (pattern m m)
  (sectionH n m)` (`pattern_areSimilar_sectionH`), horizontal cross-section binary block
  decomposition (`sectionH_decomposition`), exact power-of-two scaling congruence
  `sectionH_pow_two_areCongruent`, proof-step scaling counterexample
  `sectionH_pow_two_not_areCongruent_paper_scale`, and concrete Figure 4 witness
  `sierpinskiSections_nonvacuity_witness` (Theorem 5.2).
- [`SierpinskiFractal.lean`](Papers/arxiv_2602_20182/SierpinskiFractal.lean): Section 5 — alternative proof of Theorem 4.3
  via octahedron center counting (`pCount_two_pow_add_two_mul_sum_eq_six_pow`, `sum_pCount_alt`),
  half-integer cross-section congruence and sharpness counterexample
  (`sectionReal_half_eq_sectionH_succ`, `sectionH_half_areCongruent_half`,
  `sectionH_half_not_areCongruent_half_one_one`), Hutchinson attractor limit `sierpinskiOctahedronLimit`
  (`tendsto_sierpinskiOctahedron`, `coe_sierpinskiOctahedronLimit_eq_iInter`), limit sections
  `limitSection`, and fractal self-similarity `pattern_areSimilar_limitSection` (Theorem 5.3).

## Formalization Notes

This section records minor statement and proof-step discrepancies encountered while formalizing
Tomoro Okubo, Yuzuri Kashiwagi, and Nobumitsu Niida, *"Recursive Patterns in the Chocolate Game"*
(`arXiv:2602.20182`, source `main.tex`), together with the repaired
statements and Lean-verified counterexamples.

---

### 1. Definition 5.1: Face Count and Boundary Convention of Operation $T$

- **Source location**: `main.tex`, Definition 5.1 (lines 493–518).
- **Discrepancy**:
  1. Step (2)–(3) writes *"For each face of the octahedron, consider the tetrahedron formed by the
     three midpoints of the edges of the face and the point $O$. Remove all six such tetrahedra from
     the original octahedron."* A regular octahedron has **8** triangular faces (one per octant
     `ε : Bool × Bool × Bool`), whereas `6` is the number of vertices (and of remaining half-sized
     sub-octahedra).
  2. Removing the *closed* face tetrahedra deletes inner face points shared with the six remaining
     half-sized sub-octahedra, breaking compactness and preventing the remainder from equaling the
     union of the six half-sized octahedra.
- **Repair and counterexamples (`Papers/arxiv_2602_20182/SierpinskiOctahedron.lean`)**:
  - `card_octahedronFaces : Fintype.card (Bool × Bool × Bool) = 8`,
    `faceTetrahedron_zero_one_injective`, and `ncard_range_faceTetrahedron_zero_one` prove that the
    unit regular octahedron has 8 pairwise distinct face tetrahedra.
  - `octahedronOp_ne_diff_six_openFaceTetrahedron` and `octahedronOp_ne_diff_six_faceTetrahedron`
    prove that removing any 6 of the 8 face tetrahedra (open or closed) from `octahedron 0 1` leaves
    an interior centroid point outside the union of the six half-sized octahedra.
  - Defining `octahedronOp c r` by removing the 8 open face tetrahedra `openFaceTetrahedron c r ε`
    (which remove the outer face interiors while retaining the three shared inner faces) yields the
    exact decomposition `octahedronOp_eq_iUnion` and the iterative bridge
    `iUnion_octahedronOp_eq_sierpinskiOctahedron_succ`.
  - `octahedronOp_not_eq_diff_closed_faceTetrahedron` proves that subtracting the closed convex-hull
    tetrahedra `faceTetrahedron 0 1 ε` omits shared inner-face points such as
    `!₂[1 / 4, 1 / 4, 0]` that belong to the six sub-octahedra.

---

### 2. Proof of Theorem 5.2: Euclidean Scaling Factor for $H_{n, 2^k}$

- **Source location**: `main.tex`, proof of Theorem 5.2 (lines
  543–546).
- **Discrepancy**: Theorem 5.2 itself (that $R_{m,m}$ is *similar* to $H_{n,m}$ for $0 < m \le 2^n$)
  is unconditionally true (`pattern_areSimilar_sectionH`). However, its proof asserts that for
  $0 \le k \le n$, $H_{n, 2^k}$ is congruent to
  $$\frac{1}{2^{n-1}} R_{2^k, 2^k}.$$
  Because the regular octahedron with vertices $(\pm 1, 0, 0)$, $(0, \pm 1, 0)$, $(0, 0, \pm 1)$ has
  edge length $\sqrt{2}$ (`octahedron_edge_length`), the section $H_{n, m}$ at height
  $z = 1 - m / 2^n$ embeds via the $45^\circ$-rotated affine map `phiMap n m` with Euclidean
  scaling factor $\sqrt{2} / 2^n$ (`dist_phiMap`), not $1 / 2^{n-1}$ (which is larger by a factor
  of $\sqrt{2}$).
- **Repair and counterexample (`Papers/arxiv_2602_20182/SierpinskiSections.lean`)**:
  - `sectionH_pow_two_areCongruent` proves the sharp congruence with factor `Real.sqrt 2 / 2 ^ n`
    for all $k \le n$.
  - `sectionH_pow_two_not_areCongruent_paper_scale` disproves the stated formula at $n = k = 1$:
    `scaleSet (1 / 2 ^ (1 - 1)) (pattern (2 ^ 1) (2 ^ 1))` has diameter $2\sqrt{2}$, whereas
    `sectionH 1 (2 ^ 1)` has diameter $2$.

---

### 3. Section 5: Hypothesis Bound for Half-Integer Horizontal Sections

- **Source location**: `main.tex`, Section 5 (lines 567–573).
- **Discrepancy**: For a positive integer $m$ with $m < 2^n$, the source states that
  $H_{n, m + 1/2}$ is congruent to $\frac{1}{2} H_{n, 2m + 1}$. While
  $H_{n, m + 1/2} = H_{n + 1, 2m + 1}$ holds unconditionally (`sectionReal_half_eq_sectionH_succ`),
  for $2^n < 2m + 1 < 2^{n+1}$ the section $H_{n, 2m + 1}$ lies below the equator $z = 0$ and is
  smaller than $H_{n+1, 2m+1}$ (whose height $z = 1 - (2m+1)/2^{n+1}$ stays positive). Thus
  congruence to $\frac{1}{2} H_{n, 2m + 1}$ requires $2m + 1 \le 2^n$ rather than $m < 2^n$.
- **Repair and counterexample (`Papers/arxiv_2602_20182/SierpinskiFractal.lean`)**:
  - `sectionH_half_areCongruent_half` proves `Set.AreCongruent (sectionReal n (m + 1 / 2))
    (scaleSet (1 / 2) (sectionH n (2 * m + 1)))` under the strengthened condition
    `2 * m + 1 ≤ 2 ^ n`.
  - `sectionH_half_not_areCongruent_half_one_one` disproves the claim for $n = 1, m = 1$
    ($0 < 1 < 2^1$ with $2m + 1 = 3 > 2^1$): `sectionReal 1 (1 + 1 / 2)` contains
    `!₂[3 / 4, 0, 1 / 4]` and `!₂[-3 / 4, 0, 1 / 4]` at distance $3 / 2$, while
    `scaleSet (1 / 2) (sectionH 1 3)` has diameter at most $1 / 2$.
