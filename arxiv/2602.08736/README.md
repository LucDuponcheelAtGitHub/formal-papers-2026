# $(\text{Claw}, \vec{C}_3)$-Free Digraphs with Unbounded Dichromatic Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Guillaume Aubian and Luis Kuffner,
*(Claw, $\vec{C}_3$)-free Digraphs with Unbounded Dichromatic Number*, `arXiv:2602.08736v1`.

All definitions, intermediate lemmas, and main results of `arXiv:2602.08736v1` are formalized
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero custom axioms or unformalized sections.

## Source & Attribution

- **Title**: *(Claw, $\vec{C}_3$)-free Digraphs with Unbounded Dichromatic Number*
- **Authors**: Guillaume Aubian (CRED, Université Paris-Panthéon-Assas) and Luis Kuffner
  (Université Paris Cité, CNRS, IRIF)
- **Copyright**: Copyright © 2026 Guillaume Aubian, Luis Kuffner (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2602.08736 (`arXiv:2602.08736v1`, submitted 2026-02-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed as-is and without warranties of any
  kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2602_08736.lean` and
  `Papers/arxiv_2602_08736/*.lean`) together with `README.md` constitute an
  AI-generated formal mathematical translation and adaptation of `arXiv:2602.08736v1` in Lean 4.
  No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Summary

A tournament $H$ is a *hero* if $H$-free tournaments have bounded dichromatic number. Aboulker,
Charbit, and Naserasr (2021) conjectured that for every hero $H$ and every oriented star forest
$S$, oriented graphs containing neither $H$ nor $S$ as induced subdigraphs have bounded
dichromatic number. Aubian and Kuffner disprove this conjecture when $H = \vec{C}_3$ is the
directed $3$-cycle and $S$ is any orientation of the claw $K_{1,3}$:

1. **Rook graph $R_N$ and claw-freeness** (`Section 2`, line 48): On the $N \times N$ board
   $[1, N]^2 \subseteq \mathbb{Z} \times \mathbb{Z}$ (`Combinatorics.Chessboard.squareBoard N`),
   the rook graph `rookGraph (squareBoard N)` is isomorphic to the line graph $L(K_{N,N})$ and is
   therefore claw-free. Consequently, any orientation of $R_N$ excludes every orientation of
   $K_{1,3}$ as an induced subdigraph.
2. **Binary-bit orientation $D_N$ and Proposition 1** (`Section 2`, lines 48–55): Writing $n_i$ for
   the $i$-th least significant binary bit of $n \ge 0$ (`intBit`) and
   $i = \min\{j \mid x_j \ne y_j\}$ (`minDiffBit`), $D_N$ (`rookOrientationDigraph N`) orients
   vertical edges $(a, b) \to (a, d)$ ($b \ne d$) iff $b_i = a_i$ for $i = \min\{j \mid b_j \ne d_j\}$
   and horizontal edges $(a, b) \to (c, b)$ ($a \ne c$) iff $b_i \ne a_i$ for
   $i = \min\{j \mid a_j \ne c_j\}$. Directed adjacency is transitive within every column and
   within every row, and every triangle in a rook graph lies in a single row or column, so $D_N$
   contains no $\vec{C}_3$.
3. **Induced $\vec{C}_4$ on squares and dyadic rectangles — Lemma 1** (`Section 2`, lines 57–67):
   Whenever $a, b, c, d \in [1, N]$ satisfy $a \ne c$ and $|a - c| = |b - d|$ (or more generally
   $b \ne d$ and equal $2$-adic distance `padicNorm 2 ((a - c : ℤ) : ℚ) = padicNorm 2 ((b - d : ℤ) : ℚ)`,
   equivalently $\mathrm{minDiffBit}(a, c) = \mathrm{minDiffBit}(b, d)$), the four corners
   $(a, b), (a, d), (c, d), (c, b)$ induce a directed $4$-cycle $\vec{C}_4$ in $D_N$.
4. **Unbounded dichromatic number — Theorem 1** (`Section 2`, lines 69–75): By the finitary
   two-dimensional Gallai–Witt theorem, for every $k \in \mathbb{N}$ there exists $N \ge 1$ such
   that every $k$-coloring of $[1, N]^2$ contains a monochromatic axis-parallel square
   $(x, y), (x + t, y), (x, y + t), (x + t, y + t)$ with $x, y, t > 0$. By Lemma 1, those four
   vertices induce $\vec{C}_4$, so no $k$-coloring of $D_N$ has all color classes acyclic, giving
   $\vec{\chi}(D_N) > k$.

## Module Mapping

| Source section (`main.tex`) | Lean module | Key declarations (in `namespace Papers.arxiv_2602_08736`) |
|:--- |:--- |:--- |
| Section 1 (line 40) & Section 2 (lines 48, 54, 74): line-graph claw-freeness, $R_N \cong L(K_{N,N})$, rook triangles, Gallai–Witt squares | `Papers/arxiv_2602_08736/RookGraphClawFree.lean` | `Papers.arxiv_2602_08736.isClawFree_lineGraph`, `Papers.arxiv_2602_08736.not_exists_induce_iso_of_isClawFree`, `Papers.arxiv_2602_08736.rookGraphIsoLineGraphCompleteBipartite`, `Papers.arxiv_2602_08736.isClawFree_rookGraph_squareBoard`, `Papers.arxiv_2602_08736.rookGraph_triangle_same_fst_or_same_snd`, `Papers.arxiv_2602_08736.exists_monochromatic_axisParallelSquare_fin` |
| Section 1 (line 44) & Section 2 (lines 48–67): binary bits, orientation $D_N$, row/column transitivity, Lemma 1 & dyadic remark | `Papers/arxiv_2602_08736/RookOrientation.lean` | `Papers.arxiv_2602_08736.intBit`, `Papers.arxiv_2602_08736.minDiffBit`, `Papers.arxiv_2602_08736.minDiffBit_eq_of_abs_sub_eq`, `Papers.arxiv_2602_08736.minDiffBit_eq_padicValNat`, `Papers.arxiv_2602_08736.rookOrientationDigraph`, `Papers.arxiv_2602_08736.isOrientationOf_rookOrientationDigraph`, `Papers.arxiv_2602_08736.not_directed_triangle_rookOrientationDigraph`, `Papers.arxiv_2602_08736.induce_four_corners_iso_directedCycle_four_of_minDiffBit_eq`, `Papers.arxiv_2602_08736.induce_four_corners_iso_directedCycle_four_of_padicNorm_eq`, `Papers.arxiv_2602_08736.induce_four_corners_iso_directedCycle_four` |
| Abstract, Section 1 (lines 36–40), Proposition 1 (lines 50–55), Theorem 1 (lines 69–75), & $\vec{\chi}(D_N) \le N$ benchmarks | `Papers/arxiv_2602_08736/MainResults.lean` | `Papers.arxiv_2602_08736.not_exists_isCyclicTriangle_rookOrientationDigraph`, `Papers.arxiv_2602_08736.isFree_cycTournamentFinThree_rookOrientationDigraph`, `Papers.arxiv_2602_08736.isFree_directedCycle_three_rookOrientationDigraph`, `Papers.arxiv_2602_08736.exists_isOrientationOf_claw`, `Papers.arxiv_2602_08736.not_exists_induce_iso_orientedClaw_rookOrientationDigraph`, `Papers.arxiv_2602_08736.exists_lt_chromaticNumber_rookOrientationDigraph`, `Papers.arxiv_2602_08736.not_bddAbove_chromaticNumber_rookOrientationDigraph`, `Papers.arxiv_2602_08736.exists_clawFree_c3Free_oriented_lt_chromaticNumber`, `Papers.arxiv_2602_08736.chromaticNumber_rookOrientationDigraph_le` |
| Paper umbrella export | `Papers/arxiv_2602_08736.lean` | Re-exports all three modules above |

## Verification

Build and verify from the repository root:

```bash
lake build
lake exe runLinter --no-build
```
