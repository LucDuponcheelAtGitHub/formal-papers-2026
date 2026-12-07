# Brown–Gerver–Ramsey Theorems in Small Dimensions (`arXiv:2609.20366`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of:

> Stijn Cambie, Erik Kalviainen, and J. Shallit,
> *Brown-Gerver-Ramsey Theorems in Small Dimensions*,
> `arXiv:2609.20366` (preprint, 2026; compiled source `shortversion9.tex`).

## Formalization Notes

- **Compiled source**: Formalized from the main text of `shortversion9.tex` (sections 1–6; the uncompiled appendix draft in `shortversion9.tex` is not part of the compiled manuscript). No explicit `vN` version metadata file was present in the source directory, so the arXiv version suffix remains unpinned in `formalization.yaml` pending confirmation.
- **Proposition 1 (`1 ≤ t` convention)**: In `Papers.arxiv_2609_20366.avoidsCollinear_basisWalkPoints_iff` and `Papers.arxiv_2609_20366.avoidsCollinear_infBasisWalkPoints_iff` (and their `EuclideanSpace` bridges), the implicit standing convention `1 ≤ t` is stated explicitly, because `AvoidsWeakAbelianPower 0 w` holds vacuously while `AvoidsCollinearPointsOn 1 P` fails for any nonempty walk.
- **Remark 2 (`p = M + 1`)**: The mathematical identity characterizing the least avoidance exponent `p ≥ 2` of a nonempty finite word as `maxNormParikhMultiplicity w + 1` is formalized (`Papers.arxiv_2609_20366.isLeast_avoidsWeakAbelianPower_succ_maxNormParikhMultiplicity`); the $O(n^2 \log n)$ / $O(n^2)$ time and $O(n)$ space algorithmic complexity remarks are outside scope.

## Source & Attribution

- **Title**: *Brown-Gerver-Ramsey Theorems in Small Dimensions*
- **Author(s)**: Stijn Cambie, Erik Kalviainen, J. Shallit
- **Copyright**: Copyright © 2026 Stijn Cambie, Erik Kalviainen, J. Shallit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20366 (`arXiv:2609.20366v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and companion `README.md` are an AI-generated mathematical adaptation of the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All definitions, propositions, lemmas, theorems, corollaries, transition tables,
  and quantitative sharpness examples in Sections 2–5 of the compiled manuscript, together with
  the conditional statement for the 5-letter cyclic morphism in Section 6:
  - Equivalence between avoiding $t + 1$ collinear points in a standard-basis lattice walk on
    $\mathbb{N}^k$ and avoiding weak abelian $t$-th powers (Proposition 1), plus the
    exact normalized-Parikh-multiplicity characterization $p = M + 1$ of the least avoidance
    exponent (Remark 2 in Section 2).
  - Existence of an infinite standard-basis walk in $\mathbb{N}^6$ avoiding $3$ collinear points
    (Theorem 3), proved via the Gaussian lattice walk $z_n$, $2$-adic chord
    valuations (Lemma 4), and $5$-dimensional offset lifting, along with its
    presentation via the $2$-uniform morphism $\gamma$ and coding $\tau$
    (Corollary 5) and verification of the $32$-letter prefix.
  - Ternary parity construction $(a_n, b_n)$, partial sums $(X_n, Y_n)$, $3$-adic chord
    valuations (Lemma 6), and proof that no four auxiliary points in
    $E = \{n \ge 0 : (a_n, b_n) = (1, 1)\}$ are collinear (Lemma 7).
  - Return-word decomposition $\eta(\varphi^\omega(0)) = \mu^\omega(A)$, the displacement vectors
    $d_1, \dots, d_4$ (Proposition 8), and exact $13$-case verification
    and realizability of the mod-$9$ transition table (Table 1).
  - Infinite standard-basis walks avoiding $4$ collinear points in $\mathbb{N}^4$
    (Theorem 9) and avoiding $7$ collinear points in $\mathbb{N}^3$
    (Theorem 10), exact sharpness witnesses ($P_2, P_3, P_4$ in dimension $4$ and
    times $64, 70, 82, 88, 100, 106$ in dimension $3$, Remark 11), morphic encodings $\mathbf{w}_4$
    and $\mathbf{w}_3$ avoiding weak abelian cubes and sixth powers (Corollaries 12 and 13), the
    $8$-letter primitive morphism presentation $\pi(\theta^\omega(a)) = \mathbf{w}_3$, and the
    conditional walk consequence for Shallit's $14$-uniform cyclic morphism $\alpha$ in Section 6.
- **Outside scope / background prose**: The $O(n^2 \log n)$ / $O(n^2)$ time and $O(n)$ space
  algorithmic complexity remarks in Remark 2 (Section 2) are not formalized (only the mathematical
  identity $p = M + 1$ is proved). Unconstructed finite computer-search walks mentioned in Section 1
  (lengths $32768$ in $\mathbb{N}^3$ and $5500$ in $\mathbb{N}^4$) are background prose.

## Module Architecture

All declarations reside in `namespace Papers.arxiv_2609_20366`.

- `Papers/arxiv_2609_20366.lean`: Root umbrella module re-exporting all six submodules.
- `Papers/arxiv_2609_20366/WeakAbelian.lean`: Section 2, including standard unit basis walks,
  collinearity avoidance (with affine-line and `EuclideanSpace ℝ (Fin k)` equivalences), Parikh
  vectors (via `List.abelianVector`) and normalized Parikh vectors, weak abelian $t$-th powers,
  Proposition 1, and the minimal exponent identity $p = M + 1$ (Remark 2).
- `Papers/arxiv_2609_20366/WordMorphism.lean`: General (possibly non-uniform) word homomorphisms,
  non-erasing infinite-word action and block boundaries, strictly prolongable endomorphisms, fixed
  point existence and uniqueness, the intertwining theorem, `TauCeti.UniformMorphism` bridge, and
  primitivity.
- `Papers/arxiv_2609_20366/Dim6Walk.lean`: Section 3, including Gaussian chords (Lemma 4),
  Theorem 3, and Corollary 5.
- `Papers/arxiv_2609_20366/TernaryWalk.lean`: Section 4 (first half), including ternary parity
  sequences $(a_n, b_n)$, partial sums $(X_n, Y_n)$, Lemma 6, Lemma 7, and increasing enumeration
  $N_k$ of $E$.
- `Papers/arxiv_2609_20366/ReturnWords.lean`: Section 4 (second half), including the $3$-uniform
  morphism $\mu$, return morphisms $\varphi$ and $\eta$, Proposition 8, and the $13$-entry mod-$9$
  transition table (Table 1).
- `Papers/arxiv_2609_20366/Dim4And3Walks.lean`: Remainder of Section 4, Section 5, and Section 6,
  including Theorems 9 and 10, sharpness witnesses (Remark 11), weak abelian cube and sixth-power
  avoidance (Corollaries 12 and 13), the $8$-letter primitive presentation of $\mathbf{w}_3$, and
  Shallit's conditional $5$-dimensional morphism.
