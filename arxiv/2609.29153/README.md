# Formalization of *On degeneration of tetrahedra under longest-edge $n$-section refinement* (`arXiv:2609.29153`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On degeneration of tetrahedra under longest-edge n-section refinement*
- **Author(s)**: Sergey Korotov
- **Copyright**: Copyright © 2026 Sergey Korotov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29153 (`arXiv:2609.29153v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Sergey Korotov's paper *On degeneration of tetrahedra under longest-edge $n$-section refinement* (`arXiv:2609.29153`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjectures assumed.

For every integer $n \ge 2$, the formalization constructs explicit nondegenerate tetrahedra in $\mathbb{R}^3$ (`Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3`) and infinite nested longest-edge $n$-section descendant sequences (`T : ℕ → Tet`) proving:

1. **Flat-tetrahedron degeneration for $2 \le n \le 5$** (`SmallN.lean`): Using $E_n(a)$ and $U_n(a)$, the normalized volume $|E_n(n^{-k})|/h_{E_n(n^{-k})}^3 \to 0$, the interior dihedral angle at edge $CD$ in $E_n(n^{-k})$ tends to $0$, and the interior dihedral angle at edge $MC$ in $U_n(n^{-k})$ tends to $\pi$. For $n = 2$, this exactly recovers the bisection counterexample with repeated longest-edge tie $BD = CD$ and diverging Horst altitude quotient $q(E_2(a_k)) \to \infty$ while $h_{E_2(a_k)} \to 0$. For $3 \le n \le 5$, the longest edge is unique at every step.
2. **Skinny-tetrahedron degeneration for $n \ge 6$** (`LargeN.lean`): Using $F_k$ and $U_k$ with anisotropic rates $p, q$, the longest edge is unique at every step, $|F_k|/h_{F_k}^3 \to 0$, and the planar angles of face $B_k C_k D_k$ tend to $\pi$, $0$, and $0$.
3. **Matrix threshold explanation** (`MatrixThreshold.lean`): Analysis of the $2 \times 2$ horizontal update matrix $M_n$, its characteristic polynomial $\lambda^2 + \frac{n-1}{n}\lambda + \frac{1}{n}$, the integer discriminant threshold between $n \le 5$ and $n \ge 6$, complex-conjugate eigenvalues of modulus $n^{-1/2}$ with exact $1/n$ Gram-matrix contraction ($2 \le n \le 5$), real anisotropic eigenvalues $-p, -q$ ($n \ge 6$), and rescaled flat vs. $2$--$1$--$1$ skinny vertex limits.
4. **Uniform diameter decay and scale-dependent bounds** (`DiameterBounds.lean`): For every depth-$k$ descendant $T$ of $T_0$, $h_T \le \gamma_n^{\lfloor k/6 \rfloor} h_{T_0}$, implying $h(\mathcal G_k) \to 0$ for the classical LE $n$-section algorithm, together with the temporary edge-preservation ratios $h_{U_n(a)}/h_{E_n(a)} \to 1$ and $h_{U_k}/h_{F_k} \to 1$ and Proposition 2's scale-dependent lower bounds $|T| \ge (|T_0|/n^6)(h_T/h_{T_0})^{\beta_n}$ and $r_T/h_T \ge c h_T^{\beta_n - 3}$.
5. **Conforming edge-patch refinement and scheduling realization** (`EdgePatchConformity.lean`, `ConformingRefinement.lean`, `MainTheorems.lean`): Face-to-face conformity preservation under the conforming LE $n$-section algorithm (`def:P`), vanishing mesh size $h(\mathcal P_m) \to 0$ (`prop:patchdiameter`), and explicit conforming realization (`thm:conforming`) containing every member of the degenerating branch at a strictly increasing subsequence of mesh stages while failing shape regularity, normalized volume, the generalized Zlámal criterion (`erikssonVertexSine`), and both the minimum and maximum angle conditions.
6. **Historical refutations** (`MainTheorems.lean`): Unconditional refutations for $n = 2$ of Adler's (1983) 3D finite-similarity-class conjecture, Rivara and Levin's (1992) bisection non-degeneracy conjecture, Stynes's (1983) $O(2^{-k})$ sharper diameter-decay problem, and Horst's (1976) bounded-quotient assertion, and for $n = 3$ of the non-degeneracy conjecture of Suárez, Abellón, Abad, and Plaza (2011) for tetrahedral longest-edge trisection.

## Module Map

- [`Papers/arxiv_2609_29153.lean`](Papers/arxiv_2609_29153/) — Root module re-exporting all submodules of the formalization.
- [`Basic.lean`](Papers/arxiv_2609_29153/Basic.lean) — Tetrahedral carrier (`Tet := Affine.Simplex ℝ Vec3 3`), volume, surface area, inradius, altitudes, Horst quotient, Eriksson vertex sine, edges, longest edges, planar and dihedral angle sets, partitions, conformity (`IsCommonFace`, `IsConformingPartition`), mesh size, angle/shape regularity predicates, and affine-isometry covariance.
- [`Refinement.lean`](Papers/arxiv_2609_29153/Refinement.lean) — Edge $n$-section subdivision (`edgeNSection`, child volume and disjointness, closed union), classical and conforming LE $n$-section algorithms (`IsClassicalLESequence`, `IsConformingLESequence`), descendant branches (`IsLEDescendantSeq`, `IsUniqueLEDescendantSeq`), and the common two-step stencil (`twoStepStencil_map`).
- [`SmallN.lean`](Papers/arxiv_2609_29153/SmallN.lean) — Explicit flat-degenerating sequence (`smallDescendantSeq`) for $2 \le n \le 5$, exact recovery of the $n=2$ bisection construction, Horst quotient divergence, normalized volume decay, dihedral angle degeneration ($0$ and $\pi$), and temporary edge ratio.
- [`LargeN.lean`](Papers/arxiv_2609_29153/LargeN.lean) — Explicit skinny-degenerating sequence (`largeDescendantSeq`) for $n \ge 6$, unique longest edges, normalized volume decay, planar angle degeneration ($\pi, 0, 0$), and temporary edge ratio.
- [`DiameterBounds.lean`](Papers/arxiv_2609_29153/DiameterBounds.lean) — Uniform diameter contraction (`gamma`, `isLEDescendantIn_maxEdgeLength_le_pow`), $h(\mathcal G_k) \to 0$ (`hasVanishingMeshSize_classicalLESequence`), and scale-dependent volume and inradius lower bounds (`beta`, `prop:weak`).
- [`MatrixThreshold.lean`](Papers/arxiv_2609_29153/MatrixThreshold.lean) — Horizontal cycle matrix $M_n$, characteristic polynomial, discriminant threshold ($n \le 5$ vs. $n \ge 6$), eigenvalues, base Gram contraction, anisotropic eigenvectors, and flat vs. $2$--$1$--$1$ skinny rescaled limits.
- [`EdgePatchConformity.lean`](Papers/arxiv_2609_29153/EdgePatchConformity.lean) — Longest-edge admissibility on incident edge patches and proof that every global edge-patch step preserves tetrahedral partitioning, nestedness, and face-to-face conformity.
- [`ConformingRefinement.lean`](Papers/arxiv_2609_29153/ConformingRefinement.lean) — Finite branching of bounded-depth descendant trees, non-reappearance of refined patch elements, proof that $h(\mathcal P_m) \to 0$ (`prop:patchdiameter`), and the conforming scheduling bridge (`exists_conformingLESequence_of_isLEDescendantSeq`).
- [`MainTheorems.lean`](Papers/arxiv_2609_29153/MainTheorems.lean) — Generalized Zlámal vertex-sine failure, similarity invariance and infinite similarity classes, Main Theorem (`main_counterexample`), classical and conforming realizations (`classical_realization_counterexample`, `conforming_realization_counterexample`), and historical refutations (Adler 1983, Rivara–Levin 1992, Suárez–Abellón–Abad–Plaza 2011, Stynes 1983, Horst 1976).

## Verification & Scope Notes

- All mathematical definitions, constructions, lemmas, propositions, and theorems in Sections 2–9 of `arXiv:2609.29153` are formalized inside `namespace Papers.arxiv_2609_29153` on canonical Euclidean `Affine.Simplex` carriers.
- Section 10 ("Future research") and finite-step numerical remarks are expository and contain no formal mathematical claims beyond the cited external literature.
