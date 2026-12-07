# Singularities of the Wigner Caustic and the Centre Symmetry Set of Frontal Curves in the Euclidean Plane

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michał Zwierzyński, *Singularities of the Wigner Caustic and the Centre Symmetry Set of Frontal Curves in the Euclidean Plane* (`arXiv:2609.14653`).

## Source & Attribution

- **Title**: *Singularities of the Wigner Caustic and the Centre Symmetry Set of Frontal Curves in the Euclidean Plane*
- **Author(s)**: Michał Zwierzyński
- **Copyright**: Copyright © 2026 Michał Zwierzyński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14653 (`arXiv:2609.14653v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, proposition, lemma, theorem, corollary, and remark in `Z_WC_CSS_for_frontals.tex` is formalized in `namespace Papers.arxiv_2609_14653` and exported by `Papers/arxiv_2609_14653.lean`.
- All declarations (including the underlying planar curve-singularity normal forms, $C^1$ and $C^\infty$ $(4,5)$-cusp classifications, Borel's lemma, and the Blaschke–Süss antipodal-pair theorem in `PaperLib/`) are proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conjecture hypotheses.
- Canonical carriers: `EuclideanSpace ℝ (Fin 2)` for the Euclidean plane, `AddCircle (2 * Real.pi)` and `AddCircle Real.pi` for angle circles, `ℙ ℝ (Fin 2 → ℝ)` and `ℙ ℝ (Fin 3 → ℝ)` for $\mathbb{RP}^1$ and $\mathbb{RP}^2$, and `OpenPartialHomeomorph` for local diffeomorphisms.

## Module Map

### `Papers/arxiv_2609_14653/`

| Module | Paper Sections & Main Results |
| :--- | :--- |
| `Papers/arxiv_2609_14653.lean` | Root export module for the entire formalization |
| `Papers/arxiv_2609_14653/Defs.lean` | Core definitions: Frenet frame, cooriented frontals, Legendre data, extended signed radius of curvature, cuspidal curvature, parallel pairs (Def. 3.1), Wigner caustic (Def. 3.2), affine equidistants, chord family & CSS (Def. 3.6), projective CSS, and non-front parallel pairs |
| `Papers/arxiv_2609_14653/LegendreCuspCriteria.lean` | Lemma 2.2(i)–(iv) (`3/2`, `4/3`, `5/2`, and `5/3` cusp criteria in Legendre data) and angular-parameter criteria for orders 1–2 |
| `Papers/arxiv_2609_14653/FrontalCuspCriteria.lean` | Proposition 2.1 (`5/4`-cusp $C^1$ and smooth jet criterion), Lemma 2.2(v)–(vi) (extended-radius `5/4`-criterion and universal invariant $\mathcal{Q}(\rho)$), and Remark 2.3 |
| `Papers/arxiv_2609_14653/CSSEnvelope.lean` | Proposition 3.5 (Wigner cuspidal curvature), Proposition 3.7 (CSS envelope), Corollary 3.8 (affine-equidistant discriminant), chord-angle front structure of the CSS, and Proposition 3.10 (CSS cuspidal curvature) |
| `Papers/arxiv_2609_14653/WignerAndCSS.lean` | Theorem 3.3 (Wigner caustic front structure and cusp classification) and Theorem 3.9 (CSS cusp classification and projective-ratio critical points) |
| `Papers/arxiv_2609_14653/OvalCuspCount.lean` | Theorem 4.3 (multiplicity-weighted oval cusp-count inequalities and parity congruences) and Corollary 4.4 (Blaschke–Süss lower bound $\ge 3$), with sharp trefoil oval witness |
| `Papers/arxiv_2609_14653/Relations.lean` | Theorem 4.1 (order-lowering principle), Corollary 4.2 (source-cusp lowering), Remark 4.5 (oval order-drop and simple-zeros reduction), and concrete parallel-pair witnesses |
| `Papers/arxiv_2609_14653/ProjectiveCSS.lean` | Proposition 5.1 (projective CSS completion across vanishing denominators and simultaneous finite-order zeros) and Remark 5.2 (projective ratio map) |
| `Papers/arxiv_2609_14653/NonFrontResonances.lean` | Proposition 6.1 (non-front Wigner and CSS master formulas), Theorem 6.2 (`5/2`-cusp opposite signed-radius resonances), Remark 6.3 (bias relation), and Theorem 6.4 (`5/3`-cusp transfer) |

### Reusable `PaperLib/` Foundations

- `PaperLib/Analysis/Calculus/BorelLemma.lean`: 1D finite-order vanishing, flatness, Hadamard factorization, and Borel's lemma.
- `PaperLib/Geometry/Convex/OvalAntipodal.lean`: Strict-convexity chord transversality and the Blaschke–Süss three-antipodal-pairs theorem for planar ovals (with sharp trefoil witness).
- `PaperLib/Geometry/WaveFront/CurveFlatElim.lean`: $C^r$/$C^\infty$ planar curve $\mathcal{A}$-equivalence and flat-perturbation elimination for monomial cusps.
- `PaperLib/Geometry/WaveFront/CurveCusp.lean`: Formal Taylor composition calculus, planar cusp predicates, and jet necessity for $(2,3)$, $(3,4)$, $(2,5)$, and $(3,5)$ cusps.
- `PaperLib/Geometry/WaveFront/CuspNormalForm.lean`: Complete smooth $\mathcal{A}$-equivalence normal-form criteria for $3/2$, $4/3$, $5/2$, and $5/3$ cusps.
- `PaperLib/Geometry/WaveFront/CuspFiveFour.lean`: Complete smooth $\mathcal{A}$-equivalence classification of $(4,5)$-cusps into $(t^4, t^5)$ and $(t^4, t^5 \pm t^7)$ via the relative $7$-jet invariant.
- `PaperLib/Geometry/WaveFront/FiveFourC1.lean`: Complete $C^1$ $\mathcal{A}$-equivalence classification of $(4,5)$-cusps.

## Formalization Notes

- **Source**: Michał Zwierzyński, *Singularities of the Wigner Caustic and the Centre Symmetry Set of Frontal Curves in the Euclidean Plane*, `arXiv:2609.14653` (`Z_WC_CSS_for_frontals.tex`).
- None (all compiled statements are formalized directly as stated).
