# All Simplices Exhibit the Canonical Ramsey Property (`arXiv:2607.11782`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *All simplices exhibit canonical Ramsey property* by Gennian Ge, Yang Shu,
Zixiang Xu, and Wenjun Yu (`arXiv:2607.11782`).

## Formalization Notes

None. All definitions, lemmas, and theorems in the source preprint are formalized directly without mathematical divergences.

## Source & Attribution

- **Title**: *All simplices exhibit canonical Ramsey property*
- **Author(s)**: Gennian Ge, Yang Shu, Zixiang Xu, Wenjun Yu
- **Copyright**: Copyright © 2026 Gennian Ge, Yang Shu, Zixiang Xu, Wenjun Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11782 (`arXiv:2607.11782v1`, staged without an explicit `vN` suffix in local source metadata; submitted 2026-07-13); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, theorem, and concluding mathematical consequence of `arXiv:2607.11782` is
formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external axiomatized megatheorems:

- The finite simplex Ramsey theorem of Frankl and Rödl (Theorem 2.1) is
  derived under standard Lean axioms from the constructive Frankl–Rödl simplex theorem
  (`Set.isEuclideanRamsey_of_affineIndependent`) and Rado/de Bruijn–Erdős finite-witness
  compactness (`Set.EuclideanArrow.exists_finite_subset`) in
  `PaperLib.Combinatorics.EuclideanRamsey`.
- All geometric constructions—circumcenters and circumradii (`circumcenter`, `crad`), successive
  heights (`successiveHeight`, `minSuccessiveHeight`), Gram-matrix simplex contraction, regular
  simplex orthogonal lifting, rooted `N`-ary tree simplex embeddings in orthogonal `L²` sums,
  inductive product position synchronization, diagonal rescaling in `A^{\times m}`, and orthogonal
  simplex unions—are carried out on genuine real inner product spaces (`InnerProductSpace ℝ E`),
  `EuclideanSpace ℝ (Fin n)`, `WithLp 2`, `PiLp 2`, and Mathlib's `Affine.Simplex`.
- All paper-specific declarations live inside `namespace Papers.arxiv_2607_11782`.

## Section-to-Module Mapping

| Source section & label | Mathematical content | Lean module & declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction) & Section 2 preliminaries | Nondegenerate simplices, circumcenter and circumradius `\mathrm{crad}(B)`, successive heights `h_j` and `h_*`, orthogonal `L^2` powers `A^{\times s}`, diagonal copy in `(m^{-1/2} T)^{\times m}`, Gallai–Ramsey arrows `\mathbb{E}^n \xrightarrow{r} (K_1; K_2)_{\mathrm{GR}}`, canonical arrows `X \Longrightarrow (A; T)`, and the canonical Ramsey property | `Papers/arxiv-2607.11782/Defs.lean`: `IsNondegenerateSimplex`, `circumcenter`, `crad`, `exists_centered_simplex_coords`, `prefixSet`, `successiveProj`, `successiveHeight`, `minSuccessiveHeight`, `euclidPow`, `exists_diagonal_copy_in_euclidPow`, `GallaiRamseyArrow`, `EuclideanGallaiRamsey`, `CanonicalArrow`, `IsCanonicallyRamsey` |
| Subsection 2.1, Theorem 2.1 | Finite Frankl–Rödl simplex Ramsey theorem `X \xrightarrow{q} S` and Euclidean Ramseyness of nondegenerate simplices | `Papers/arxiv-2607.11782/Contraction.lean`: `isEuclideanRamsey_of_isNondegenerateSimplex`, `exists_finite_euclideanArrow_of_isNondegenerateSimplex` |
| Subsection 2.1, Lemma 2.2 | Positive-definite Gram-matrix contraction `G_\lambda = G - \frac{\lambda^2}{2}(I + J)` uniformly decreasing all squared edge lengths by `\lambda^2` | `Papers/arxiv-2607.11782/Contraction.lean`: `exists_contracted_simplex_tuple`, `exists_contracted_simplex_tuple_lt`, `exists_contracted_simplex` |
| Subsection 2.1, Lemma 2.3 | Lifting a finite `q`-color Ramsey witness to a nondegenerate simplex `B \xrightarrow{q} A` via an orthogonal regular simplex of edge length `\lambda` | `Papers/arxiv-2607.11782/Contraction.lean`: `regularSimplexTuple`, `orthogonalSimplexLift`, `exists_simplex_euclideanArrow_lift`, `exists_simplex_euclideanArrow` |
| Subsection 2.2, Lemma 2.4 | Tree-like nondegenerate simplex `R \Longrightarrow (A; T)` from `B \xrightarrow{k - 1} A` and `\mathrm{crad}(B) < h_*` | `Papers/arxiv-2607.11782/TreeProduct.lean`: `exists_tree_simplex_canonicalArrow_of_ordered`, `exists_tree_simplex_canonicalArrow` |
| Subsection 2.2, Lemma 2.5 | Product position synchronization yielding finite `X_s \Longrightarrow (A^{\times s}; T)` for every `s \ge 1` | `Papers/arxiv-2607.11782/TreeProduct.lean`: `exists_finite_canonicalArrow_euclidPow` |
| Section 1 & Subsection 2.2, Theorem 1.1 | Every finite nondegenerate simplex `T` admits a finite configuration `W \Longrightarrow (T; T)` and a uniform threshold `n_0(T)` with `\mathbb{E}^n \xrightarrow{r} (T; T)_{\mathrm{GR}}` for all `r \ge 1` and `n \ge n_0` | `Papers/arxiv-2607.11782/MainTheorem.lean`: `exists_finite_canonicalArrow_self_of_isNondegenerateSimplex`, `exists_euclideanGallaiRamsey_of_isNondegenerateSimplex`, `isCanonicallyRamsey_of_isNondegenerateSimplex`, `main_theorem_canonical_ramsey_simplex`, `isCanonicallyRamsey_range_simplex` |
| Section 3 (Concluding remarks: Asymmetric form & Simplex witnesses) | Orthogonal simplex union `U = S' \cup T'`, asymmetric canonical witnesses `W \Longrightarrow (S; T)`, and nondegenerate simplex witnesses `R \Longrightarrow (S; T)` for arbitrary nondegenerate simplices `S, T`, plus concrete non-regular 2D/3D simplex instantiations | `Papers/arxiv-2607.11782/MainTheorem.lean`: `jointSimplexUnion`, `isNondegenerateSimplex_jointSimplexUnion`, `exists_finite_canonicalArrow_of_isNondegenerateSimplex`, `exists_asymmetric_euclideanGallaiRamsey_of_isNondegenerateSimplex`, `exists_simplex_canonicalArrow_of_isNondegenerateSimplex`, `anisotropicTetrahedron`, `rightTriangle345` |
