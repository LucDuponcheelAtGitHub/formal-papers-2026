# Unbalancing Unit Vectors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zilin Jiang, Jeck Lim, and Skand Parvatikar, *Unbalancing unit vectors* (`arXiv:2609.31389`).

## Source & Attribution

- **Title**: *Unbalancing unit vectors*
- **Author(s)**: Zilin Jiang, Jeck Lim, Skand Parvatikar
- **Copyright**: Copyright © 2026 Zilin Jiang, Jeck Lim, Skand Parvatikar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.31389 (`arXiv:2609.31389v1`); arXiv math.MG (2026), submitted 2026-09-25
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2609_31389/` are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses:

- **Complete coverage of compiled theorems, propositions, lemmas, and claims**: Every formalizable result in `vaaler.tex` (Theorems 1, 3, and 4; Proposition 2; Lemmas 5–10; the claims inside Lemma 10 and Theorem 3; the Ambrus–Nietert conjecture corollary for `n = d + 1`; and the Section 4 strict bound `C(ℝ^d, n) > √(2n - d)` for `n > 3d/2` and six-vector configuration in `ℝ^3`) is formalized in `namespace Papers.arxiv_2609_31389`.
- **Self-contained proof of Ball and Prodromou's theorem**: Ball and Prodromou's cube-section second-moment theorem (`\label{thm:bp1}`, Theorem 4) is proved directly in Lean under standard Lean axioms (`exists_probMeasure_unitCube_inter_secondMomentMatrix`) via extreme-point dimension counting, strong induction on subspace dimension, Carathéodory compactness of finite-dimensional convex hulls, and geometric Hahn–Banach separation.
- **Open questions in Section 4**: Concluding open questions discussed in Section 4 (determining `C(ℝ^d, n)` for general `n > 3d/2`, including the conjectured value `C(ℝ^3, 6) = √10`, and determining the balancing constant `c(ℝ^d, n)` for `n ≥ d ≥ 3` with `n - d` odd) are open problems rather than theorems of the paper and are not asserted as axioms; the concrete `(d, n) = (3, 6)` configuration attaining signed-sum norm `√10` is formalized in `sixVectorsR3` and `six_vectors_R3_max_signed_sum_sq_eq_ten`.

## Module Overview & Source Correspondence

| Source item (`vaaler.tex`) | Module | Lean declaration(s) (`Papers.arxiv_2609_31389`) |
|:--- |:--- |:--- |
| Section 1 (`\label{sec:intro}`, lines 81–91, 122–125): unbalancing constant `C(E, n)` | `LowerBound` | `unbalancingConst`, `unbalancingConst_euclidean_ge`, `unbalancingConst_euclidean_eq_sqrt_two_mul_sub` |
| Section 1 (lines 92–97): Ambrus–Nietert conjecture (`n = d + 1`, `d ≥ 2`) | `EqualityCases` | `unbalancingConst_euclidean_succ` |
| Theorem 1 (`\label{thm:main}`, lines 102–107, 185–190) | `LowerBound` | `exists_signs_norm_sum_ge_sq`, `exists_signs_norm_sum_ge`, `exists_signs_norm_sum_ge_euclidean` |
| Proposition 2 (`\label{prop:equalities}`, lines 111–125, 196–206) | `LowerBound` | `IsCenteredUnitRegularSimplex`, `norm_sum_signed_simplex_sq_le`, `IsExtremalDecompositionConfig`, `norm_sum_le_sqrt_two_mul_sub_of_isExtremalDecompositionConfig`, `exists_isExtremalDecompositionConfig_of_two_mul_le_three_mul` |
| Theorem 3 (`\label{thm:equalities}`, lines 127–133, 363–401) | `EqualityCases` | `exists_switching_isExtremalDecompositionConfig` |
| Theorem 4 / Ball–Prodromou (`\label{thm:bp1}`, lines 143–145) | `CubeSection` | `unitCube`, `projMatrix`, `secondMomentMatrix`, `exists_probMeasure_unitCube_inter_secondMomentMatrix` |
| Lemma 5 (`\label{lem:rounding}`, lines 149–159) | `CubeSection` | `signCube`, `exists_mem_signCube_dotProduct_mulVec_ge`, `dotProduct_mulVec_le_of_forall_mem_signCube` |
| Lemma 6 (`\label{lem:main}`, lines 163–183) | `SpectralSwitching`, `LowerBound` | `posEigenvalueSum`, `finrank_eigenspace_neg_one_le_posEigenvalueSum`, `exists_mem_signCube_dotProduct_mulVec_ge_posEigenvalueSum`, `exists_mem_signCube_finrank_eigenspace_neg_one_le` |
| Lemma 7 (`\label{lem:extremal}`, lines 210–237) | `CubeSection` | `tritCube`, `exists_probMeasure_tritCube_inter_of_posSemidef_le_trace` |
| Lemma 8 (`\label{lem:maximizer}`, lines 241–268) | `CubeSection` | `sum_abs_le_mul_mulVec_and_eq_zero_of_isMaxOn_unitCube` |
| Lemma 9 (`\label{lem:switching}`, lines 274–290) | `SpectralSwitching` | `absMatrix`, `supportRel`, `supportSetoid`, `exists_sign_diagonal_conj_eq_neg_absMatrix` |
| Lemma 10 (`\label{lem:rigidity}`, lines 294–359) | `Rigidity` | `allOnesMatrix`, `odd_and_eq_sub_allOnesMatrix_div_of_isIrreducible`, `odd_and_eq_sub_allOnesMatrix_div_of_neg_isIrreducible`, `rigidity_fin3_witness` |
| Section 4 (`\label{sec:discussion}`, lines 405–408): `C(ℝ^d, n) > √(2n - d)` for `n > 3d/2` | `EqualityCases` | `two_mul_le_three_mul_of_isExtremalDecompositionConfig`, `strict_unbalancingConst_euclidean_of_three_mul_lt_two_mul` |
| Section 4 (line 415): `(d, n) = (3, 6)` six-vector configuration | `EqualityCases` | `sixVectorsR3`, `six_vectors_R3_max_signed_sum_sq_eq_ten` |

## Building

```bash
lake build
```
