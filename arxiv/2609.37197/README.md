# A Complementarity Property of Rank-One Multiplicative Maps (`arXiv:2609.37197v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. C. Sivakumar, *A Complementarity Property of Rank-One Multiplicative Maps* (`arXiv:2609.37197v1`).

## Formalization Notes

- **Title**: *A Complementarity Property of Rank-One Multiplicative Maps*
- **Author**: K. C. Sivakumar
- **Source**: `arXiv:2609.37197v1`

No substantive deviations from the source paper. In Theorems 4.1 and 4.2, the nonvanishing hypothesis $u \neq 0$ is derived from $Q \nsucceq 0$ and $\Gamma_{Q, u} \neq \emptyset$ rather than assumed separately, and the rank-one $Q$-property failure corollary explicitly includes the dimension condition `2 ≤ Fintype.card n` (handling the $n = 1$ edge case where rank-one matrices are invertible).

## Source & Attribution

- **Title**: *A Complementarity Property of Rank-One Multiplicative Maps*
- **Author**: K. C. Sivakumar (Department of Mathematics, Indian Institute of Technology Madras, Chennai, 600036, India)
- **Source**: https://arxiv.org/abs/2609.37197v1 (`arXiv:2609.37197v1`, `arXiv math.OC`, submitted 2026-09-29, updated 2026-09-30)
- **Copyright / Public Domain Dedication**: Dedicated to the public domain by the author(s) under the CC0 1.0 Universal Public Domain Dedication (`http://creativecommons.org/publicdomain/zero/1.0/`).
- **Source Paper License**: Creative Commons CC0 1.0 Universal (`CC0 1.0`), https://creativecommons.org/publicdomain/zero/1.0/ (full legal text: https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 4(b) of the CC0 1.0 Universal legal code, the source work is provided "as-is", without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2609_37197/`, the umbrella `Papers/arxiv_2609_37197.lean`, and the accompanying `README.md` files are an AI-generated formalization adapted from the source preprint. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

This formalization covers all definitions, observations, propositions, theorems, and examples of `arXiv:2609.37197v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s:

- The ambient real symmetric matrix space $\mathbb{S}^n$ with trace inner product $\langle X, Y \rangle = \mathrm{tr}(X Y)$ is represented by `Matrix.SymmFrobenius n` over an arbitrary finite index type `[Fintype n]`, with positive semidefinite cone `ProperCone.psdCone n` (`Matrix.PosSemidef`).
- Matrix rank (`Matrix.rank`), spectral diagonalization and eigenvalue multiplicities (`Matrix.IsHermitian.eigenvalues`, `Matrix.charpoly`), and the Moore–Penrose pseudoinverse $Q^\dagger$ (`Matrix.pinv`) are modeled directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix types.
- All paper-specific declarations reside in `namespace Papers.arxiv_2609_37197`.

## Section-to-Module Mapping

| Source section (`arXiv:2609.37197v1`) | Module | Key Lean declarations (`Papers.arxiv_2609_37197.*`) |
|:--- |:--- |:--- |
| §2.1 Linear complementarity problem & $Q_0$-matrices | `Preliminaries.lean` | `IsLCPFeasiblePt`, `IsLCPFeasible`, `IsQ0Matrix`, `IsQMatrix.isQ0Matrix`, `exists_isQ0Matrix_and_not_isQMatrix` |
| §2.2 Semidefinite LCP, Definitions 2.1–2.2 & Observations 1–3 | `Preliminaries.lean` | `IsSDLCPFeasiblePt`, `IsSDLCPFeasible`, `IsSDLCPSolution`, `IsSDLCPSolvable`, `HasQProperty`, `HasQ0Property`, `isSDLCPSolution_iff_mul_eq_zero`, `isSDLCPSolution_iff_range_le_ker`, `hasQ0Property_iff_of_not_posSemidef` |
| §2.3 Multiplicative map $M_A$, Definition 2.3, Proposition 2.1 (`prop:MA_pos`) & Moore–Penrose preliminaries | `Preliminaries.lean` | `multiplicativeMap`, `multiplicativeMap_vecMulVec`, `finrank_range_multiplicativeMap_eq_one_iff_rank_eq_one`, `IsPositiveOperator`, `isPositiveOperator_multiplicativeMap`, `isUnit_of_hasQProperty_multiplicativeMap`, `pinv_diagonal`, `IsHermitian.pinv_eq`, `IsSymm.mem_range_mulVecLin_iff_forall_ker` |
| §3 Nonsymmetric rank-one $M_A$ fails $Q_0$: Theorem 3.1 (`thm:notQ0`) | `NonsymmetricRankOne.lean` | `exists_isSDLCPFeasible_and_not_isSDLCPSolvable_vecMulVec_of_linearIndependent`, `not_hasQ0Property_multiplicativeMap_vecMulVec_of_linearIndependent`, `not_hasQ0Property_multiplicativeMap_of_rank_eq_one_of_not_isSymm` |
| §4 Symmetric rank-one SDP `(1)`, Theorems 4.1 (`qprop1`), 4.2 (`mugamma`) & 4.3 (`symmetric`) | `SymmetricRankOne.lean` | `rankOneFeasibleRay`, `rankOneFeasibleRay_qprop`, `isLeast_rankOneFeasibleRay`, `rankOneFeasibleRay_min_and_singular`, `isSDLCPSolution_multiplicativeMap_vecMulVec_self_pinv`, `hasQ0Property_multiplicativeMap_of_isSymm_of_rank_eq_one` |
| Abstract, §1, §2.3 complete rank-one characterization & §4 Examples 4.1–4.2 (`counter1`) | `Classification.lean` | `hasQ0Property_multiplicativeMap_iff_isSymm_of_rank_eq_one`, `hasQ0Property_multiplicativeMap_iff_exists_vecMulVec_self_of_rank_eq_one`, `sivakumarSDPMatrix`, `isLeast_rankOneFeasibleRay_sivakumarSDPMatrix`, `sivakumarRankTwoMatrix`, `not_hasQ0Property_sivakumarRankTwo`, `exists_isSymm_not_isUnit_rank_two_not_hasQ0Property` |
