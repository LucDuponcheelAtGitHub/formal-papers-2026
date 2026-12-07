# Projection Constants and Banach-Mazur Distance in Codimension Two

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of
**Beata Deregowska** and **Barbara Lewandowska**, *Projection Constants and Banach-Mazur Distance
in Codimension Two* (`arXiv:2610.06141v1`).

## Source & Attribution

- **Title**: *Projection Constants and Banach-Mazur Distance in Codimension Two*
- **Authors**: Beata Deregowska, Barbara Lewandowska
- **Copyright**: Copyright © 2026 Beata Deregowska and Barbara Lewandowska (retained by the
  authors under the Creative Commons Attribution 4.0 International license).
- **Source**: [`https://arxiv.org/abs/2610.06141`](https://arxiv.org/abs/2610.06141)
  (`arXiv:2610.06141`, publication date `2026-10-05`; source file
  `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint is provided under CC BY 4.0 "as-is" and
  without warranties of any kind (see Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2610_06141.lean`,
  the modules under `Papers/arxiv_2610_06141/`, the supporting `PaperLib` modules listed below,
  and this `README.md`) is an AI-generated adaptation translating and formalizing
  the mathematical definitions, statements, and proofs of the source preprint into Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Every formalizable definition, lemma, proposition, and theorem in
  `main.tex` is formalized without `sorry`, conditional axioms, or
  unproved external pillars (`propext`, `Classical.choice`, `Quot.sound` only).
- **Open Conjecture**: `Conjecture \ref{coniektore}` (that every nonzero subspace
  $V \subseteq \ell_\infty^N(\mathbb{R})$ with $\lambda(V) < 4/3$ satisfies
  $d_{\mathrm{BM}}(V, \ell_\infty^{\dim V}) \le \lambda(V)/(4 - 3\lambda(V))$) is an open problem
  in the source preprint and is defined as the canonical `Prop` predicate
  `NormedSpace.SmallProjectionPiLpTopBMConjecture` in
  [`PaperLib/Analysis/InftyProjection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InftyProjection.lean),
  together with its proved equivalence for all finite-dimensional real normed spaces
  (`NormedSpace.smallProjectionPiLpTopBMConjecture_iff_forall_finiteDimensional`).
- **Formalization notes**: None; see `## Formalization Notes`.

## Supporting General Modules

- [`PaperLib/LinearAlgebra/Matrix/DiagDominant.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/DiagDominant.lean):
  Levy–Desplanques nonsingularity for strictly diagonally dominant matrices.
- [`PaperLib/LinearAlgebra/HalfDiagDominant.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/HalfDiagDominant.lean):
  Half-diagonal dominance predicate and rank lower bound $\mathrm{rank}(A) \ge N/2$ over any
  normed field.
- [`PaperLib/Analysis/InftyProjection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InftyProjection.lean):
  Matrix correspondence and row-$\ell_1$-sum operator norm on finite $\ell_\infty$ spaces, equality
  of absolute and relative projection constants (`\eqref{absrel}`), projection-norm attainment,
  $\lambda(E) \le d_{\mathrm{BM}}(E, \ell_\infty^{\dim E})$ (`\eqref{lambdaBM}`), $1$-dimensional
  isometric classification, dual-sphere net $(1 + \varepsilon)$-approximation, and
  `NormedSpace.SmallProjectionPiLpTopBMConjecture`.

## Section-to-Module Mapping

| Source location (`main.tex`) | Topic / Statement | Lean module & main declaration(s) |
|:--- |:--- |:--- |
| Sec. 1, `\eqref{absrel}` | $\lambda(V) = \lambda(V, \ell_\infty^N)$ | [`InftyProjection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InftyProjection.lean): `Submodule.projectionConstant_eq_relativeProjectionConstant_piLp_top` |
| Sec. 1, `\eqref{lambdaBM}` | $\lambda(E) \le d_{\mathrm{BM}}(E, \ell_\infty^m)$ | [`InftyProjection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InftyProjection.lean): `NormedSpace.projectionConstant_le_banachMazurDist_piLp_top` |
| Sec. 1, `\eqref{introBM}` | Codimension one or two unified bound | [`CodimTwoBM.lean`](Papers/arxiv_2610_06141/CodimTwoBM.lean): `Papers.arxiv_2610_06141.banachMazurDist_piLp_top_le_of_codim_one_or_two` |
| Sec. 1, `\label{coniektore}` | Open $\lambda < 4/3$ conjecture & general finite-dim equivalence | [`InftyProjection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InftyProjection.lean): `NormedSpace.SmallProjectionPiLpTopBMConjecture`, `NormedSpace.smallProjectionPiLpTopBMConjecture_iff_forall_finiteDimensional` |
| Sec. 1, `Notation` | $(\ell_\infty^N)^* \cong \ell_1^N$, $V = \ker f \cap \ker g$, $\Delta_i$, $\Delta_{ij}$ | [`Defs.lean`](Papers/arxiv_2610_06141/Defs.lean): `Papers.arxiv_2610_06141.l1StrongDualEquiv`, `Papers.arxiv_2610_06141.dualAnnihilatorKer`, `Papers.arxiv_2610_06141.deltaVec`, `Papers.arxiv_2610_06141.deltaEntry` |
| Sec. 2, `\label{domina}` | Levy–Desplanques theorem | [`DiagDominant.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/DiagDominant.lean): `Matrix.IsStrictlyRowDiagDominant.det_ne_zero` |
| Sec. 2, `\label{rankus}` | Half-diagonal dominance rank lower bound | [`HalfDiagDominant.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/HalfDiagDominant.lean): `Matrix.IsHalfRowDiagDominant.card_le_two_mul_rank` |
| Sec. 2, `\label{conajmniej}` | At least $N - 2m$ diagonal entries with $\lvert p_{ii} \rvert \ge 1 - \varepsilon$ | [`FourDimGeom.lean`](Papers/arxiv_2610_06141/FourDimGeom.lean): `Papers.arxiv_2610_06141.card_diag_ge_one_sub_eps_of_proj` |
| Sec. 2, `\label{lem1}` | Singleton good set in $\ell_\infty^4(\mathbb{R})$ | [`FourDimGeom.lean`](Papers/arxiv_2610_06141/FourDimGeom.lean): `Papers.arxiv_2610_06141.exists_mem_ker_abs_eq_one_of_three_mul_abs_lt` |
| Sec. 2, `\label{godorbed}` | Pair good set in $\ell_\infty^4(\mathbb{R})$ | [`FourDimGeom.lean`](Papers/arxiv_2610_06141/FourDimGeom.lean): `Papers.arxiv_2610_06141.exists_mem_ker_norm_eq_one_pair_of_three_mul_abs_le` |
| Sec. 2, `\label{beechandwitch}` | Two disjoint good sets in $\ell_\infty^4(\mathbb{R})$ | [`FourDimGeom.lean`](Papers/arxiv_2610_06141/FourDimGeom.lean): `Papers.arxiv_2610_06141.exists_disjoint_isGoodSet` |
| Sec. 2, `\label{base}` | Column-block condition for codimension-two projections | [`FourDimGeom.lean`](Papers/arxiv_2610_06141/FourDimGeom.lean): `Papers.arxiv_2610_06141.hasColumnBlockBound_of_codim_two_proj` |
| Sec. 2, `\label{Bazur}` | Main codimension-two Banach–Mazur distance estimate | [`CodimTwoBM.lean`](Papers/arxiv_2610_06141/CodimTwoBM.lean): `Papers.arxiv_2610_06141.banachMazurDist_piLp_top_le_of_codim_two` |
| Sec. 3, `\eqref{colcomb}` | Column-block bound implies $d_{\mathrm{BM}} \le (1+\varepsilon)/(1-3\varepsilon)$ | [`CodimTwoBM.lean`](Papers/arxiv_2610_06141/CodimTwoBM.lean): `Papers.arxiv_2610_06141.banachMazurDist_le_of_hasColumnBlockBound` |
| Sec. 3, `\label{hypergeom}` | Hyperplane geometric partition ($N - 1$ disjoint good blocks) | [`CodimTwoBM.lean`](Papers/arxiv_2610_06141/CodimTwoBM.lean): `Papers.arxiv_2610_06141.exists_disjoint_sets_of_hyperplane` |
| Sec. 3 (hyperplanes) | Codimension-one Banach–Mazur distance estimate | [`CodimTwoBM.lean`](Papers/arxiv_2610_06141/CodimTwoBM.lean): `Papers.arxiv_2610_06141.banachMazurDist_piLp_top_le_of_codim_one` |
| Sec. 3, `\label{counterhigher}` | Failure of geometric coordinate partition in $W_n \subseteq \ell_\infty^{2n}$ | [`Counterexample.lean`](Papers/arxiv_2610_06141/Counterexample.lean): `Papers.arxiv_2610_06141.three_coords_gt_half_norm_of_mem_counterSpaceV`, `Papers.arxiv_2610_06141.not_exists_good_partition_counterSpaceW` |
| Sec. 3, `\label{combiningWn}` | Column-block condition holds for small projections onto $W_n$ | [`Counterexample.lean`](Papers/arxiv_2610_06141/Counterexample.lean): `Papers.arxiv_2610_06141.hasColumnBlockBound_counterSpaceW` |
| Sec. 3, `\label{smallprojectionWn}` | Explicit projection $P_n : \ell_\infty^{2n} \to W_n$ with $\Vert P_n \Vert = 13/10$ | [`Counterexample.lean`](Papers/arxiv_2610_06141/Counterexample.lean): `Papers.arxiv_2610_06141.counterProj`, `Papers.arxiv_2610_06141.exists_proj_counterSpaceW_norm_eq` |
| Umbrella | Combined public exports | [`Papers/arxiv_2610_06141.lean`](Papers/arxiv_2610_06141/) |
