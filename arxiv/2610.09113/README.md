# Finite-dimensional normed spaces without small-norm hyperplane projections (`arXiv:2610.09113`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Tomasz Kobos's preprint *"Finite-dimensional normed
spaces without small-norm hyperplane projections"*.

## Source & Attribution

- **Title**: Finite-dimensional normed spaces without small-norm hyperplane projections
- **Author**: Tomasz Kobos
- **Copyright**: Copyright © 2026 Tomasz Kobos (retained under the Creative Commons Attribution
  4.0 International license)
- **Source**: [https://arxiv.org/abs/2610.09113](https://arxiv.org/abs/2610.09113)
  (`arXiv:2610.09113v1`, 2026-10-06, `arXiv math.FA`; compiled LaTeX source file
  `UniformLowerBoundVer2.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties, as set forth in Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2610_09113.lean`,
  `Papers/arxiv_2610_09113/`, and companion documentation) is an AI-generated work adapted from
  Tomasz Kobos's preprint, translating and formalizing the mathematical definitions, lemmas,
  theorems, proofs, and concluding remarks into Lean 4. No endorsement by or affiliation with the
  original author or copyright holder is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `Papers.arxiv_2610_09113.AllDimShadyQuestion` (Section 3 open question on simultaneous lower
  bounds for subspaces of dimension `2 ≤ dim Y ≤ n - 1`, passed as an explicit `Prop` hypothesis in
  `allDimShadyQuestion_implies_hyperplane_bound`).

## Scope & Proof Architecture

This is an unconditional formalization proved completely in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero
external pillar assumptions.

In particular, the supporting existence of rigid finite-dimensional normed spaces without
intermediate `1`-complemented subspaces (used in the proof of the main theorem `thmproj` in
dimensions `k + 2` through `(k + 1)(k + 2) - 1`) is established unconditionally inside the
`PaperLib.Analysis.ProjectionRigidity.*` leaf modules
(`FiniteMeanErgodic`, `Complementation`, `OperatorRigidity`, `DegreeSixNorm`, `GridUnisolvence`,
and `RigidNormedSpace`) via degree-`6` perturbed Euclidean spaces, six-fold multilinear
polarization, Grassmannian coordinate charts, polynomial grid unisolvence, and lower-dimensional
Sard/measure-zero elimination, together with the finite-dimensional operator mean ergodic theorem
for contractions.

## Source-to-Module Map

| Source location (`UniformLowerBoundVer2.tex`) | Mathematical content | Lean declarations (`namespace Papers.arxiv_2610_09113`) | Module |
|:--- |:--- |:--- |:--- |
| Section 1 (L75–L78, L96) | Relative projection constants $\lambda(Y,X)$, $1$-complementation, and $c$-shadiness in codimension $k$ | `NormedSpace.IsShadyInCodim`, `Submodule.relativeProjectionConstant`, `relativeProjectionConstant_eq_ofReal_sInf`, `isShadyInCodim_iff_nat_bounds`, `isShadyInCodim_iff_idempotent`, `isShadyInCodim_iff_linearMap`, `isShadyInCodim_one_iff_hyperplane` | `Papers/arxiv_2610_09113/ShadySpaces.lean` |
| Section 1 Remark (L104) | Hahn–Banach sharpness at $n = k + 1$ | `isOneComplemented_of_codim_eq_finrank_sub_one`, `not_isShadyInCodim_of_finrank_eq_succ` | `Papers/arxiv_2610_09113/ShadySpaces.lean` |
| Section 2, Lemma `lemfix` (L118–L128) | Fixed-point rigidity for operators with $\dim \mathrm{Fix}(T) \ge n - k$ and $\lVert T - I\rVert \ge 1$ | `lemma_fix`, `lemma_fix_linearMap` | `Papers/arxiv_2610_09113/ShadySpaces.lean` |
| Section 2, Lemma `lemshady` (L132–L152) | Dimension-independent shadiness transfer from $1$-complemented isometric copies of $V_1,\dots,V_m$ | `lemma_shady_transfer`, `lemma_shady_transfer_relProjConst` | `Papers/arxiv_2610_09113/ShadySpaces.lean` |
| Section 2, unlabelled lemma (L162–L173) | Every nonzero vector in $V_1 \oplus_\infty \dots \oplus_\infty V_m$ lies in a $1$-complemented copy of a summand | `exists_isOneComplemented_summand_piLp_top` | `Papers/arxiv_2610_09113/ShadySpaces.lean` |
| Abstract & Theorem `thmproj` (L64, L99–L102, L177–L182) | Frobenius coin representation and dimension-independent codimension-$k$ and hyperplane lower bounds | `pairSpace`, `pairIndex`, `frobenius_coin_consecutive`, `exists_isShadyInCodim_piLp_top_copies`, `theorem_proj`, `theorem_proj_linearMap`, `theorem_proj_idempotent`, `theorem_proj_relativeProjectionConstant`, `abstract_hyperplane_lower_bound`, `abstract_hyperplane_lower_bound_linearMap` | `Papers/arxiv_2610_09113/MainTheorem.lean` |
| Section 3 Concluding remarks & Question (L184–L195) | Hyperplane Frobenius case ($k=1$), $\ell_\infty$-sum proper-summand obstruction, and `AllDimShadyQuestion` | `frobenius_coin_three_four`, `AllDimShadyQuestion`, `allDimShadyQuestion_def`, `allDimShadyQuestion_implies_hyperplane_bound`, `allDimShadyQuestion_dim_two_sharpness`, `piLp_top_pair_proper_oneComplemented_summand` | `Papers/arxiv_2610_09113/MainTheorem.lean` |
| Intended-domain instantiation witnesses | Non-vacuity of `lemma_shady_transfer`, `lemma_fix`, and `theorem_proj` in dimensions $3, 4, 6$ | `nonvacuity_rigid_degreeSixSpace_fin_three_four`, `nonvacuity_linfty_sum_six_dim` | `Papers/arxiv_2610_09113/MainTheorem.lean` |
