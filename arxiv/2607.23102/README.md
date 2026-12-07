# Local Derivations on a Block-type Lie Algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shiyu Wu and Hengyun Yang, *Local Derivations on a Block-type Lie Algebra* (`arXiv:2607.23102`), proving that every local Lie derivation of the Block-type Lie algebra $\mathcal{B}$ over $\mathbb{C}$ (and more generally over any field $K$ of characteristic zero) is a global Lie derivation, i.e., $\mathrm{LDer}(\mathcal{B}) = \mathrm{Der}(\mathcal{B})$.

## Source & Attribution

- **Title**: Local Derivations on a Block-type Lie Algebra
- **Author(s)**: Shiyu Wu, Hengyun Yang
- **Copyright**: Copyright © 2026 Shiyu Wu and Hengyun Yang (retained by the authors under the CC BY 4.0 license)
- **Source**: [https://arxiv.org/abs/2607.23102](https://arxiv.org/abs/2607.23102) (`arXiv:2607.23102v1`, dated 2026-07-25, aslocal_derivations_on_a_Block-type_Lie_algebra.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind under Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (including all `.lean` modules under `Papers/arxiv_2607_23102/`, `Papers/arxiv_2607_23102.lean`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, lemmas, and proofs of the source preprint into Lean 4, generalizing the main algebraic results from $\mathbb{C}$ to arbitrary fields of characteristic zero alongside explicit complex specializations, and supplying a self-contained proof of the cited derivation classification $\mathrm{Der}(\mathcal{B}) = \mathrm{ad}(\mathcal{B}) \oplus K D_0$. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of every definition, lemma, corollary, and theorem in the compiled source (`arXiv:2607.23102`), including a full proof from first principles of the cited derivation decomposition.
- **Formalization notes**: None (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1, Definition of $\mathcal{B}$ | `Papers/arxiv_2607_23102/Basic.lean` | `Papers.arxiv_2607_23102.BlockTypeLie`, `basisElem`, `basis`, `coeff`, `lie_basisElem`, `outerDerD0` |
| Section 2, Definition 2.1 | `PaperLib/Algebra/Lie/LocalMaps.lean`, `Papers/arxiv_2607_23102/Basic.lean` | `LieDerivation.IsLocalDerivation`, `Papers.arxiv_2607_23102.derivationSubmodule`, `Papers.arxiv_2607_23102.localDerivationSubmodule` |
| Section 2, Lemma 2.2 | `PaperLib/Algebra/Lie/LocalMaps.lean` | `LieDerivation.isLocalDerivation_conj_iff` |
| Section 2, Corollary 2.3 | `Papers/arxiv_2607_23102/Basic.lean` | `Papers.arxiv_2607_23102.BlockTypeLie.reflectionAut`, `isLocalDerivation_conj_reflectionAut`, `conj_reflectionAut_basisElem` |
| Section 2, Lemma 2.4 | `Papers/arxiv_2607_23102/Derivations.lean` | `center_eq_bot`, `existsUnique_der_decomp`, `isCompl_innerIdeal_span_outerDerD0`, `isCompl_innerIdeal_span_outerDerD0_complex` |
| Section 2, Lemma 2.5 | `Papers/arxiv_2607_23102/Basic.lean` | `coeff_elimination`, `coeff_elimination_int`, `coeff_elimination_complex` |
| Section 3, Lemmas 3.1–3.6 (`\label{lem1}`–`\label{lem6}`) | `Papers/arxiv_2607_23102/Normalization.lean` | `exists_der_sub_basisElem_zero_left`, `exists_finset_basisElem_zero_right`, `exists_finset_basisElem_zero_right_diag`, `exists_der_sub_zero_left_and_ge_two`, `exists_der_sub_zero_left_and_pos`, `exists_der_sub_axes` |
| Section 3, Lemmas 3.7–3.9 (`\label{lem7}`–`\label{lem9}`) | `Papers/arxiv_2607_23102/Vanishing.lean` | `exists_finset_basisElem_ray`, `exists_coeff_basisElem_diag`, `eq_zero_of_isLocalDerivation_vanish_axes` |
| Section 1 & Section 3, Theorem 1.1 | `Papers/arxiv_2607_23102/Main.lean` | `isDerivation_of_isLocalDerivation`, `localDerivationSubmodule_eq_derivationSubmodule`, `isDerivation_of_isLocalDerivation_complex`, `localDerivationSubmodule_eq_derivationSubmodule_complex` |
| Umbrella re-export | `Papers/arxiv_2607_23102.lean` | Re-exports all five modules above |
