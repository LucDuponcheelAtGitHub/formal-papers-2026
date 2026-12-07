# Formalization of `arXiv:2604.03324v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of every definition, lemma, proposition,
theorem, corollary, and mathematical remark in Joaquim Reizi Higuchi's paper *"The first fatal
axiom for weakened sequential products on finite MV-effect algebras: Local obstruction, exact
low-rank classification, and the rank-one boundary case"* (`arXiv:2604.03324v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: The first fatal axiom for weakened sequential products on finite MV-effect algebras: Local obstruction, exact low-rank classification, and the rank-one boundary case
- **Author(s)**: Joaquim Reizi Higuchi
- **Copyright**: Copyright (c) 2026 Joaquim Reizi Higuchi (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2604.03324 (`arXiv:2604.03324v1`)
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying `README.md` (`## Formalization Notes`) are an AI-generated formalization adapted from the source e-print; mathematical statements and proofs were translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Gudder and Greechie's sequential product on an effect algebra $(E, \oplus, 0, 1)$ is governed by
five axioms `(S1)`–`(S5)`: right additivity `(S1)`, left unit `(S2)`, zero-product commutativity
`(S3)`, orthosupplement compatibility and conditional associativity `(S4)`, and additive/multiplicative
compatibility for sequentially independent elements `(S5)`.

Higuchi (`arXiv:2604.03324v1`) determines the exact collapse threshold along the initial-segment
filtrations `(S1)`–`(Sk)` across all finite MV-effect algebras:

1. **Universal `(S1)`–`(S3)` consistency and right-unit law (Section 3)**: Every effect algebra $E$
   carries the universal `(S1)`–`(S3)` operation $\sigma_E(a, b) = 0$ if $a = 0$ and $b$ if
   $a \neq 0$, while adjoining `(S4)` forces the right-unit law $a \circ 1 = a$ for all $a \in E$.
2. **Local isotropic-atom obstruction and finite MV-effect threshold (Section 4)**: No effect
   algebra containing an atom $p$ with $2 \le \mathrm{ord}(p) < \infty$ admits an `(S1)`–`(S4)`
   operation. Combining this obstruction with the simplicial coordinatization
   $E \cong E_{\mathbf{u}} = \prod_{i=1}^r C_{u_i}$ of finite MV-effect algebras proves that a
   finite MV-effect algebra admits an `(S1)`–`(S4)` operation (equivalently, a full sequential
   product) if and only if it is Boolean; thus `(S4)` is the first fatal axiom.
3. **Subunital matrix classification and counting at `(S1)`+`(S2)` (Section 5)**: Additive maps
   $E_{\mathbf{u}} \to E_{\mathbf{v}}$ correspond bijectively to $(\mathbf{u}, \mathbf{v})$-subunital
   matrices $M \in M_{s \times r}(\mathbb{N})$ ($M \mathbf{u} \le \mathbf{v}$), yielding exact
   row-product and power counting formulas for `(S1)`+`(S2)` operations, the coordinate-picker
   classification on homogeneous powers $C_n^r$ ($((r + 1)^r)^{(n + 1)^r - 1}$ operations), and
   permutation-twisted `(S1)`–`(S3)` operations $\tau_P \neq \sigma_E$ for all $r \ge 2$.
4. **Exact rank-two classification on $B_2$ and rank-one chain boundary (Sections 6 & 7)**: On the
   four-element Boolean algebra $B_2 = E_{(1,1)}$, `(S1)`–`(S3)` operations are classified by pairs
   of nonzero orthogonal pairs satisfying a cross-zero equivalence, giving exactly
   $3 \cdot 3 + 5 \cdot 5 = 34$ operations. On finite chains $C_n$ ($n \ge 1$), `(S1)`+`(S2)`
   admits $2^n$ operations, `(S1)`–`(S3)` collapses uniquely to $\sigma_n$, `(S1)`–`(S4)` has no
   models for $n \ge 2$, and a sequential product exists if and only if $n = 1$.

## Shared Library Extensions (`PaperLib`)

General reusable effect-algebra infrastructure used by this formalization resides in:

- `PaperLib/Order/EffectAlgebra/Simplicial.lean`: product effect algebras, finite Łukasiewicz
  chains `EffectAlgebra.Chain`, simplicial intervals `EffectAlgebra.SimplicialInterval`,
  isomorphism invariance of isotropic indices and atoms, and product isomorphisms
  $E_{\mathbf{u}} \cong \prod_{i=1}^r C_{u_i}$ and $E_{(n)} \cong C_n$.
- `PaperLib/Order/EffectAlgebra/MVEffect.lean`: Riesz, MV-, and Boolean effect algebras
  (`IsRieszEffectAlgebra`, `IsMVEffectAlgebra`, `IsBooleanEffectAlgebra`), Gudder–Greechie
  sequential products (`IsSequentialProduct`), and the finite Riesz/MV-effect simplicial
  coordinatization theorem (`exists_simplicialInterval_iso_of_isMVEffectAlgebra`).

## Paper-to-Lean Correspondence (`namespace Papers.arxiv_2604_03324`)

| Paper item (`finite_mv_sequential_article_novelty.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| §2 Axioms `(S1)`–`(S5)` (`tex:106–120`) | `Defs.lean` | `IsEffectAdditive`, `SeqComm`, `IsS1`–`IsS5`, `IsS12`, `IsS123`, `IsS1234`, `isSequentialProduct_iff_isS1_to_isS5` |
| §2 Coordinatization $E \cong E_{\mathbf{u}} \cong \prod_i C_{u_i}$ (`tex:122–134`) | `MVEffect.lean`, `Simplicial.lean` | `EffectAlgebra.exists_simplicialInterval_iso_of_isMVEffectAlgebra`, `EffectAlgebra.simplicialIntervalPiIso` |
| Lemma 2.1 (`\label{lem:atoms-in-Eu}`, `tex:136–138`) | `Defs.lean` | `basisVec`, `isEffectAtom_simplicialInterval_iff`, `isotropicIndex_basisVec`, `atoms_and_isotropicIndex_simplicialInterval` |
| Proposition 3.1 (`\label{prop:sigma-general}`, `tex:151–161`) | `Defs.lean` | `sigmaOp`, `isS123_sigmaOp` |
| Remark 3.2 (`\label{rem:s3-never-fatal}`, `tex:171–173`) | `Defs.lean` | `exists_isS123` |
| Theorem 3.3 (`\label{thm:right-unit}`, `tex:177–184`) | `Defs.lean` | `right_unit_of_isS1234` |
| Theorem 4.1 (`\label{thm:finite-isotropic-atom}`, `tex:217–223`) | `Obstruction.lean` | `not_exists_isS1234_of_atom_isotropicIndex` |
| Proposition 4.3 (`\label{prop:one-atom-chain}`, `tex:279–285`) | `Obstruction.lean` | `existsUnique_paddNSMul_of_unique_atom`, `one_eq_paddNSMul_of_unique_atom`, `uniqueAtomChainIso`, `not_exists_isS1234_of_unique_atom` |
| Theorem 4.4 (`\label{thm:finite-mv-threshold}`, `tex:295–303`) | `Obstruction.lean` | `finite_mv_threshold_tfae`, `isBooleanEffectAlgebra_iff_exists_isS1234`, `isBooleanEffectAlgebra_iff_exists_isSequentialProduct`, `first_fatal_axiom_finite_mv` |
| Definition 5.1 (`tex:320–322`) | `Classification.lean` | `IsSubunitalMatrix`, `IsEndoSubunitalMatrix`, `SubunitalMatrix`, `SubunitalEndo`, `subunitalMap` |
| Theorem 5.2 (`\label{thm:additive-maps-matrix}`, `tex:324–338`) | `Classification.lean` | `isEffectAdditive_iff_existsUnique_subunitalMatrix`, `additiveMapSubunitalMatrixEquiv`, `isEffectAdditive_iff_posAddMonoidHom_int` |
| Remark 5.3 (`\label{rem:rank-one-special}`, `tex:380–382`) | `Classification.lean` | `isEndoSubunitalMatrix_singleton_iff`, `isEffectAdditive_simplicialInterval_singleton_iff`, `isEffectAdditive_chain_iff` |
| Corollary 5.4 (`\label{cor:S1S2-classification-mv}`, `tex:384–395`) | `Classification.lean` | `isS12_simplicialInterval_iff`, `isS12_iff_existsUnique_subunitalMatrix`, `s12EquivSubunitalEndo` |
| Corollary 5.5 (`\label{cor:counting-general}`, `tex:411–425`) | `Classification.lean` | `card_subunitalEndo`, `card_s12_simplicialInterval` |
| Corollary 5.6 (`\label{cor:homogeneous-power}`, `tex:435–448`) | `HomogeneousPowers.lean` | `coordPicker`, `coordPickerMatrix`, `coordPickerMatrixEquiv`, `isEffectAdditive_homog_iff_coordPicker`, `card_subunitalEndo_homog`, `card_s12_homog`, `card_s12_piChain` |
| Remark 5.7 (`tex:460–462`) | `HomogeneousPowers.lean` | `coordSwapC1Sq_additive` |
| Corollary 5.8 (`\label{cor:homogeneous-flexibility}`, `tex:464–477`) | `HomogeneousPowers.lean` | `permSimplicial`, `permMatrixOfPerm`, `isEndoSubunitalMatrix_permMatrixOfPerm`, `subunitalMap_permMatrixOfPerm`, `tauPermOp`, `isS123_tauPermOp`, `tauPermOp_ne_sigmaOp`, `exists_isS123_ne_sigmaOp_piChain` |
| Theorem 6.1 (`\label{thm:B2-S123-classification}`, `tex:496–519`) | `LowRankAndChains.lean` | `B2`, `atomP`, `atomQ`, `isS123_B2_iff_additive_rows`, `B2S123Param`, `b2S123EquivParam`, `card_isS123_B2` |
| Remark 6.2 (`\label{rem:B2-contrast}`, `tex:584–586`) | `LowRankAndChains.lean` | `exists_isS123_ne_sigmaOp_B2` |
| Proposition 7.1 (`\label{prop:chain-s123-unique}`, `tex:601–610`) | `LowRankAndChains.lean` | `isS123_chain_iff_eq_sigmaOp`, `existsUnique_isS123_chain` |
| Corollary 7.2 (`\label{cor:chain-collapse}`, `tex:628–636`) | `LowRankAndChains.lean` | `card_s12_chain`, `not_exists_isS1234_chain`, `exists_isSequentialProduct_chain_iff`, `chain_collapse` |

## Formalization Notes

None.
