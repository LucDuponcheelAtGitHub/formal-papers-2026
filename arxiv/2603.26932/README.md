# Formalization of *On the satisfaction frequency of spectral characterization conditions* (`arXiv:2603.26932v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Nikita Lvov and Alexander Van Werde,
*On the satisfaction frequency of spectral characterization conditions* (`arXiv:2603.26932v1`),
verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no custom axioms and no megatheorems. All declarations live inside `namespace Papers.arxiv_2603_26932`
and are re-exported by [`Papers/arxiv-2603.26932.lean`](Papers/arxiv_2603_26932/).

## Scope and Mathematical Coverage

Every compiled definition, lemma, proposition, theorem, corollary, and proof in
`main.tex` (`arXiv:2603.26932v1`) is formalized and proved under
standard Lean axioms:

- **Section 1 (Introduction & Spectral Characterization)**:
  - Definitions 1.1–1.2 (`def: IsomorphicSignedSpectrum`, `def: CharacterizedPhi`) and Theorem 1.3
    (`thm: WalkSufficientConditionWithLoops`, Van Werde) via bivariate characteristic polynomials
    and integer walk matrices (`PhiSpectrum.lean`, `WalkCharacterization.lean`). A minor typo in
    Definition 1.1 (`main.tex:80`, writing `S ζ = ζ` instead of `S ζ = η`) is documented with an
    explicit verified counterexample and sharp repair in [Formalization Notes](#formalization-notes).
  - Definition 1.5 (`def: CospectralThroughRational`) and Theorem 1.6 (`thm: DiscriminantCondition`,
    Wang–Yu) for symmetric integer matrices with odd square-free discriminant
    (`DiscriminantCharacterization.lean`).
  - Open Conjectures 1.4 (`conj: WalkMatrixSquareFree`), 1.7 (`conj: Discriminant`), and B.1
    (`conj: WithoutSymmetry`) are stated as named `Prop` definitions
    (`WalkMatrixSquareFreeConjecture`, `DiscriminantSquareFreeConjecture`,
    `WalkMatrixUnsymmetricConjecture`) together with proofs of multipliability and non-vanishing of
    their infinite Euler products.
- **Section 2 & Appendix A (Cokernels, Profinite Completions, and Module Pieces)**:
  - Matrix cokernels and diagram isomorphisms (`ProfiniteCompletion.lean`).
  - Profinite ring completions `\widehat{\mathbb{Z}}` and `\widehat{\mathbb{Z}[X]}`, their Haar
    probability measures, Chinese remainder decompositions into `p`-adic and `(p, \beta)`-adic local
    piece rings `R_{p, \beta}`, and explicit power-series Haar laws (`ProfiniteCompletion.lean`,
    `MaximalIdealsPoly.lean`, `LocalPieceRings.lean`).
  - Lemma 2.2 (`lem: GroupGp`) and Lemma 2.3 (`lem: ModuleMpMpbeta`, with full Appendix A proof)
    splitting finite abelian groups and finitely generated `\mathbb{Z}[X]`-modules into local pieces
    (`PadicGroupPieces.lean`, `ModulePieces.lean`).
- **Section 3 (Module Rephrasings)**:
  - Walk-matrix rephrasing: Lemma 3.1 (`lem: psquared_to_cokergroup`) and Proposition 3.2
    (`prop: ModuleRephrasingWalkDet`) in `WalkModuleRephrasing.lean`.
  - Discriminant preliminaries and rephrasing: Definition 3.3 (`def: Discriminant`), Propositions
    3.4–3.5 (`prop: DiscriminantDivisibleP`, `prop: OddSquaredDividesDiscriminant`), Remarks 3.6,
    3.11, and 4.18 (`SylvesterDiscriminant.lean`), together with Lemmas 3.7, 3.9 (`lem: DivLength`,
    `lem: ExactPDivisibility`) and Propositions 3.8, 3.10
    (`prop: ModuleRephrasingDiscriminantCondition`, `prop: ModuleRephrasingDiscriminantConditionTwo`)
    in `DiscriminantModuleRephrasing.lean`.
- **Section 4 & Appendix B (Profinite Random Matrix Statistics)**:
  - Non-asymptotic `3 / q^n` finite-field rank bounds (Fulman–Goldstein) for symmetric and
    rectangular matrices and the `\mathbb{F}_p[X]` Euler product formula (Lemma 4.10, `lem: Zeta`)
    in `FiniteFieldRank.lean` and `RectangularRankZeta.lean`.
  - Profinite random matrix ensembles, shift invariance, and product Haar decomposition
    (`ProfiniteMatrixModel.lean`), local block-diagonalization and congruence/equivalence invariance
    (Lemmas 4.3–4.4 in `LocalMatrixNormalForms.lean`), and symmetric/unsymmetric local ring cokernel
    reductions (Propositions 4.5, B.2 and Corollaries 4.6, B.3 in `LocalRingReduction.lean`,
    `UnsymmetricReduction.lean`).
  - Local Nakayama rank criteria, cotangent-space Haar calculations, and bounded-dimension
    ideal-Haar probabilities (`LocalCokernelCalculations.lean`, `BoundedDimWalkProbs.lean`,
    `LocalIdealHaarProbs.lean`).
  - Profinite module conditions `\mathcal{W}_p`, `\mathcal{D}_p^1`, `\mathcal{D}_p^2`,
    `\mathcal{D}^*` (Definitions 4.7, 4.12–4.13), infinite-product limit interchange
    (`ProfinitePieceAlgebra.lean`, `ProfiniteProductLimits.lean`), local piece probability bounds
    (Lemmas 4.8–4.9, 4.14–4.16, B.4–B.5), and the main profinite limiting theorems:
    - **Theorem 4.11** (`thm: HaarMainWalk`): `tendsto_symProfiniteWalkConditionW` (`eq:SlowWisp`)
      and `tendsto_symProfiniteWalkConditionW_set` (`eq:CheekyRock`) in `WalkProfiniteStats.lean`.
    - **Theorem 4.17** (`thm: MainHaarDisc`): `tendsto_symProfiniteDiscConditionD1`
      (`eq:StormyCity`), `tendsto_symProfiniteDiscConditionD1OrD2` (`eq:FuzzyGut`), and
      `tendsto_symProfiniteDiscConditionDStar` (`eq:SillyKey`) in `DiscriminantProfiniteStats.lean`.
    - **Theorem B.6** (`thm: HaarWalk2`): `tendsto_rectProfiniteWalkConditionW` (`eq:SlowWisp2`)
      in `UnsymmetricWalkStats.lean`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `PhiSpectrum.lean` | Definitions 1.1–1.2, bivariate characteristic polynomial `\Phi`, walk matrix |
| `WalkCharacterization.lean` | Theorem 1.3, `{0, 1}` witness & Erratum 1 counterexample, Conjectures 1.4 & B.1 |
| `SylvesterDiscriminant.lean` | Definition 3.3, Propositions 3.4–3.5, Remarks 3.6, 3.11, 4.18 |
| `DiscriminantCharacterization.lean` | Definition 1.5, Theorem 1.6, `{0, 1}` witnesses, Conjecture 1.7 |
| `ProfiniteCompletion.lean` | Matrix cokernels, profinite ring completion, Haar measure, `\widehat{\mathbb{Z}}` |
| `MaximalIdealsPoly.lean` | Maximal ideals of `\mathbb{Z}[X]`, local piece rings `R_{p, \beta}` |
| `LocalPieceRings.lean` | Borel topology and Haar measure on `R_{p, \beta}`, `\widehat{\mathbb{Z}[X]}` splitting |
| `PadicGroupPieces.lean` | Lemma 2.2 (`lem: GroupGp`), finite abelian group `p`-primary splitting |
| `ModulePieces.lean` | Lemma 2.3 (`lem: ModuleMpMpbeta`) and Appendix A proof |
| `WalkModuleRephrasing.lean` | Lemma 3.1 and Proposition 3.2 (walk determinant module rephrasing) |
| `DiscriminantModuleRephrasing.lean` | Lemmas 3.7, 3.9 and Propositions 3.8, 3.10 (discriminant module rephrasing) |
| `FiniteFieldRank.lean` | Symmetric finite-field rank distribution and `3 / q^n` convergence bound |
| `RectangularRankZeta.lean` | Rectangular finite-field rank bound (`eq:GoodOtter`) and Lemma 4.10 (`lem: Zeta`) |
| `ProfiniteMatrixModel.lean` | Symmetric/rectangular/vector Haar ensembles, shift invariance, ideal Haar |
| `LocalMatrixNormalForms.lean` | Lemmas 4.3–4.4 (block diagonalization, Haar invariance) & residue rank bounds |
| `LocalRingReduction.lean` | Proposition 4.5 and Corollary 4.6 (symmetric local ring cokernel reduction) |
| `UnsymmetricReduction.lean` | Proposition B.2 and Corollary B.3 (unsymmetric local ring cokernel reduction) |
| `LocalCokernelCalculations.lean` | Nakayama rank criteria, measurability, and cotangent-space Haar law |
| `BoundedDimWalkProbs.lean` | `1 × 1` and `2 × 2` ideal-Haar walk cokernel probabilities |
| `LocalIdealHaarProbs.lean` | `1 × 1` ideal-Haar discriminant cokernel probabilities |
| `ProfinitePieceAlgebra.lean` | Profinite module pieces, base change, Definitions 4.7, 4.12–4.13, `infinitePi` laws |
| `ProfiniteProductLimits.lean` | Uniform relative error bounds and infinite-product limit interchange |
| `WalkProfiniteStats.lean` | Lemmas 4.8–4.9 and Theorem 4.11 (`thm: HaarMainWalk`) |
| `UnsymmetricWalkStats.lean` | Lemmas B.4–B.5 and Theorem B.6 (`thm: HaarWalk2`) |
| `DiscriminantProfiniteStats.lean` | `ProfiniteConditionDStar`, Lemmas 4.14–4.16, and Theorem 4.17 (`thm: MainHaarDisc`) |

## Source & Attribution

- **Title**: *On the satisfaction frequency of spectral characterization conditions*
- **Author(s)**: Nikita Lvov, Alexander Van Werde
- **Copyright**: Copyright © 2026 Nikita Lvov, Alexander Van Werde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.26932 (`arXiv:2603.26932v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records verified discrepancies between the literal compiled text of
`main.tex` (`arXiv:2603.26932v1`, Nikita Lvov and Alexander Van Werde,
*On the satisfaction frequency of spectral characterization conditions*) and the mathematically
repaired statements formalized in `Papers/arxiv-2603.26932/`.

### 1. Signed-permutation isomorphism condition in Definition 1.1 (`main.tex:80`)

- **Location**: Definition 1.1 (`def: IsomorphicSignedSpectrum`,
  `main.tex:80`, `arXiv:2603.26932v1`).
- **Literal statement**: Two pairs $(\mathbf{M}, \zeta)$ and $(\mathbf{N}, \eta)$ are defined to be
  isomorphic if there exists a signed permutation matrix $\mathbf{S}$ such that
  $\mathbf{N} = \mathbf{S}\mathbf{M}\mathbf{S}^{\top}$ and $\mathbf{S}\zeta = \zeta$.
- **Discrepancy**: The condition $\mathbf{S}\zeta = \zeta$ omits $\eta$ and does not allow
  $\mathbf{S}$ to map $\zeta$ to $\eta$. Under this literal definition, Theorem 1.3
  (`thm: WalkSufficientConditionWithLoops`, `main.tex:103–106`) fails on symmetric
  $\{0, 1\}$-matrices with square-free walk determinant. For example, taking
  $$\mathbf{M}_0 = \begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix}, \quad
    \zeta_0 = \begin{pmatrix} 1 \\ 0 \\ 0 \end{pmatrix}, \quad
    \mathbf{N}_0 = \begin{pmatrix} 1 & 1 & 0 \\ 1 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix}, \quad
    \eta_0 = \begin{pmatrix} 0 \\ 0 \\ 1 \end{pmatrix},$$
  the pair $(\mathbf{M}_0, \zeta_0)$ has $\det(\mathbf{W}) = 1$ (square-free) and shares the same
  bivariate characteristic polynomial $\Phi$ with $(\mathbf{N}_0, \eta_0)$ via the reversal
  permutation matrix $\mathbf{S}$ mapping $\zeta_0 \mapsto \eta_0$, yet no signed permutation
  matrix satisfies $\mathbf{N}_0 = \mathbf{S}\mathbf{M}_0\mathbf{S}^{\top}$ and
  $\mathbf{S}\zeta_0 = \zeta_0$ because
  $\zeta_0^{\top}\mathbf{N}_0\zeta_0 = 1 \neq 0 = \zeta_0^{\top}\mathbf{M}_0\zeta_0$.
- **Formalized counterexample**:
  `Papers.arxiv_2603_26932.not_isCharacterizedByPhiSpectrumLiteral_counterexample` in
  `Papers/arxiv-2603.26932/WalkCharacterization.lean` (verified under standard Lean axioms, along
  with `Papers.arxiv_2603_26932.counterexampleM₀_isSymm` and
  `Papers.arxiv_2603_26932.squarefree_det_walkMatrix_counterexampleM₀`).
- **Sharp repair**: Replace $\mathbf{S}\zeta = \zeta$ by the intended condition
  $\mathbf{S}\zeta = \eta$ (`Papers.arxiv_2603_26932.AreSignedPermIsomorphic` in
  `Papers/arxiv-2603.26932/PhiSpectrum.lean`), under which Theorem 1.3 holds as stated
  (`Papers.arxiv_2603_26932.isCharacterizedByPhiSpectrum_of_squarefree_det_walkMatrix` in
  `Papers/arxiv-2603.26932/WalkCharacterization.lean`).
