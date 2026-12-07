# Perfectly Equidistributed Quasi-Monte Carlo Sequences from Artin-Schreier Polynomials (`arXiv:2607.15141v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, and theorems of
Nicolas Bonneel, David Coeurjolly, and Victor Ostromoukhov,
*"Perfectly equidistributed Quasi-Monte Carlo sequences from Artin-Schreier polynomials"*
(`arXiv:2607.15141v1`).

## Source & Attribution

- **Title**: Perfectly equidistributed Quasi-Monte Carlo sequences from Artin-Schreier polynomials
- **Author(s)**: Nicolas Bonneel, David Coeurjolly, and Victor Ostromoukhov
- **Copyright**: Copyright © 2026 Nicolas Bonneel, David Coeurjolly, and Victor Ostromoukhov (retained under the source license)
- **Source**: https://arxiv.org/abs/2607.15141 (`arXiv:2607.15141v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2607_15141.lean` and `Papers/arxiv_2607_15141/*.lean`) and companion documentation (`README.md`) constitute an AI-generated Lean 4 formalization adapted from the source preprint `arXiv:2607.15141v1`. Mathematical definitions, statements, and proofs have been translated into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, proposition, lemma, and algebraic construction in `arXiv:2607.15141v1` is formalized
on canonical `Mathlib` and `PaperLib` carriers inside `namespace Papers.arxiv_2607_15141` and
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom
axioms or external megatheorems:

- **Canonical `(t, m, s)`-nets, `(t, s)`-sequences, and Niederreiter's compound determinant
  criteria**:
  Reuses canonical `QMC.IsTMSNet`, `QMC.IsTSSequence`, `QMC.digitalNetPoint`, `QMC.digitalSeqPoint`,
  `QMC.subMatrix`, `QMC.IsLinearIndepRows`, `QMC.IsDigitalSeqNonDegenerate`, and
  `QMC.IsDigitalTSSequence` from `PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalNet` and
  `PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalSequence` (so every shifted $b^m$-block
  $\{x_{k b^m}, \dots, x_{(k+1) b^m - 1}\}$ for all $k \ge 0$ and $m \ge 0$ is a geometric
  $(0, m, s)$-net in $[0, 1)^s$). Bridges row-stacking compound matrices
  $\mathcal{K}_{\mathbf{d}}$ (`compoundMatrix`) to `QMC.IsTMSNet b 0 m s` and
  `QMC.IsDigitalTSSequence b 0 s`
  (`isTMSNet_zero_digitalNetPoint_iff_compoundMatrix_det_ne_zero`,
  `isDigitalTSSequence_zero_iff_compoundMatrix_det_ne_zero`).
- **Faure–Lemieux block Sobol' construction and Lemma 1**:
  The $e \times e$ Toeplitz recurrence matrices $Q_p$, $F_p^{-1}$, and $F_p = (F_p^{-1})^{-1}$
  (Equations (2)–(3)), the block Sobol' recurrence
  $M_{i, j} = (M_{i, j-1} Q_p + M_{i-1, j-1}) F_p$ (Equation (1)), recovery of the initialization
  block (`sobolMatrix_eq_init`), non-degeneracy (`isDigitalSeqNonDegenerate_sobolInfinite`),
  uniqueness of the Equation (4) block recurrence (`eq_pascalTensorBlock_of_rec`), and Lemma 1
  showing that for any two consecutive polynomials $p + c_1$ and $p + c_2$ of degree $e$, their
  characteristic matrix $K = M^{(c_2)} (M^{(c_1)})^{-1}$ is the tensorized Pascal power matrix
  $\mathcal{P}^{c_1 - c_2} \otimes K_{[e \times e]}$ (Equation (4)), proved on $m e \times m e$
  block grids (`characteristicMatrix_block_eq_kronecker_pascalMatrix`) and on arbitrary $m \times m$
  top-left truncations (`sobolMatrix_mul_inv_eq_subMatrix_tensorPascalInfinite` and the
  unrestricted-$W$ factorization `sobolMatrix_mul_inv_one_eq_subMatrix_tensorPascalInfinite`).
- **Theorem 2 and Faure's Theorem**:
  The vector-polynomial shift and divisibility argument proving that for $s \ge 1$ distinct
  consecutive polynomials of degree $e \ge 1$ over $\mathrm{GF}(b)$ and arbitrary invertible
  $e \times e$ initialization matrices $W_i$ (with no triangularity restriction), if the
  $s$-dimensional Sobol' point set forms a $(0, m, s)$-net for all $1 \le m \le s(e - 1)$, then it
  forms a digital $(0, s)$-sequence in base $b$ (`isDigitalTSSequence_tensorPascalEntry_of_le`,
  `isDigitalTSSequence_sobolInfinite_of_le`, `isTSSequence_digitalSeqPoint_sobolInfinite_of_le`).
  Specializing to $e = 1$ (where $s(e - 1) = 0$) yields Faure's Theorem
  (`compoundMatrix_pascalMatrix_det_ne_zero`, `isDigitalTSSequence_pascalMatrix`).
- **Lemma 4 and Proposition 3**:
  Pascal power matrices bridged to canonical `Matrix.upperPascal` and `Matrix.altSignDiag`
  (`PaperLib.LinearAlgebra.Matrix.PascalMatrix`), fine and coarse Kronecker self-similarity over
  $\mathrm{GF}(b)$ for prime $b$ via Lucas' congruence and Fermat's little theorem
  ($\mathcal{P}^a_{[b m \times b m]} = \mathcal{P}^a_{[m \times m]} \otimes
  \mathcal{P}^a_{[b \times b]}$ for all $m \ge 1$, and
  $\mathcal{P}^a_{[b m \times b m]} = \mathcal{P}^a_{[b \times b]} \otimes
  \mathcal{P}^a_{[m \times m]}$ when $m = b^k$; Equations (5)–(6)), and Proposition 3 proving that
  initializing degree-$b$ consecutive Sobol' recurrences with
  $M^{(c_i)}_{[b \times b]} = D \mathcal{P}^{c_i}_{[b \times b]} D^{-1}$ for any invertible
  diagonal matrix $D$ reduces all characteristic matrices to common diagonal conjugates
  $\Delta \mathcal{P}^{\alpha_i} \Delta^{-1}$ and always produces a digital $(0, s)$-sequence in
  base $b$ (`isDigitalTSSequence_sobolInfinite_pascalConjInit`,
  `isDigitalTSSequence_sobolInfinite_pascalConjInit_of_isDiag`).
- **Artin-Schreier irreducibility, maximality, and combined $(2b - 1)$-dimensional sequences**:
  Translation invariance and irreducibility of $p_c(X) = X^b - X + c \in \mathrm{GF}(b)[X]$ for
  prime $b$ and $c \in \mathrm{GF}(b)^\times$ bridged to canonical `Polynomial.artinSchreier` and
  `Polynomial.irreducible_artinSchreier_iff` (`PaperLib.FieldTheory.Galois.ArtinSchreier`),
  maximality $s \le b - 1$ for consecutive irreducible families of degree $e > 1$ for both monic
  and general polynomials (`card_consecutive_irreducible_le_sub_one`,
  `card_consecutive_irreducible_le_sub_one_of_poly`), the $(b - 1)$-dimensional Artin-Schreier
  digital $(0, b - 1)$-sequence (`isDigitalTSSequence_artinSchreierSobolInfinite`), the
  $b$-dimensional degree-$1$ affine digital $(0, b)$-sequence
  (`isDigitalTSSequence_affineSobolInfinite`), their $(2b - 1)$-dimensional concatenation with
  $(0, b)$ and $(0, b - 1)$ subspace guarantees (`combinedSobolPoly`, `combinedSobolInfinite`),
  projective scale invariance of $D$ giving $(b - 1)^{b - 1}$ normalized diagonal initializations
  (`pascalConjInit_smul`, `card_normalizedNonzeroDiag`), and the concrete greedy-optimized
  diagonal vectors in $\mathrm{GF}(5)$, $\mathrm{GF}(7)$, and $\mathrm{GF}(11)$ from Section 7.2
  (`isDigitalTSSequence_artinSchreier_GF5`, `isDigitalTSSequence_artinSchreier_GF7`,
  `isDigitalTSSequence_artinSchreier_GF11`).

The empirical generalized $\ell^2$ discrepancy evaluations and randomized Owen-scrambling plots in
Section 7 are numerical benchmarks and are not formal mathematical statements.

## Module Architecture & Source Correspondence

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_15141/PascalMatrix.lean` | Sections 4, 5, 6 (Lemma 4 `\label{lemma:tensor}`, Eqs. `\label{eq:tensor-fine}`) | `pascalMatrix`, `pascalMatrix_one_eq_upperPascal`, `signDiag_eq_altSignDiag`, `pascalMatrix_mul`, `conj_pascalMatrix_mul_inv_eq`, `pascalMatrix_mulVec_eq_coeff_comp`, `pascalMatrix_self_similar_fine`, `pascalMatrix_self_similar_coarse` |
| `Papers/arxiv_2607_15141/DigitalNet.lean` | Sections 1, 2, 4, 5, 6 | `compoundMatrix`, `isLinearIndepRows_iff_compoundMatrix_det_ne_zero`, `isTMSNet_zero_digitalNetPoint_iff_compoundMatrix_det_ne_zero`, `isDigitalTSSequence_zero_iff_compoundMatrix_det_ne_zero`, `compoundMatrix_det_ne_zero_iff_of_mul_right`, `compoundMatrix_det_ne_zero_iff_of_diagonal_conj` |
| `Papers/arxiv_2607_15141/ArtinSchreierPoly.lean` | Sections 1, 3, 6, 7.2 | `shiftedPoly`, `ConsecutivePolyFamily`, `artinSchreierPoly`, `artinSchreierPoly_eq_artinSchreier`, `comp_X_add_C_artinSchreierPoly`, `irreducible_artinSchreierPoly_iff`, `artinSchreierFamily`, `irreducible_base5_example`, `card_consecutive_irreducible_le_sub_one`, `card_consecutive_irreducible_le_sub_one_of_poly`, `affineFamily` |
| `Papers/arxiv_2607_15141/SobolRecurrence.lean` | Sections 1, 2, 4 (Eqs. `\label{eq:faurelemieux}`) | `faureLemieuxQ`, `faureLemieuxFInv`, `faureLemieuxF`, `sobolBlock`, `blockToScalar`, `sobolInfinite`, `sobolMatrix`, `sobolMatrix_eq_init`, `isDigitalSeqNonDegenerate_sobolInfinite`, `det_sobolMatrix_mul`, `isUnit_det_sobolMatrix_of_blockTriangular`, `isUnit_det_sobolMatrix_one` |
| `Papers/arxiv_2607_15141/SobolPascal.lean` | Sections 4, 6 (Lemma 1 `\label{lemma:pascal}`, Eq. `\label{eq:rec}`) | `pascalTensorBlock`, `eq_pascalTensorBlock_of_rec`, `tensorPascalInfinite`, `sum_pascalTensorBlock_mul_sobolBlock`, `characteristicMatrix_block_eq_kronecker_pascalMatrix`, `sobolMatrix_mul_inv_eq_subMatrix_tensorPascalInfinite`, `sobolMatrix_mul_inv_one_eq_subMatrix_tensorPascalInfinite`, `pascalConjInit`, `subMatrix_tensorPascalInfinite_pascalConjInit_eq` |
| `Papers/arxiv_2607_15141/ZeroSequence.lean` | Sections 5, 6 (Theorem 2 `\label{thm:main}`, Faure's Theorem) | `tensorPascalEntry`, `blockVecToPoly`, `subMatrix_tensorPascalEntry_mulVec`, `forall_coeff_comp_X_add_C_eq_zero_iff_pow_dvd`, `shiftProdPoly`, `shiftProdPolyErase`, `compoundMatrix_tensorPascalEntry_det_ne_zero_of_le`, `isDigitalTSSequence_tensorPascalEntry_of_le`, `compoundMatrix_pascalMatrix_det_ne_zero`, `isDigitalTSSequence_pascalMatrix`, `compoundMatrix_diagonal_conj_pascalMatrix_det_ne_zero` |
| `Papers/arxiv_2607_15141/MainResults.lean` | Sections 5, 6, 7 (Theorem 2 `\label{thm:main}`, Proposition 3 `\label{prop:init}`, Section 7.2) | `isTMSNet_zero_sobolMatrix_iff_tensorPascalEntry`, `isDigitalTSSequence_sobolInfinite_of_le`, `isTSSequence_digitalSeqPoint_sobolInfinite_of_le`, `isDigitalTSSequence_sobolInfinite_pascalConjInit`, `isDigitalTSSequence_sobolInfinite_pascalConjInit_of_isDiag`, `artinSchreierSobolInfinite`, `isDigitalTSSequence_artinSchreierSobolInfinite`, `affineSobolInfinite`, `isDigitalTSSequence_affineSobolInfinite`, `combinedSobolPoly`, `combinedSobolInfinite`, `pascalConjInit_smul`, `card_normalizedNonzeroDiag`, `isDigitalTSSequence_artinSchreier_GF5`, `isDigitalTSSequence_artinSchreier_GF7`, `isDigitalTSSequence_artinSchreier_GF11` |
| `Papers/arxiv_2607_15141.lean` | All sections | Paper umbrella re-exporting all modules |
