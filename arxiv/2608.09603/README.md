# A Block Preconditioner with Two Parameters for Double Saddle Point Systems in Liquid Crystal Director Modeling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2608.09603v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

## Formalization Notes

The notes below record minor statement discrepancies observed while formalizing `arXiv:2608.09603v1`
(*"A block preconditioner with two parameters for double saddle point systems in liquid crystal
director modeling"* by Mehdi Makhdomi, Davod Khojasteh Salkuyeh, and Morad Ahmadnasab). In each
case, the liquid-crystal setting introduced in Section 1 (where `B B^T = I_m` holds when the
unit-vector director constraints are satisfied exactly) makes the authors' intended specialization
clear; we formalize both the general unnormalized statements and the normalized `B * B^T = 1`
statements, accompanied by compiling counterexamples on genuine matrix carriers satisfying all
standing assumptions of the paper.

### 1. Theorem 3 (Section 3, Eqs. (27) and (38)): Omitted `B B^T = I_m` Normalization

- **Source location**: Section 3, Theorem 3 statement (Eq. (27)) and proof (Eq. (38)), together
  with Section 1's unit-director remark.
- **Note**: Theorem 3 assumes only that `A` and `D` are SPD, `B` has full row rank, `C` is
  rank-deficient, `α, β > 0`, and `α / β ≤ (1 / 4) λ_min^2(A)` (Eq. (27)), and concludes that all
  eigenvalues of `Q_BPT^{-1} Ã` are real and positive. In the proof, Eq. (38) derives the general
  sufficient condition `α / β ≤ (λ_min(A) + λ_min(C^T D^{-1} C))^2 / (4 σ_max^4(B))`, and the next
  step specializes it using `σ_max(B) = 1` (from the exact unit-director normalization `B B^T = I_m`
  recalled in Section 1 and Theorem 3 Case 1), which is not listed among the hypotheses of Theorem 3.
  When `B` has full row rank with `B B^T` diagonal (as in Section 1) but `σ_max(B) > 1`,
  `Q_BPT^{-1} Ã` can admit non-real complex-conjugate eigenvalues even when
  `α / β ≤ (1 / 4) λ_min^2(A)`.
- **Counterexample and formalization**:
  - `Papers.arxiv_2608_09603.exists_bptPrecondMatrix_nonreal_eigenvalue_counterexample`
    (`Spectrum.lean`): on `n = Fin 4`, `m = Fin 1`, `p = Fin 2` (`m + p < n`) with `A = I_4`,
    `D = I_2`, `B = [2, 0, 0, 0]` (`B` full row rank and `B B^T = diag(4)` diagonal), `C = 0`
    (`IsRankDeficient C`), `α = 1 / 4`, and `β = 1` (`α / β = 1 / 4 ≤ (1 / 4) λ_min^2(A)`),
    `bptPrecondMatrix` has the non-real eigenvalue `μ = (9 + i √15) / 12`.
  - `Papers.arxiv_2608_09603.bptPrecondMatrix_spectrum_pos_and_mem_Ioc_of_maxEigenvalue` and
    `Papers.arxiv_2608_09603.bptPrecondMatrix_spectrum_of_mul_transpose_eq_one` (`Spectrum.lean`):
    prove both the general unnormalized bound via `λ_max(B^T B)^2 = σ_max(B)^4` (Eq. (38)) and the
    paper's exact bound under `B * Bᵀ = 1` (Eq. (27)).

### 2. Theorem 4, Case I (Eqs. (31)–(32), (45)) and Case II Display Eq. (49)

- **Source location**: Section 3, Theorem 3 Case 1 (Eqs. (31)–(32)), Theorem 4 Case I (Eq. (45)),
  and Theorem 4 Case II (Eqs. (49)–(50)).
- **Note**:
  1. At `μ = 1`, the expanded eigenvalue equations reduce exactly to `y = 0` and
     `C^T z = α B^T B x` (Eq. (31) and Eq. (45)). Left-multiplying by `B` under `B B^T = I_m` yields
     `B (x - (1 / α) C^T z) = 0` (Eq. (32), i.e., `x - (1 / α) C^T z ∈ N(B)`), which Theorem 4
     Case I states "for each `x, z` satisfying `x - (1 / α) C^T z ∈ N(B)`". Because `m < n`,
     left-multiplication by `B` has a nontrivial kernel: when `C^T z ∉ Range(B^T)`, a nonzero pair
     `(x, z)` can satisfy `B (x - (1 / α) C^T z) = 0` while `C^T z ≠ α B^T B x`, so `(x; 0; z)` is
     not a `μ = 1` eigenvector. In addition, if `B B^T ≠ I_m`, even the forward implication from
     `C^T z = α B^T B x` to `B (x - (1 / α) C^T z) = 0` need not hold.
  2. In Case II (`μ ≠ 1`), display Eq. (49) prints `- C^T D^{-1} C` instead of `+ C^T D^{-1} C`
     when substituting `z = D^{-1} C x` (Eq. (48)) into `(1 - μ) A x + ... + C^T z = 0` (Eq. (46));
     the immediately following scalar quadratic Eq. (50) uses the intended `+ β c` sign.
- **Counterexamples and formalization**:
  - `Papers.arxiv_2608_09603.exists_th4_case1_not_eigenvector_counterexample` (`Spectrum.lean`): on
    `n = Fin 4`, `m = Fin 1`, `p = Fin 2` (`m + p < n`) with `A = I_4`, `D = I_2`,
    `B = [1, 0, 0, 0]` (`B * Bᵀ = 1`), `C = [[0, 1, 0, 0], [0, 0, 0, 0]]` (`IsRankDeficient C`),
    `α = β = 1`, `x = 0`, and `z = (1, 0)`, one has `B *ᵥ (x - (1 / α) • (Cᵀ *ᵥ z)) = 0` while
    `bptPrecondMatrix *ᵥ vec3 x 0 z ≠ vec3 x 0 z`.
  - `Papers.arxiv_2608_09603.exists_th4_case1_unnormalized_counterexample` and
    `Papers.arxiv_2608_09603.exists_th4_eq49_sign_counterexample` (`Spectrum.lean`): exhibit a
    `μ = 1` eigenvector violating `B (x - (1 / α) C^T z) = 0` when `B B^T ≠ I_m`, and a `μ = 2`
    eigenvector under `B B^T = I_m` showing the printed `- C^T D^{-1} C` expression in Eq. (49) is
    nonzero.
  - `Papers.arxiv_2608_09603.bptPrecondMatrix_mulVec_vec3_eq_self_iff`,
    `Papers.arxiv_2608_09603.bptPrecondMatrix_mulVec_vec3_eq_self_imp_ker`,
    `Papers.arxiv_2608_09603.bptPrecondMatrix_mulVec_vec3_eq_self_iff_of_mul_transpose_eq_one`,
    `Papers.arxiv_2608_09603.bptPrecondMatrix_mulVec_vec3_eq_smul_iff_of_ne_one`, and
    `Papers.arxiv_2608_09603.bptPrecondMatrix_eigenpair_ne_one` (`Spectrum.lean`) establish the exact
    characterizations for both cases, instantiated on the two-cell liquid-crystal system in
    `Papers.arxiv_2608_09603.exists_liquidCrystal_theorem4_witness` (`Benchmarks.lean`).

### 3. Section 4 Frobenius Norm and `α_est^BPT` Formulas (Eq. (54)): Implicit `B B^T = I_m`

- **Source location**: Section 4, Frobenius approximation `Φ(α, β)` and Eq. (54).
- **Note**: Section 4 writes `‖Q_BPT - Ã‖_F^2 = (α^2 + β^2) m + ‖C‖_F^2` and
  `tr(C^T D̂^{-1} C) / tr(B B^T) = tr(C^T D̂^{-1} C) / m` (Eq. (54)) without restating `B B^T = I_m`
  (Section 1). For general full-row-rank `B` with `B B^T ≠ I_m`, the `(1, 1)` block contributes
  `α^2 ‖B^T B‖_F^2` rather than `α^2 m`, and `tr(B B^T)` need not equal `m`.
- **Counterexample and formalization**:
  - `Papers.arxiv_2608_09603.frobenius_norm_sq_bptQ_sub_dspMatrix_ne_of_mul_transpose_ne_one`
    (`ParameterSelection.lean`): on `Fin 4`, `Fin 1`, `Fin 2` with `B = [2, 0, 0, 0]` (`B` full row
    rank, `B B^T = diag(4)` diagonal) and rank-deficient `C ≠ 0`,
    `‖Q_BPT - Ã‖_F^2 ≠ (α^2 + β^2) m + ‖C‖_F^2` at `α = β = 1`.
  - `Papers.arxiv_2608_09603.frobenius_norm_sq_bptQ_sub_dspMatrix`,
    `Papers.arxiv_2608_09603.frobenius_norm_sq_bptQ_sub_dspMatrix_of_mul_transpose_eq_one`, and
    `Papers.arxiv_2608_09603.bptAlphaEst_eq_div_card_of_mul_transpose_eq_one`
    (`ParameterSelection.lean`) prove both the general formulas and their `B * Bᵀ = 1`
    specializations.

## Source & Attribution

- **Title**: *A block preconditioner with two parameters for double saddle point systems in liquid crystal director modeling*
- **Author(s)**: Mehdi Makhdomi, Davod Khojasteh Salkuyeh, Morad Ahmadnasab
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.09603 (`arXiv:2608.09603v1`); arXiv math.NA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every mathematical definition, block matrix construction, proposition, lemma, theorem, remark,
algorithmic solver formula, and parameter-selection identity in `arXiv:2608.09603v1` is formalized
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), alongside
reusable Horn–Johnson Theorem 7.7.3 matrix pencil spectral radius criteria in
`PaperLib.Analysis.Matrix.PencilSpectralRadius`. Empirical MATLAB runtime/iteration tables
(Tables 1–4) and floating-point eigenvalue/iteration plots (Figures 1–4) in Section 5 are numerical
experiments rather than mathematical theorems; the discrete liquid-crystal director constraint
structure, mesh/switching parameters, and an exact two-cell (`l = 2`) coupled system verifying all
main hypotheses and conclusions jointly are formalized in `Benchmarks.lean`. Minor statement
discrepancies where Section 3–4 formulas implicitly specialize to the unit-director normalization
`B B^T = I_m` (or print a sign typo in intermediate display Eq. (49)) are documented with compiling
counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2608_09603.lean`](Papers/arxiv_2608_09603/): top-level umbrella module exporting
  `Papers.arxiv_2608_09603`.
- [`Papers/arxiv_2608_09603/Defs.lean`](Papers/arxiv_2608_09603/Defs.lean):
  - Section 1: 1D liquid crystal free energy functional `liquidCrystalFreeEnergy` (Eq. (1)),
    rank-deficiency predicate `IsRankDeficient`, double saddle point matrix `dspMatrix` (Eq. (2)),
    `2 × 2` generalized saddle-point blockings `dspPartitionLeft` and `dspPartitionRight`,
    comparison preconditioners (`beikBenziTildePT`, `beikBenziHatPT`, `beikBenziPD`, `beikBenziPT`,
    `chenRenP`, `zhuTPBT`, `zhangBUT`, Eqs. (3)–(6)), and Proposition 1
    (`isUnit_dspMatrix_iff_hasFullRowRank`, `existsUnique_dspMatrix_mulVec`).
  - Section 2: BPT splitting matrices `bptQ` and `bptL` (Eqs. (7)–(8)), augmented SPD block
    `bptAugMatrix` (`posDef_bptAugMatrix`), nonsingularity `isUnit_bptQ`, explicit `3 × 3` inverse
    `bptQ_inv_eq_fromBlocks3`, Algorithm 1 exact block solver `bptSolve` (`bptQ_mulVec_bptSolve`,
    `bptSolve_eq_bptQ_inv_mulVec`), stationary iteration `bptIterMatrix` and `bptStep` (Eq. (9)),
    preconditioned matrix `bptPrecondMatrix`, and reduced `2 × 2` spectral matrix `bptGamma`
    (Eq. (25)).
- [`Papers/arxiv_2608_09603/Convergence.lean`](Papers/arxiv_2608_09603/Convergence.lean):
  - Section 2, Lemma 1: Young's quadratic root modulus criterion `quadratic_roots_norm_lt_one_iff`
    and `polynomial_quadratic_roots_norm_lt_one_iff`.
  - Section 2, Theorem 1 (Eqs. (10)–(24)): normalized real primal eigenvector set `bptEigPrimalSet`,
    eigenpair elimination and quadratic reduction lemmas, and exact stationary convergence
    equivalence `bpt_convergence_iff` (together with `bpt_convergence_iff_posDef`).
  - Section 2, Lemma 2 & Remark 1: Horn–Johnson Theorem 7.7.3 criteria
    `horn_johnson_posSemidef_iff_spectralRadius_le_one` and
    `horn_johnson_posDef_iff_spectralRadius_lt_one`, and unconditional convergence for all
    `α, β > 0` whenever `(A - Cᵀ * D⁻¹ * C).PosDef` ↔ `ρ(A⁻¹ Cᵀ D⁻¹ C) < 1`
    (`bpt_converges_of_sub_posDef`, `bpt_converges_of_spectralRadius_lt_one`).
- [`Papers/arxiv_2608_09603/Spectrum.lean`](Papers/arxiv_2608_09603/Spectrum.lean):
  - Section 3, Theorem 2 (Eqs. (25)–(26)): right-preconditioned block upper-triangular identity
    `dspMatrix_mul_bptQ_inv_eq`, characteristic polynomial factorization
    `charpoly_bptPrecondMatrix`, eigenvalue `1` multiplicity `≥ p`
    (`card_le_rootMultiplicity_one_bptPrecondMatrix`), and coincidence of remaining eigenvalues with
    `bptGamma` (`roots_charpoly_bptPrecondMatrix_complex`, `spectrum_bptPrecondMatrix_eq`).
  - Section 3, Theorem 3 (Eqs. (27)–(40)): vanishing minimum eigenvalue
    `minEigenvalue_transpose_mul_inv_mul_eq_zero` under `IsRankDeficient C`, general unnormalized
    spectral reality/positivity and `(0, 1 + λ_max(Cᵀ D⁻¹ C) / λ_min(A)]` bound
    `bptPrecondMatrix_spectrum_pos_and_mem_Ioc_of_maxEigenvalue` (Eq. (38)), normalized `B * Bᵀ = 1`
    bound `bptPrecondMatrix_spectrum_of_mul_transpose_eq_one` (Eq. (27)), and counterexample
    `exists_bptPrecondMatrix_nonreal_eigenvalue_counterexample`.
  - Section 3, Theorem 4 (Eqs. (41)–(50)): Case I (`μ = 1`) and Case II (`μ ≠ 1`) eigenpair
    characterizations (`bptPrecondMatrix_mulVec_vec3_eq_self_iff`,
    `bptPrecondMatrix_mulVec_vec3_eq_self_iff_of_mul_transpose_eq_one`,
    `bptPrecondMatrix_mulVec_vec3_eq_smul_iff_of_ne_one`, `bptPrecondMatrix_eigenpair_ne_one`) and
    counterexamples (`exists_th4_case1_not_eigenvector_counterexample`,
    `exists_th4_case1_unnormalized_counterexample`, `exists_th4_eq49_sign_counterexample`).
- [`Papers/arxiv_2608_09603/ParameterSelection.lean`](Papers/arxiv_2608_09603/ParameterSelection.lean):
  - Section 4 (Eqs. (51)–(55)): Frobenius norm approximation identities
    `frobenius_norm_sq_bptQ_sub_dspMatrix` and
    `frobenius_norm_sq_bptQ_sub_dspMatrix_of_mul_transpose_eq_one` (with counterexample
    `frobenius_norm_sq_bptQ_sub_dspMatrix_ne_of_mul_transpose_ne_one`), preconditioned trace
    reduction `trace_bptPrecondMatrix_sub_one` (Eqs. (51)–(53)), `bptAlphaEst` (Eq. (54)),
    Sherman–Morrison–Woodbury relation `mul_bptAugMatrix_inv_mul_transpose_eq`, and `bptBetaEst`
    characterization (Eq. (55)).
  - Section 5: baseline TPBT and BUT parameter estimators `tpbtAlphaEst`, `tpbtBetaEst`,
    `butAlphaEst`, and `butBetaEst`.
- [`Papers/arxiv_2608_09603/Benchmarks.lean`](Papers/arxiv_2608_09603/Benchmarks.lean):
  - Section 5 (Examples 1–2): discrete liquid crystal director unit-vector constraints
    `liquidCrystalUnitDirectorConstraint`, normalized Jacobian `liquidCrystalDirectorJacobian`
    (`liquidCrystalDirectorJacobian_mul_transpose`), switching and mesh parameters, joint two-cell
    (`l = 2`, `n = 6, m = 2, p = 2`) benchmark `exists_liquidCrystal_joint_bpt_benchmark`, and
    Theorem 4 Case I / Case II witness `exists_liquidCrystal_theorem4_witness`.
