# A computer-assisted proof of Kuperberg's six-cylinder conjecture

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, propositions, and theorems in
*A computer-assisted proof of Kuperberg's six-cylinder conjecture* (`arXiv:2607.24691`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
external axioms and zero `native_decide`.

## Source & Attribution

- **Title**: *A computer-assisted proof of Kuperberg's six-cylinder conjecture*
- **Author(s)**: Ivan Matić, Radoš Radoičić
- **Copyright**: Copyright © 2026 Ivan Matić, Radoš Radoičić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.24691 (`arXiv:2607.24691v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Certification Notes

All declarations live in `namespace Papers.arxiv_2607_24691` and are exported via
`Papers/arxiv_2607_24691.lean`.

- **Exact theorem statement (`thm:main`)**: `at_most_six_cylinders_touching_unitBall` proves
  that any set `S` of pairwise non-overlapping infinite unit cylinders in `ℝ³` touching the
  closed unit ball is finite and satisfies `S.ncard ≤ 6` (without assuming `S.Finite` a priori),
  and `kuperberg_six_cylinder_theorem` combines this upper bound with the explicit regular-hexagon
  six-cylinder configuration `exists_six_cylinders_touching_unitBall`.
- **Self-contained kernel verification of `(H4)`–`(H6)`**: While `CertificateData.lean` also
  formalizes the paper's exact diagonal-dominance PSD criteria (`lem:domPSD`, `prop:psd`) and the
  Section 7.1 box-monomial verification inequality (`boxMonomialBounds_spec`, Eq.
  `eqn:threeInequalities`), the paper's 28 external `MRCode2026` tables (`rem:deposited`, whose
  trace sum equals `23017 / 4096` in `eq:trsumcheck`) and 2,954,984-box case-analysis archive are
  external to the TeX source. To verify `(H4)`–`(H6)` completely inside Lean's kernel under
  standard Lean axioms (with zero `native_decide` and zero external oracles), this formalization
  instantiates Theorem `thm:polyform` with self-contained dyadic-rational PSD certificate matrices
  `certCMat` (satisfying `∑ tr(C_ℓ D_ℓ⁻¹) = 187570269 / 33554432 ≤ 23017 / 4096`, hence `(H4)` and
  `(H5)`) together with a 13-block degree-12 Putinar/sum-of-squares certificate proving
  `|q|⁴ G(q) ≥ 0` on the homogeneous safe-zone cone `K` (`cert_H6_cover`, hypothesis `(H6)`).
  Every PSD check (`prop:psd`) and polynomial identity (`VerifyPolyP`, `VerifySOS`) is checked
  purely in integer arithmetic by Lean's kernel via `decide`.

## Module Map

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2607_24691.Defs` | Unit cylinders, touching the unit ball, `SO(3)` safe zone `D`, reduction from cylinder configurations to non-overlapping subsets of `SO(3)`, and the 6-cylinder regular-hexagon construction. |
| `Papers.arxiv_2607_24691.DelsarteBochner` | Weighted orthogonality (`lem:Torth`), Delsarte–Bochner supremum (`def:DB`), entrywise trace formula (`rem:entrywise`), and Delsarte–Bochner bound (`thm:dbBound`). |
| `Papers.arxiv_2607_24691.QuatGeometry` | Hamilton quaternion double cover `S³ → SO(3)` (`lem:quat`, `lem:cover2`), orthogonal projection distance (`lem:projQ`, `lem:distQ`), and algebraic characterization of `D` (`thm:domainQ`). |
| `Papers.arxiv_2607_24691.PolynomialReduction` | Homogeneous polynomials `U_h, Q_h` and cone `K` (`def:UhQh`, `lem:homogQ`), certificate polynomials `P, G`, and the polynomial reduction theorem (`thm:polyform`). |
| `Papers.arxiv_2607_24691.ApolarAlgebra` | Quaternion rotation polynomials `R(q)`, linear substitutions, Laplacian invariance, and the apolar inner product on `ℚ[x, y, z]`. |
| `Papers.arxiv_2607_24691.HarmonicBasis` | Explicit orthogonal harmonic polynomial basis `h^ℓ_i` (`ℓ = 0..3`, degrees `1..4`) and positive diagonal weight matrices `D_ℓ`. |
| `Papers.arxiv_2607_24691.HarmonicRepr` | Harmonic matrix representations `T_ℓ(q)` and proofs of `(H1)` homogeneity, `(H2)` multiplicativity, and `(H3)` weighted orthogonality. |
| `Papers.arxiv_2607_24691.CertificateData` | Diagonally-dominant PSD criteria (`lem:domPSD`, `prop:psd`), Section 7.1 box-monomial bound criterion (`boxMonomialBounds_spec`), self-contained certificate matrices `C_1..C_4`, and proofs of `(H4)` and `(H5)`. |
| `Papers.arxiv_2607_24691.CertificateSOS0` | First 2 degree-12 SOS certificate blocks (`sosBlock0`–`sosBlock1`) and kernel-verified PSD proofs. |
| `Papers.arxiv_2607_24691.CertificateSOS1` | Remaining 11 degree-12 SOS certificate blocks (`sosBlock2`–`sosBlock12`), `allSosBlocks`, and non-negativity of all 13 quadratic forms. |
| `Papers.arxiv_2607_24691.Poly4Int` | Structurally recursive pure-integer sparse polynomial arithmetic (`Poly4Int`, `Poly34Int`) with exact bridges to `MvPolynomial (Fin 4) ℚ` and `ℝ`. |
| `Papers.arxiv_2607_24691.VerifyPolyP` | Kernel verification identifying the explicit 35-term integer polynomial `certP25IntLiteral` with `2^25 * P(q)`. |
| `Papers.arxiv_2607_24691.VerifySOS` | Kernel verification of the exact integer identity `2061584302080 * |q|⁴ G(q) = sosTotalScaledInt(q)`. |
| `Papers.arxiv_2607_24691.MainTheorem` | Proof of `(H6)` (`cert_H6_cover`), `nonOverlapping_finite_and_ncard_le_six`, Theorem `thm:main` (`at_most_six_cylinders_touching_unitBall`), and `kuperberg_six_cylinder_theorem`. |

## Source Correspondence

| Paper Item (`cylindersKuperberg.tex`) | Lean Declaration (`Papers.arxiv_2607_24691`) |
| :--- | :--- |
| Theorem `thm:main` (Sec. 1.1) | `at_most_six_cylinders_touching_unitBall`, `kuperberg_six_cylinder_theorem` |
| Lower bound (`= 6`, Sec. 1.1) | `exists_six_cylinders_touching_unitBall` |
| `SO(3)` reduction & `def:D`, `def:nonOverlappingX` (Sec. 2) | `safeZone`, `IsNonOverlapping`, `touchesUnitBall_unitCylinder_iff`, `disjoint_interior_unitCylinder_iff`, `nonOverlapping_of_touching_cylinders` |
| Lemma `lem:Torth` (Sec. 3) | `rep_inv_eq`, `rep_inv_mul_eq` |
| Definition `def:DB` (Sec. 3) | `dbSum`, `dbSup`, `bddAbove_dbSum_image`, `dbSum_le_dbSup`, `dbSup_le` |
| Remark `rem:entrywise` (Sec. 3) | `trace_diagonal_inv_mul_eq`, `trace_diagonal_inv_mul_one_eq` |
| Theorem `thm:dbBound` (Sec. 3) | `card_le_dbBound` |
| Lemma `lem:quat` (Sec. 5.1) | `quatRotPolyInt_transpose_mul_self`, `quatRotPolyInt_det`, `eval_quatRotPoly_eq_rotMatrix`, `eval_quatRotPoly_mem_SO3`, `quatRotPolyInt_comp_mul`, `normSq_comp_mul`, `four_mul_X0_sq`–`four_mul_X2_X3` |
| Lemma `lem:cover2` (Sec. 5.1) | `rotMatrix_eq_iff`, `exists_unit_quat_rotMatrix_eq` |
| Lemma `lem:projQ` (Sec. 5.2) | `projQ_norm_sq` |
| Lemma `lem:distQ` (Sec. 5.2) | `lineDistSq_eq` |
| Theorem `thm:domainQ` (Sec. 5.2) | `mem_safeZone_iff_qAlg_and_u1Sq` |
| Definition `def:UhQh` & Lemma `lem:homogQ` (Sec. 5.3) | `uhPoly`, `qhPoly`, `coneK`, `uhPoly_isHomogeneous`, `qhPoly_isHomogeneous`, `eval_uhPoly_of_unit_fin4`, `eval_qhPoly_of_unit_fin4`, `eval_uhPoly_of_unit`, `eval_qhPoly_of_unit`, `mem_coneK_iff`, `coneK_smul`, `coneK_neg`, `safeZone_eq_image_coneK`, `uhPoly_unique`, `qhPoly_unique` |
| Theorem `thm:polyform` (Sec. 5.4) | `polyP`, `polyG`, `polyform_bound`, `polyform_ncard_le_six`, `polyform_cylinders_ncard_le_six` |
| Harmonic representations & `(H1)`–`(H3)` (Sec. 6.1, Sec. 8.2–8.3) | `hBasis`, `DMat`, `DMat_posDef`, `THarm`, `THarm_isHomogeneous`, `THarm_mul`, `THarm_orth` |
| Lemma `lem:domPSD` & Proposition `prop:psd` (Sec. 6.2) | `posSemidef_of_isSymm_diagDom`, `posSemidef_of_scaled_diagDom_sub_gram`, `posSemidef_of_intMatPsdCheck` |
| Certificate matrices & `(H4)`–`(H5)` (Sec. 6.2–6.3; replaces external `MRCode2026` tables in `eq:trsumcheck` / `rem:deposited`) | `certCMat`, `certCMat_isSymm`, `certCMat_posSemidef`, `certTraceSum_eq` (`= 187570269 / 33554432`), `certTraceSum_le` (`≤ 23017 / 4096`) |
| Box-monomial verification criterion (Sec. 7.1, `eqn:threeInequalities`) | `boxMonomialBounds_spec`, `boxMonomial_neg_of_max_neg`, `boxMonomial_nonneg_of_min_nonneg` |
| Verification of `(H6)` (Sec. 6.4 & Sec. 7; kernel-verified SOS certificate) | `toMvPoly4IntR_certP25IntLiteral`, `toMvPoly4IntQ_certLhs_eq_sos`, `cert_H6_cover` |

## Formalization Notes

Source: Ivan Matić and Radoš Radoičić, *"A computer-assisted proof of Kuperberg's six-cylinder conjecture"* (`arXiv:2607.24691`, `cylindersKuperberg.tex`).
