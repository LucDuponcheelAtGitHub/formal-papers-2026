# Constant Chern Holomorphic Sectional Curvature on Two-Step Solvmanifolds (`arXiv:2610.34820`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Shanlin Guan and Yuqin Guo, *"Constant Chern holomorphic sectional curvature on two-step solvmanifolds"* (`arXiv:2610.34820`).

## Formalization Notes

Formalized from `Constant_Chern_holomorphic_sectional_curvature_on_two-step_solvmanifolds.tex` (`arXiv:2610.34820`).

### 1. Typographical Index Permutation in Eq. (7)

- **Location**: `arXiv:2610.34820`, Section 2, line 126, Eq. (7) (, citing S. Chen and F. Zheng, *"Streets--Tian conjecture holds for 2-step solvmanifolds"*, Eq. (5)).
- **Note**: Eq. (7) prints the first summand inside the sum over $r$ as $C_{ik}^r \overline{D_{r\ell}^j}$:
  $$\sum_r \bigl(C_{ik}^r \overline{D_{r\ell}^j} - C_{rk}^j \overline{D_{r\ell}^i} + C_{ri}^j \overline{D_{r\ell}^k} - D_{ri}^\ell \overline{D_{jr}^k} + D_{rk}^\ell \overline{D_{jr}^i}\bigr) = 0.$$
  Applying the Jacobi identity $[e_i, [e_k, \bar e_\ell]] + [e_k, [\bar e_\ell, e_i]] + [\bar e_\ell, [e_i, e_k]] = 0$ and extracting the coefficient of $\bar e_j$ via Eq. (2) gives $\overline{D_{j\ell}^r}$ (rather than $\overline{D_{r\ell}^j}$) in the first summand:
  $$\sum_r \bigl(C_{ik}^r \overline{D_{j\ell}^r} - C_{rk}^j \overline{D_{r\ell}^i} + C_{ri}^j \overline{D_{r\ell}^k} - D_{ri}^\ell \overline{D_{jr}^k} + D_{rk}^\ell \overline{D_{jr}^i}\bigr) = 0.$$
- **Counterexample (`Papers.arxiv_2610_34820.Counterex6D`)**: In `Papers/arxiv_2610_34820/FrameAndDecomposition.lean`, `Counterex6D` is the 6-dimensional real Lie algebra $\mathbb C^3$ with Lie bracket $[(a_1, a_2, a_3), (b_1, b_2, b_3)] = (0, 0, \mathrm{Re}(a_1) b_2 - \mathrm{Re}(b_1) a_2)$, standard complex structure $J(z_1, z_2, z_3) = (i z_1, i z_2, i z_3)$, and Euclidean inner product. This example satisfies all standing hypotheses of the paper: it is finite-dimensional (`finrank_counterex6D`), two-step solvable and in fact two-step nilpotent (`isTwoStepSolvable_counterex6D`), unimodular (`instIsUnimodularCounterex6D`), and Hermitian (`isHermitianLieAlgebra_counterex6D`), with unitary $(1,0)$ basis `counterex6DBasis` (`counterex6DBasis_unitary`). For $(i, j, k, \ell) = (0, 1, 1, 0)$, the literal expression `literalEq7` evaluates to $-1/2 \ne 0$ (`counterex6D_literal_eq7_at_0110`, `counterex6D_literal_eq7_ne_zero`).
- **Repair and Downstream Effect**: Theorem `jacobi_eq7_repaired` proves the corrected identity with $C_{ik}^r \overline{D_{j\ell}^r}$ for every Hermitian Lie algebra and $(1,0)$ basis (and `counterex6D_jacobi_eq7_repaired` verifies it on `Counterex6D`). All subsequent arguments in the paper remain unaffected: Section 3 invokes Eq. (7) only when $C = 0$, in which case the first three summands vanish identically.

## Source & Attribution

- **Title**: *Constant Chern holomorphic sectional curvature on two-step solvmanifolds*
- **Author(s)**: Shanlin Guan, Yuqin Guo
- **Copyright**: Copyright © 2026 Shanlin Guan, Yuqin Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34820 (`arXiv:2610.34820v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, equations, intermediate lemmas, propositions, theorems, and corollaries of `arXiv:2610.34820` are formalized inside `namespace Papers.arxiv_2610_34820` and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), including:

- **Theorem 1.1 (`thm_main`, `thm_main_eq_zero`, `thm_compact_solvmanifold_of_quotientIsometry`)**: For any compact two-step Lie-Hermitian solvmanifold $M = \Gamma \backslash G$ whose left-invariant Hermitian structure has constant Chern holomorphic sectional curvature, the derived algebra $\mathfrak g'$ is $J$-invariant ($J\mathfrak g' = \mathfrak g'$), the Chern holomorphic sectional curvature vanishes identically ($H \equiv 0$), and the Chern curvature vanishes identically ($R = 0$). In particular, the pure type II Chern-flatness step (applied via Huang–Zheng in the paper) is proved directly in Lean (`pureTypeII_constChernHSC_flat`, `pureTypeII_constChernHSC_eq_zero`) without any external axiom.
- **Theorem 1.2 (`thm_mixed`)**: No unimodular two-step solvable Hermitian Lie algebra of mixed Freibert–Swann type admits constant Chern holomorphic sectional curvature.
- **Section 5 Corollary (`cor_unimodular_twoStep_constChernHSC_derived_invariant`)**: Every unimodular two-step solvable Hermitian Lie algebra with constant Chern holomorphic sectional curvature satisfies $J\mathfrak g' = \mathfrak g'$.
- **Pure Types I and III (`thm_pureI`, `thm_pureIII`)**: Non-existence of constant Chern holomorphic sectional curvature in the nonabelian pure type I and pure type III cases.
- **Compact Nonabelian Witness (`iwasawa_witness_thm_main`, `iwasawa_compact_nonabelian_chernFlat`)**: Joint verification of all hypotheses on the compact 6-dimensional Iwasawa manifold $\Gamma \backslash H_{\mathbb C}$ (`TauCeti.IwasawaContactManifold`).

A typographical index permutation in Eq. (7) of the preprint is documented with a 6-dimensional counterexample (`Counterex6D`) and proved repair (`jacobi_eq7_repaired`) in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_34820.lean` | Root umbrella module re-exporting all 13 paper modules |
| `Papers/arxiv_2610_34820/ChernCurvature.lean` | Hermitian Lie algebras `(L, J, g)`, `(1,0)`/`(0,1)` complexification, intrinsic Lie-algebraic Chern connection and curvature, symmetrized curvature `symmChernCurv4`, Chern HSC, and Eq. (5) polarization |
| `Papers/arxiv_2610_34820/FrameAndDecomposition.lean` | `(1,0)` structure constants (`structC`, `structD`), frame matrices (`metricMat`, `connMatA`, `connMatB`, `curvMat`), Eqs. (2)–(10), `Counterex6D` counterexample and repair of Eq. (7), Lemma 2.1 (`lem_positive`), and Lemma 2.2 |
| `Papers/arxiv_2610_34820/FreibertSwann.lean` | Freibert–Swann decomposition `𝔤 = 𝔥 ⊕ (V ⊕ JV) ⊕ W`, pure/mixed type predicates (`IsPureTypeI`, `IsPureTypeII`, `IsPureTypeIII`, `IsMixedFreibertSwannType`), and `AdmissibleFrame` specification |
| `Papers/arxiv_2610_34820/AdmissibleFrame.lean` | Construction of Chen–Zheng admissible frames (`exists_admissibleFrame`), block metric Eq. (31), two-step solvable relations Eqs. (20) and (32)–(34), and the commutative associative algebra `(V, ∘)` |
| `Papers/arxiv_2610_34820/PureTypeI.lean` | Section 3: abelian `J` (Eq. (12)), nilpotent algebra `(𝔤', ∘)` (`prop_pureI_algebra`), and `thm_pureI` |
| `Papers/arxiv_2610_34820/PureTypeIII.lean` | Section 4: quotient complex structure (`prop_pureIII_algebra`), vanishing lemma (`lem_pureIII_zero`), and `thm_pureIII` |
| `Papers/arxiv_2610_34820/PureTypeII.lean` | Pure type II (`J𝔤' = 𝔤'`) two-step solvable Chern flatness (`pureTypeII_constChernHSC_flat`, `pureTypeII_constChernHSC_eq_zero`) |
| `Papers/arxiv_2610_34820/MixedTypeZero.lean` | Section 5: Lemma 5.1 (`lem_mixed_zero`, Eq. (35)), middle-direction block matrices, and unimodularity trace Eq. (39) |
| `Papers/arxiv_2610_34820/MixedTypeTrace.lean` | Section 5: Lemma 5.2 (`lem_trace_identity`, Eqs. (40)–(44)) and Lemma 5.3 (`lem_nilpotent`, Eq. (45)) |
| `Papers/arxiv_2610_34820/MixedType.lean` | Section 5: Lemma 5.4 (`lem_annihilator`), Lemma 5.5 (`lem_E_zero`), and Theorem 1.2 (`thm_mixed`) |
| `Papers/arxiv_2610_34820/HermitianManifoldChern.lean` | Manifold-level Chern connection, curvature tensor, `manifoldChernHSC`, and transport along pseudoholomorphic local Riemannian isometries |
| `Papers/arxiv_2610_34820/LeftInvariantChern.lean` | Bridge between left-invariant Hermitian structures `(J, g)` on a Lie group `G` and `(GroupLieAlgebra I G, lieComplexEnd J, lieMetric)` |
| `Papers/arxiv_2610_34820/Solvmanifold.lean` | Section 5 Corollary, quotient descent of left-invariant Hermitian structures, Theorem 1.1 (`thm_main`, `thm_main_eq_zero`, `thm_compact_solvmanifold_of_quotientIsometry`), and Iwasawa witness |

## Source Correspondence

| Source Reference (`arXiv:2610.34820`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Eq. (1) (Freibert–Swann splitting) | `fsDeriv`, `fsH`, `fsV`, `fsW`, `fsDeriv_eq_fsH_sup_fsV`, `fsH_sup_fsV_sup_J_sup_fsW_eq_top` |
| Section 1, Theorem 1.1 (`thm:main`) | `thm_main`, `thm_main_eq_zero`, `thm_compact_solvmanifold_of_quotientIsometry` |
| Section 1, Theorem 1.2 (`thm:mixed`) | `thm_mixed` |
| Section 2, Eqs. (2)–(5) | `structC`, `structD`, `chernCurv4_unitary`, `symmChernCurv4`, `hasConstChernHSC_iff_symmChernCurv4` |
| Section 2, Lemma 2.1 (`lem:positive`) | `lem_positive` |
| Section 2, Eqs. (6)–(10) | `jacobi_eq6`, `jacobi_eq7_repaired`, `isUnimodular_iff_sum_structC_add_structD`, `connMatA`, `connMatB`, `curvMat` |
| Section 2, Lemma 2.2 (`lem:algebra`) | `lem_algebra_nilpotent_of_trace_eq_zero`, `lem_algebra_exists_idempotent_of_not_nilpotent`, `lem_algebra_exists_idempotent_of_sq_eq_self` |
| Section 3, Eqs. (11)–(12) & Prop. 3.1 (`prop:pureI-algebra`) | `pureIMul`, `pureI_bracket_J_J`, `pureI_bracket_J_left`, `prop_pureI_algebra` |
| Section 3, Theorem 3.2 (`thm:pureI`) | `thm_pureI` |
| Section 4, Eqs. (19)–(22) & Prop. 4.1 (`prop:pureIII-algebra`) | `prop_pureIII_algebra`, `vMatL`, `vMul` |
| Section 4, Lemma 4.2 (`lem:pureIII-zero`) | `lem_pureIII_zero` |
| Section 4, Theorem 4.3 (`thm:pureIII`) | `thm_pureIII` |
| Section 5, Eqs. (31)–(39) & Lemma 5.1 (`lem:mixed-zero`) | `metricMat_transpose_inv_eq`, `lem_mixed_zero`, `mixed_trace_p_sub_conj` |
| Section 5, Lemma 5.2 (`lem:trace-identity`) | `lem_trace_identity` |
| Section 5, Lemma 5.3 (`lem:nilpotent`) | `lem_nilpotent` |
| Section 5, Lemma 5.4 (`lem:annihilator`) | `lem_annihilator` |
| Section 5, Lemma 5.5 (`lem:E-zero`) | `lem_E_zero` |
| Section 5, Corollary (`J\mathfrak g' = \mathfrak g'`) | `cor_unimodular_twoStep_constChernHSC_derived_invariant`, `cor_unimodular_twoStep_constChernHSC_flat`, `cor_unimodular_twoStep_constChernHSC_eq_zero` |
