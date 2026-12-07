# Certifying Unknown-Basis Pure-State Entanglement Dimensionality with Few Measurement Settings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Changhao Yi, *"Certifying unknown-basis pure-state entanglement dimensionality with few measurement settings"* (`arXiv:2601.11040`; source TeX title *"Certifying entanglement dimensionality by random Pauli sampling"*), proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *Certifying unknown-basis pure-state entanglement dimensionality with few measurement settings*
- **Author(s)**: Changhao Yi
- **Copyright**: Copyright © 2026 Changhao Yi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11040 (`arXiv:2601.11040`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled mathematical definition, lemma, proposition, theorem, and corollary in `main.tex` (`arXiv:2601.11040`) is formally proved under standard Lean axioms inside `namespace Papers.arxiv_2601_11040`, exported via `Papers/arxiv_2601_11040.lean`. Section 5 of the paper reports numerical Monte Carlo illustrations on a 12-qubit system rather than deductive claims; the deterministic Frobenius-norm and depolarizing-noise remarks of Section 4 are formalized alongside Proposition 1.

In addition to the paper's own arguments, the supporting pillars cited in the appendices—Lieb's concavity theorem, Tropp's matrix Chernoff tail bound (Vershynin Theorem 5.41 / Theorem 3), Lévy's spherical concentration lemma (Lemma 4), and Vershynin's sub-Gaussian operator-norm bound—are all proved or instantiated unconditionally from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`.

## Module Structure

- `Papers/arxiv_2601_11040.lean` — Root export module.
- `Papers/arxiv_2601_11040/PauliBasis.lean` — Single-qubit and $n$-qubit Weyl–Heisenberg Pauli operators (`pauliY`, `singlePauli`, `pauliWeyl`), Hermitian operator bases (`IsHermitianOperatorBasis`), unitary matrix-element transforms (`leftUnitaryMatrix`, `rightUnitaryMatrix`), SWAP completeness, and one-qubit phase witnesses.
- `Papers/arxiv_2601_11040/CorrelationMatrix.lean` — Bipartite amplitude reshaping (`bipartiteMatrix`), Schmidt rank (`schmidtRank`), SVD-based Schmidt decomposition (`exists_schmidtDecomposition`), correlation matrices (`correlationMatrix`, `projectedCM`), **Lemma 1** (`rank_correlationMatrix_eq_sq`), and the certification inequality (`schmidtRank_gt_of_rank_projectedCM_gt`).
- `Papers/arxiv_2601_11040/FrameReduction.lean` — Tight frame vectors (`frameVec`, `diagUnitVec`, `projFrameVec`), coherence parameter (`muZero`) with worst-case bound $\mu_0 \le d\chi$ (`muZero_le_card_mul_chi`), projected-CM rank reduction (`rank_projectedCM_eq_sq_of_projFrame_full_rank`), Frobenius norm $\|T\|_F^2 = d^2$ (`frobenius_norm_sq_correlationMatrix`), and depolarizing-noise transparency (`rank_depolarizedProjectedCM_le`).
- `Papers/arxiv_2601_11040/LiebConcavity.lean` — Joint convexity of Umegaki relative entropy (`relativeEntropy_add_le`, deduced from Petz's partial-trace monotonicity in `TauCeti`), Lieb's concavity theorem (`concaveOn_liebTraceExp`), and Loewner/spectral helpers.
- `Papers/arxiv_2601_11040/MatrixChernoff.lean` — Tropp's master tail bound (`integral_re_trace_exp_sum_le`), **Theorem 3** (`vershynin_minSingularValue_tail_explicit` with explicit $c = 1/2$ and existential `vershynin_minSingularValue_tail`), and **Corollary 2** (`isotropic_sample_full_rank` and `isotropic_sample_full_rank_of_two_le`).
- `Papers/arxiv_2601_11040/LevyLemma.lean` — Lipschitz Gaussian concentration (`hasSubgaussianMGF_stdGaussian_of_lipschitzWith`, via smooth approximation in `TauCeti`) and **Lemma 4** (`levy_lemma_complex_tight` and `levy_lemma`).
- `Papers/arxiv_2601_11040/HaarCoherence.lean` — Lipschitz bounds (`lipschitzWith_two_abs_inner_self`, `lipschitzWith_one_abs_inner_left`, `lipschitzWith_two_re_inner_self`), **Lemma 2** (`haar_state_max_pauli_tail`), normalized Haar probability measure on $U(d)$ (`haarUnitaryMeasure`), column sphere marginal (`map_haarUnitaryMeasure_apply_eq_uniformSphere`), and **Lemma 3** (`haar_unitary_muU_tail`).
- `Papers/arxiv_2601_11040/MainTheorems.lean` — Uniform i.i.d. sampling (`uniformTupleMeasure`, `nonIdUniformSample`), **Theorem 2** (`theorem_main`, `theorem_main_one`), **Corollary 1** (`corollary_main`, `corollary_main_one`), full bipartite projected-CM recovery (**Theorem 1 [Informal]**, `projectedCM_worst_case_recovery` and `projectedCM_haar_rotated_recovery`), and **Proposition 1** (`noise_singularValues_bound`, `noise_singularValues_high_prob`, `perturbedCM_singularValues_high_prob`).
- `Papers/arxiv_2601_11040/ComputationalBasis.lean` — Appendix E computational-basis block decomposition (`shiftedSet`, `sumset`, `compFrameVec`, `projCompFrameVec`), block orthogonality and rank additivity (`finrank_span_compFrameVec_eq_sum`, `finrank_span_projCompFrameVec_eq_sum`), character orthogonality (`sum_neg_one_pow_bitDot_mul`), **Lemma 5** (Appendix E, `computational_basis_block_full_rank`, `computational_basis_block_full_rank_of_two_le`), projected $x = 0$ block (`computational_basis_zero_block_full_rank`), and exact worst-case sharpness $\mu_0 = d\chi$ (`muZero_computational_basis_eq`).
- `Papers/arxiv_2601_11040/Witnesses.lean` — Concrete non-degenerate intended-domain non-vacuity witnesses (`bellState`, `fin2Pauli`, `witness_lemma1_bellState`, `witness_theorem_main_bellState`, `witness_corollary_main_bellState`, `witness_computational_basis_bell`, `witness_proposition1_noise`).

## Mapping of Source Results to Lean Declarations

All Lean declarations reside in `namespace Papers.arxiv_2601_11040`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Lemma 1 (`main.tex:238-240`) | `rank_correlationMatrix_eq_sq`, `correlationMatrix_unitary_factorization` |
| Certification inequality (`main.tex:246`) | `rank_projectedCM_le_sq`, `schmidtRank_gt_of_rank_projectedCM_gt` |
| Theorem 1 [Informal] (`main.tex:250-252`) | `projectedCM_worst_case_recovery`, `projectedCM_haar_rotated_recovery` |
| Frame reduction (`main.tex:267-288`) | `sum_frameVec_outer_eq_one`, `sum_projFrameVec_outer_eq`, `finrank_span_frameVec_insert_id`, `rank_projectedCM_eq_sq_of_projFrame_full_rank` |
| Theorem 2 (`main.tex:291-300`) | `theorem_main`, `theorem_main_one` |
| Worst-case coherence bound (`main.tex:301`) | `muZero_le_card_mul_chi`, `muZero_computational_basis_eq` |
| Corollary 1 (`main.tex:305-315`) | `corollary_main`, `corollary_main_one` |
| Proposition 1 (`main.tex:325-327`) | `noise_singularValues_bound`, `noise_singularValues_high_prob`, `perturbedCM_singularValues_high_prob` |
| Frobenius norm & depolarizing transparency (`main.tex:328-331`) | `frobenius_norm_sq_correlationMatrix`, `rank_depolarizedProjectedCM_le` |
| Theorem 3 (Appendix A, `main.tex:402-408`) | `vershynin_minSingularValue_tail_explicit`, `vershynin_minSingularValue_tail` |
| Corollary 2 (Appendix A, `main.tex:412-420`) | `isotropic_sample_full_rank`, `isotropic_sample_full_rank_of_two_le` |
| Appendix B Pauli properties (`main.tex:434-468`) | `isHermitianOperatorBasis_pauliWeyl`, `pauliWeyl_mulVec_ket`, `pauliWeyl_commute_rel` |
| Lemma 2 (Appendix D.2, `main.tex:545-550`) | `haar_state_pauli_tail`, `haar_state_max_pauli_tail` |
| Lemma 3 (Appendix D.2, `main.tex:562-567`) | `haar_unitary_muU_tail` |
| Lemma 4 (Appendix D.3, `main.tex:575-580`) | `levy_lemma_sphere`, `levy_lemma_complex_tight`, `levy_lemma` |
| Appendix D.3 Lipschitz bounds (`main.tex:581`) | `lipschitzWith_two_abs_inner_self`, `lipschitzWith_one_abs_inner_left`, `lipschitzWith_two_re_inner_self` |
| Lemma 5 (Appendix E, `main.tex:673-678`) & $x = 0$ block (`main.tex:692`) | `computational_basis_block_full_rank`, `computational_basis_block_full_rank_of_two_le`, `computational_basis_zero_block_full_rank` |

## Upstream Libraries Reused

- **`Cslib` & `CslibFrontier`**: `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.ket`, `Cslib.Quantum.prodState`, `Cslib.Quantum.kronecker_mulVec_prodState`, `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.toMeasure_pi`, and unitary-group characterizations in `CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`.
- **`TauCeti`**: `Matrix.PosDef.relativeEntropy_partialTraceRight_le` (Petz partial-trace monotonicity), `Matrix.PosSemidef.re_trace_sub_trace_le_relativeEntropy` (Klein's inequality), `Matrix.exists_unitary_mul_diagonal_mul_unitary` (complex SVD), `LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero` & `LinearMap.abs_singularValues_sub_singularValues_le` (Weyl's perturbation bound), `ProbabilityTheory.iIndepFun.measureReal_matrix_l2_opNorm_gt_le` (Vershynin Theorem 4.4.5), `TauCeti.Probability.hasSubgaussianMGF_stdGaussian_sub_integral`, `LipschitzWith.exists_contDiff_lipschitzWith_dist_lt`, `uniformSphereMeasure` & spherical moments, Gaussian Poincaré variance bounds, and `CompactSpace (Matrix.unitaryGroup n ℂ)`.
- **`Mathlib`**: `EuclideanSpace`, `Matrix.IsHermitian`, `Matrix.unitaryGroup`, `Matrix.rank`, `LinearMap.singularValues`, `MeasureTheory`, `ProbabilityTheory.iIndepFun`, `HasSubgaussianMGF`, and Haar measure on compact topological groups.

## Formalization Notes

During formalization of `arXiv:2601.11040`, four minor typographical points in the compiled TeX source were clarified; none affect the validity of the paper's main theorems:

1. **Computational-basis action phase of Weyl–Heisenberg Pauli operators (`main.tex:462`, echoed in `main.tex:634,661`)**:
   The source writes $W_{p,q}|b\rangle = \mathrm{i}^{p \cdot q} \mathrm{i}^{q \cdot b}|p + b\rangle$, whereas the standard $n$-qubit Pauli operator $W_{p,q} = \bigotimes_j \mathrm{i}^{p_j q_j} X^{p_j} Z^{q_j}$ acts with sign $(-1)^{q \cdot b}$ rather than $\mathrm{i}^{q \cdot b}$, i.e. $W_{p,q}|b\rangle = \mathrm{i}^{p \cdot q} (-1)^{q \cdot b} |p + b\rangle$ (note that the orthogonality calculation in `main.tex:665` uses the intended $(-1)^{z \cdot (a_1 - a_2)}$). The single-qubit witness `Papers.arxiv_2601_11040.pauliWeyl_one_action_phase_counterexample` ($p = 0, q = 1, b = 1$, where $Z|1\rangle = -|1\rangle \neq \mathrm{i}|1\rangle$) verifies the discrepancy under standard Lean axioms, and `pauliWeyl_mulVec_ket` / `compFrameVec_apply` formalize the exact action.

2. **Product phase of Weyl–Heisenberg Pauli operators (`main.tex:466`, first equality)**:
   The source writes $W_{p,q} W_{p',q'} = (-1)^{q \cdot p'} W_{p+p', q+q'}$, omitting the $\mathrm{i}$-power phase arising from $\mathrm{i}^{p \cdot q + p' \cdot q' - (p+p') \cdot (q+q')}$ when $p$ and $q'$ overlap (for example, $W_{1,0} W_{0,1} = X Z = -\mathrm{i} Y = -\mathrm{i} W_{1,1} \neq W_{1,1}$). The witness `Papers.arxiv_2601_11040.pauliWeyl_one_product_phase_counterexample` verifies this for $n = 1$ under standard Lean axioms. The commutation relation in the second equality of `main.tex:466` is exact and formalized as `pauliWeyl_commute_rel`.

3. **Constant macro in Lévy's Lemma (Lemma 4, `main.tex:578`)**:
   The denominator in the exponential tail bound is typeset as $9 \mathbb{I}_\Psi^3 L^2$, a typographical slip for Watrous's constant $9 \pi^3 L^2$ (matching the paper's citation to Watrous's textbook and the $\pi^2$ / $\pi^3$ constants used in Appendix D.2). `levy_lemma` proves the exact Watrous bound $2 \exp(-N \varepsilon^2 / (9 \pi^3 L^2))$ as an immediate consequence of the tighter bound $2 \exp(-2 N \varepsilon^2 / (3 \pi^2 L^2))$ (`levy_lemma_complex_tight`).

4. **Left/right factor ordering in `main.tex:260` vs `main.tex:477` (Appendix C) and `main.tex:233`**:
   Appendix C (`main.tex:477`) gives the factorization $T = d U_L \Lambda_\Psi U_R$ for the correlation matrix $T_{P,Q} = \langle\psi|P \otimes Q|\psi\rangle$ (`main.tex:233`), while `main.tex:260` writes $T_{\mathcal{S}} = \widetilde{U}_R^\dagger \Lambda_\Psi \widetilde{U}_L$ with the left and right labels transposed. The formalization maintains consistent left/right orientation matching `main.tex:477` and `main.tex:233` throughout `correlationMatrix_unitary_factorization` and `rank_projectedCM_eq_sq_of_projFrame_full_rank`.
