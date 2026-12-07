# Tight Lower Bounds for Algebraic Communication and Applications (`arXiv:2609.17082`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Tight Lower Bounds for Algebraic Communication and Applications* by
Manon Blanc, Prateek Dwivedi, Magnus Rahbek Dalgaard Hansen, Nutan Limaye, and Meena Mahajan
(`arXiv:2609.17082`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Overview

This package formalizes the algebraic communication complexity models, general algebraic-geometric
and semialgebraic lower-bound frameworks, tight upper and lower bounds for benchmark polynomial
evaluation and set-recognition problems over $\mathbb{R}$ and $\mathbb{C}$, applications to
algebraic scanners, and the bounded-time Blum–Shub–Smale (BSS) communication lower-bound framework
of `arXiv:2609.17082`:

1. **Models & Foundations (§2, §4)**:
   - Deterministic and bounded-error probabilistic algebraic communication complexity over
     $\mathbb{R}$ (`RealProtocolTree`, `dccReal`, `pccReal` with `{< 0, = 0, > 0}` polynomial
     tests) and over fields / $\mathbb{C}$ (`ZeroTestProtocolTree`, `dccField`, `pccField`,
     `dccComplex`, `pccComplex` with `{= 0, ≠ 0}` polynomial tests), plus promise variants
     `dccRealOn` and `dccFieldOn`.
   - Bipartite polynomial-evaluation complexity $c(g)$ (`polyCommComplexity`) and rational
     function evaluation complexity (`ratCommComplexity`), Abelson's mixed-Hessian rank lower bound
     $c(g) \ge 2 \cdot \mathrm{rank}_{F(X,Y)} \mathsf{H}_{X|Y}(g)$ (Lemma 4.2, Lemma 8.2), the
     multiplicity rank bound $\mathrm{rank}\,\mathsf{H}_{X|Y}(p^m h) \ge r - 2$ (Lemma 4.4), and
     the bordered-Hessian criterion $p \nmid R_p \implies \mathrm{rank} = n$ (Lemma 4.5, Lemma 8.3,
     Lemma 8.4).
   - Hypersurface dimension $2n - 1$ over $\mathbb{C}$ and near non-singular points over
     $\mathbb{R}$ (Proposition 2.3), non-existence of dimension-reducing polynomial injections on
     Euclidean open sets (Proposition 2.4), Schwartz–Zippel polynomial identity testing
     (Lemma 2.5), and codimension drop $\dim(V(F) \cap V(G)) \le 2n - 2$ when $F$ is irreducible
     and $F \nmid G$ (Fact 5.3).
2. **Upper Bounds, Reductions & Fooling-Set Bounds (§1 Theorems 1.2–1.3, §2.2, §3)**:
   - Randomized equality protocol $\mathrm{PCC}_F(V(X - Y)) \le 2$ (Example 2.10), exact complexity
     $2$ of integer-promised equality via Cantor polynomial encoding (Observation 3.1), Vieta
     reduction from unordered equality $\mathsf{UEQ}_n$ to exact equality (Observation 3.2),
     fooling-set theorems $\mathrm{DCC}_F(V(X - Y)) = 2n$ and
     $\mathrm{DCC}_F(V(\mathsf{UEQ}_n)) = 2n$ for $F \in \{\mathbb{R}, \mathbb{C}\}$ (Lemmas
     3.3–3.4, Theorem 1.3, Theorem 3.5), Kayal's multipoint-evaluation determinant criterion and
     the $(2k + 2)$-message randomized sparse-difference protocol (Observation 3.6, Theorem 3.7,
     Proposition 3.8, Theorem 3.9, Theorem 1.2), and rank-normal-form equivalence between bilinear
     forms $\mathsf{BF}_{n,A}$ and $\mathsf{IP}_r$ (Observation 3.10).
3. **Probabilistic Communication Lower-Bound Frameworks & Tight Bounds (§1 Theorems 1.1, 1.4–1.5,
   §5, §6)**:
   - General real boundary-dimension lower bounds (Theorem 5.1, Claim 5.2, Theorem 5.5,
     Theorem 1.4, Remark 5.7) and complex constructible-set lower bounds (Theorem 5.8,
     Claims 5.9–5.11, Theorem 5.12, Theorem 1.5).
   - Tight $2n$ probabilistic bounds for $\varepsilon$-Equality ($n \ge 2$, $\varepsilon > 0$;
     Lemma 6.1, Theorem 6.2) and $\varepsilon$-Hypercube ($n \ge 3$, $\varepsilon > 0$; Lemma 6.3,
     Remark 6.4, Lemma 6.5, Theorem 6.6), $2(n - 2)$ lower bounds for Inner Product and $2(r - 2)$
     bounds for rank-$r$ Bilinear Forms (Theorem 6.7, Theorem 1.1, Corollary 6.8), and $2(n - 3)$
     lower bounds for $\varepsilon$-Set Intersection via Borchardt's identity (Lemma 6.9,
     Proposition 6.10, Lemma 6.11, Theorem 6.12).
4. **Algebraic Scanners & Bounded-Time BSS Framework (§7, §8)**:
   - Simulation of $(\ell, t)$-probabilistic algebraic scanners by $(\ell + t)$-message
     communication protocols (Theorem 7.2) and resulting lower bounds for $\varepsilon$-$L_2$
     distance, bichromatic collision, polynomial GCD nontriviality, and polynomial resultant testing
     (Corollaries 7.3 and 7.4).
   - Bounded-time BSS machines (`BSSTree`, `BSSMachine`) and communication protocols
     (`BSSProtocolTree`, `BSSDetProtocol`, `BSSProbProtocol`, `bssPccReal`), symbolic rational
     trace execution, boundary trace-product containment (Claim 8.7), transcript origin of
     divisible branch numerators (Claim 8.8), and the $2n$ BSS probabilistic lower-bound framework
     (Theorem 8.6).

## Module Layout

- `Papers/arxiv_2609_17082.lean`: top-level umbrella module re-exporting all package declarations.
- `Papers/arxiv_2609_17082/AlgebraicSets.lean`: bipartite coordinates, varieties, threshold and
  constructible sets, semialgebraic and complex dimensions, benchmark polynomials/sets, and
  mixed/bordered and rational Hessians.
- `Papers/arxiv_2609_17082/Defs.lean`: protocol trees, complexity measures, algebraic scanners, and
  BSS communication models.
- `Papers/arxiv_2609_17082/Prelims.lean`: Proposition 2.3, Proposition 2.4, Lemma 2.5, and Fact 5.3
  over $\mathbb{R}$ and $\mathbb{C}$.
- `Papers/arxiv_2609_17082/MixedHessian.lean`: Example 2.7, Lemma 4.2, Example 4.3, Lemma 4.4,
  Lemma 4.5, Lemma 8.2, Lemma 8.3, and Lemma 8.4.
- `Papers/arxiv_2609_17082/Framework.lean`: Section 5 real and complex lower-bound frameworks
  (Theorems 1.4, 1.5, 5.1, 5.5, 5.8, 5.12, Claims 5.2, 5.9, 5.10, 5.11, Remark 5.7).
- `Papers/arxiv_2609_17082/UpperBoundsReductions.lean`: protocol pullbacks, coordinate-broadcasting
  upper bounds, Example 2.10, Observation 3.1, and Observation 3.2.
- `Papers/arxiv_2609_17082/EqualityAndSparseDiff.lean`: Lemmas 3.3–3.4, Theorem 1.3, Theorem 3.5,
  Observation 3.6, Theorem 3.7, Proposition 3.8, Theorem 3.9, Theorem 1.2, and Observation 3.10.
- `Papers/arxiv_2609_17082/LowerBoundsEqHc.lean`: shared irreducibility/determinant tools,
  Lemma 6.1, and Theorem 6.2 ($\varepsilon$-Equality).
- `Papers/arxiv_2609_17082/LowerBoundsIpBf.lean`: Lemma 6.3, Remark 6.4, Lemma 6.5, Theorem 6.6
  ($\varepsilon$-Hypercube), Theorem 6.7, Theorem 1.1, and Corollary 6.8 (Inner Product & Bilinear
  Forms).
- `Papers/arxiv_2609_17082/LowerBoundsSetInter.lean`: Lemma 6.9, Proposition 6.10, Lemma 6.11,
  Boundary Claim, and Theorem 6.12 ($\varepsilon$-Set Intersection).
- `Papers/arxiv_2609_17082/Scanners.lean`: Theorem 7.2, Corollary 7.3, and Corollary 7.4.
- `Papers/arxiv_2609_17082/BSSFramework.lean`: symbolic execution of BSS protocols and Claim 8.7.
- `Papers/arxiv_2609_17082/BSSLowerBounds.lean`: Claim 8.8, Theorem 8.6, and intended-domain
  non-vacuity witnesses (`nonvacuity_real_and_bss_epsEqPoly_dim3`,
  `nonvacuity_complex_and_mixedHessian_dim4`).
- Shared library module `PaperLib/LinearAlgebra/Matrix/BorchardtIdentity.lean`: Cauchy and
  squared-Cauchy matrices, Cauchy's determinant formula, Borchardt's determinant-permanent
  identity, generic full rank, and Kayal's multipoint-evaluation determinant criterion.

## Theorem & Declaration Map

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2609_17082` |
| :--- | :--- |
| Theorem 1.1 (`thm:grigoriev`, `main.tex:128`) | `grigoriev_ipPoly_bounds` |
| Theorem 1.2 (`thm:intro-upper-bound`, `main.tex:200`) | `intro_upper_bound_real_and_complex` |
| Theorem 1.3 (`thm:EQ-lbd`, `main.tex:221`) | `dccReal_exactEqualitySet`, `dccComplex_exactEqualitySet`, `dccReal_zeroSetXY_eqPoly` |
| Theorem 1.4 (`thm:framework-R-threshold`, `main.tex:247`) | `framework_real_threshold` |
| Theorem 1.5 (`thm:framework-C-hypersurface`, `main.tex:272`) | `framework_complex_hypersurface` |
| Proposition 2.3 (`prop:hypersurface-dim`, `main.tex:397`) | `complexAlgDim_zeroSet_of_irreducible`, `complexAlgDimXY_zeroSetXY_of_irreducible`, `semialgebraicDim_zeroSet_inter_isOpen_eq`, `semialgebraicDim_zeroSet_of_exists_grad_ne_zero` |
| Proposition 2.4 (`prop:no-dimension-reducing-injection`, `main.tex:407`) | `not_injOn_mvPolynomial_real`, `not_injOn_mvPolynomial_complex` |
| Lemma 2.5 (`lem:pit`, `main.tex:415`) | `polynomial_identity_testing_bound` |
| Example 2.7 (`ex:inner-product`, `main.tex:449`) | `polyCommComplexity_ipPoly_le` |
| Example 2.10 (`main.tex:528`) | `pccField_exactEqualitySet_le_two`, `pccReal_exactEqualitySet_le_two`, `pccComplex_exactEqualitySet_le_two` |
| Observation 3.1 (`obs:eq-integers`, `main.tex:567`) | `dccRealOn_intPromise_exactEqualitySet`, `dccComplexOn_intPromise_exactEqualitySet` |
| Observation 3.2 (`obs:unordered-equality`, `main.tex:633`) | `mem_unorderedEqualitySet_iff_esymm`, `dccField_unorderedEqualitySet_le`, `pccField_unorderedEqualitySet_le`, `dccReal_unorderedEqualitySet_le`, `pccReal_unorderedEqualitySet_le` |
| Lemma 3.3 (`lem:equality-common-path`, `main.tex:692`) | `exists_common_path_real`, `exists_common_path_complex` |
| Lemma 3.4 (`lem:equality-message-injectivity`, `main.tex:745`) | `injOn_aliceMsgs_bobMsgs_real`, `injOn_aliceMsgs_bobMsgs_complex` |
| Theorem 3.5 (`thm:deterministic-unordered-equality`, `main.tex:778`) | `dccReal_unorderedEqualitySet`, `dccComplex_unorderedEqualitySet` |
| Observation 3.6 (`thm:equality-to-sparse-difference`, `main.tex:814`) | `equality_le_sparseDiff_real`, `equality_le_sparseDiff_field` |
| Theorem 3.7 (`thm:deterministic-sparse-difference`, `main.tex:848`) | `dccReal_sparseDiffSet_ge`, `dccComplex_sparseDiffSet_ge` |
| Proposition 3.8 (`prop:kayal-evaluation-criterion`, `main.tex:870`) | `kayal_evaluation_criterion` |
| Theorem 3.9 (`thm:probabilistic-sparse-difference`, `main.tex:888`) | `pccField_sparseDiffSet_le`, `pccReal_sparseDiffSet_le`, `pccComplex_sparseDiffSet_le` |
| Observation 3.10 (`obs:bilinear-inner-product-equivalence`, `main.tex:1021`) | `bilinear_form_equiv_ip_real`, `bilinear_form_equiv_ip_field`, `bilinear_form_equiv_ip_complex` |
| Lemma 4.2 (`lem:comm-matrix`, `main.tex:1114`) | `rank_mixedHessianPoly_le_min_of_repr`, `two_mul_rank_mixedHessianPoly_le_polyCommComplexity` |
| Example 4.3 (`ex:tight-innter-product`, `main.tex:1141`) | `mixedHessianPoly_ipPoly`, `rank_mixedHessianPoly_ipPoly`, `polyCommComplexity_ipPoly` |
| Lemma 4.4 (`lem:general-rank`, `main.tex:1153`) | `rank_mixedHessianPoly_mul_pow_ge`, `rank_mixedHessianPoly_mul_pow_ge_nat` |
| Lemma 4.5 (`lem:full-rank-criterion`, `main.tex:1224`) | `rank_mixedHessianPoly_pow_mul_eq_n`, `polyCommComplexity_pow_mul_ge_two_mul_n` |
| Theorem 5.1 (`thm:framework-R`, `main.tex:1344`) | `framework_real` |
| Claim 5.2 (`claim:containment`, `main.tex:1361`) | `claim_containment_real` |
| Fact 5.3 (`fact:dim-red`, `main.tex:1393`) | `semialgebraicDimXY_zeroSetXY_inter_le`, `complexAlgDimXY_zeroSetXY_inter_le` |
| Theorem 5.5 (`thm:framework-R-mixed-hessian`, `main.tex:1426`) | `framework_real_mixed_hessian` |
| Remark 5.7 (`main.tex:1481`) | `framework_real_strictThreshold` |
| Theorem 5.8 (`thm:framework-C`, `main.tex:1493`) | `framework_complex` |
| Claims 5.9 & 5.10 (`clm:select-protocol`, `clm:reject-path`, `main.tex:1508`) | `exists_protocol_accepts_on_zariskiOpen_and_rejects_outside`, `generic_nonzero_path_rejects` |
| Claim 5.11 (`claim:F-div-Gk`, `main.tex:1554`) | `irreducible_dvd_genericPathProd` |
| Theorem 5.12 (`thm:framework-C-mixed-hessian`, `main.tex:1576`) | `framework_complex_mixed_hessian` |
| Lemma 6.1 (`lem:epsilon-equality-irreducible`, `main.tex:1619`) | `irreducible_epsEqPoly_complex`, `irreducible_epsEqPoly_real` |
| Theorem 6.2 (`thm:epsilon-equality`, `main.tex:1644`) | `pccReal_dccReal_epsEqPoly`, `pccComplex_dccComplex_epsEqPoly` |
| Lemma 6.3 (`lem:p_epsilon-irreducible`, `main.tex:1729`) | `irreducible_epsHcPoly_complex`, `irreducible_epsHcPoly_real` |
| Remark 6.4 (`main.tex:1734`) | `irreducible_epsHcPoly_real_two` |
| Lemma 6.5 (`lem:hessian-p`, `main.tex:1753`) | `mixedHessianPoly_epsHcPoly`, `det_mixedHessianPoly_epsHcPoly` |
| Theorem 6.6 (`thm:epsilon-hypercube`, `main.tex:1783`) | `pccReal_dccReal_epsHcPoly`, `pccComplex_dccComplex_epsHcPoly` |
| Theorem 6.7 & Boundary Claim (`thm:inner-product-set-recognition`, `main.tex:1864`) | `euclideanBoundaryXY_thresholdSetXY_ipPoly`, `pccReal_ipPoly_ge`, `pccComplex_ipPoly_ge`, `dccReal_ipPoly_ge`, `dccComplex_ipPoly_ge` |
| Corollary 6.8 (`thm:bilinear-form-bounds`, `main.tex:1940`) | `bilinear_form_bounds_real`, `bilinear_form_bounds_complex` |
| Lemma 6.9 (`lem:epsilon-si-irreducible`, `main.tex:1988`) | `irreducible_epsSiPoly`, `irreducible_epsSiPoly_real`, `irreducible_epsSiPoly_complex` |
| Proposition 6.10 (`prop:borchardt`, `main.tex:2009`) | `borchardt_identity_and_rank` |
| Lemma 6.11 (`lem:epsilon-si-hessian`, `main.tex:2033`) | `exists_minor_mixedHessianPoly_epsSiPoly_not_dvd` |
| Theorem 6.12 & Boundary Claim (`thm:epsilon-si-lower-bound`, `main.tex:2081`) | `euclideanBoundaryXY_thresholdSetXY_epsSiPoly`, `pccReal_epsSiPoly_ge`, `pccComplex_epsSiPoly_ge`, `dccReal_epsSiPoly_ge`, `dccComplex_epsSiPoly_ge` |
| Theorem 7.2 (`thm:scanner-to-communication`, `main.tex:2185`) | `scanner_to_communication_real`, `scanner_to_communication_field`, `scanner_to_communication_complex` |
| Corollary 7.3 (`cor:scanner-lb`, `main.tex:2205`) | `scanner_lb_epsL2Dist`, `scanner_lb_bichromaticCollision_real`, `scanner_lb_bichromaticCollision_complex`, `scanner_lb_epsL2_and_collision` |
| Corollary 7.4 (`cor:scanner-lb-gcd`, `main.tex:2226`) | `resultant_monicFromRoots_eq_evalXY_siPoly`, `not_isCoprime_monicFromRoots_iff`, `scanner_lb_gcd_complex`, `scanner_lb_resultant_complex`, `scanner_lb_gcd_and_resultant` |
| Lemma 8.2 (`lem:rational-comm-matrix`, `main.tex:2268`) | `rank_mixedHessianRat_le_min_of_repr`, `two_mul_rank_mixedHessianRat_le_ratCommComplexity` |
| Lemma 8.3 (`lem:fractional-full-rank-criterion`, `main.tex:2274`) | `rank_mixedHessianRat_div_eq_n` |
| Lemma 8.4 (`lem:rational-factor-full-rank`, `main.tex:2316`) | `rank_mixedHessianRat_div_eq_n_of_dvd`, `ratCommComplexity_div_ge_two_mul_n` |
| Theorem 8.6 (`thm:framework-R-BSS`, `main.tex:2451`) | `framework_real_bss`, `framework_real_bss_threshold`, `framework_real_bss_strictThreshold` |
| Claim 8.7 (`claim:subset-bss-case`, `main.tex:2495`) | `claim_subset_bss_case` |
| Claim 8.8 (`claim:transcript-origin`, `main.tex:2531`) | `claim_transcript_origin` |

## Source & Attribution

- **Title**: *Tight Lower Bounds for Algebraic Communication and Applications*
- **Author(s)**: Manon Blanc, Prateek Dwivedi, Magnus Rahbek Dalgaard Hansen, Nutan Limaye, Meena Mahajan
- **Copyright**: Copyright © 2026 Manon Blanc, Prateek Dwivedi, Magnus Rahbek Dalgaard Hansen, Nutan Limaye, Meena Mahajan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17082 (`arXiv:2609.17082`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
