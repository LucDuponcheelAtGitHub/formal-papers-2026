# The Maximum Nonlinearity of 8-variable Balanced Boolean Functions is 116

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yueying Lou, Youle Xu, and Qichun Wang, *"The Maximum Nonlinearity of 8-variable Balanced Boolean Functions is 116"* (`arXiv:2610.17897v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Two minor background remarks in Section 2 ("Preliminaries") of
`The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`
(`arXiv:2610.17897v2`) omit side conditions under their literal wording. Both are formalized with
explicit counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and repaired precisely; neither affects Section 3 or Theorem 1.

### 1. Algebraic degree bound for $2$-variable bent functions (`line 104`)

- **Source location**: Section 2, line 104 (`arXiv:2610.17897v2`).
- **Verbatim source text**:
  `"Clearly, bent function only exists for $n$ even, and its algebraic degree is at most $\\frac{n}{2}$"`
- **Note**: Rothaus's algebraic degree bound $\deg(f) \le n / 2$ requires $n \ge 4$ (as noted in
  the cited references when stating the bound for $n \ge 4$). For $n = 2$, every quadratic bent
  function such as $f(x_0, x_1) = x_0 x_1$ (`BooleanFunction.andTwoZMod`) is bent yet has
  algebraic degree $2 > 2 / 2 = 1$.
- **Lean formalization**:
  - Refutation (`Papers/arxiv_2610_17897/BentDistance.lean`):
    `Papers.arxiv_2610_17897.errata_andTwoZMod_bent_algDeg_two` proves
    `BooleanFunction.IsZModBent BooleanFunction.andTwoZMod ∧ BooleanFunction.algebraicDegree BooleanFunction.andTwoZMod = 2`.
  - Amended statements (`Papers/arxiv_2610_17897/BentDistance.lean`):
    `Papers.arxiv_2610_17897.algebraicDegree_le_of_isZModBent_two_mul` proves $\deg(f_1) \le k$
    for every $2k$-variable bent function with $k \ge 2$ (and
    `Papers.arxiv_2610_17897.algebraicDegree_le_three_of_isZModBent_six` specializes to $n = 6$).

### 2. Range of the Fourier–Hadamard transform of a real-valued function (`line 106`)

- **Source location**: Section 2, line 106 (`arXiv:2610.17897v2`).
- **Verbatim source text**:
  `"For a real function $f$ on $F_2^n$, the Fourier-Hadamard transform of $f$ is the integer-valued function over $\\mathbb{F}_{2}^n$ defined by $H_nf(\\omega)=\\sum_{x\\in \\mathbb{F}_{2}^n}f(x)(-1)^{\\omega \\cdot x}$."`
- **Note**: For a general real-valued function $f : \mathbb{F}_2^n \to \mathbb{R}$, the sum
  $(H_n f)(\omega)$ takes values in $\mathbb{R}$ and need not be integer-valued unless $f$ itself
  is integer-valued (which holds in every application in Section 3, where $f$ takes values in
  $\{0, \pm 1\}$ or $\mathbb{Z}$).
- **Lean formalization**:
  - Refutation (`Papers/arxiv_2610_17897/SpectralTransforms.lean`):
    `Papers.arxiv_2610_17897.errata_fourierHadamardReal_not_int_valued` exhibits $n = 1$,
    $\omega = 0$, and $F(0) = 1/2, F(1) = 0$ giving $(H_1 F)(0) = 1/2 \notin \mathbb{Z}$.
  - Dual treatment (`Papers/arxiv_2610_17897/SpectralTransforms.lean`):
    `Papers.arxiv_2610_17897.fourierHadamardReal` formalizes the general real-valued transform
    (bridged to `BooleanFunction.zmodFourier`, proving involution, self-adjointness, and
    Parseval's identity), and `Papers.arxiv_2610_17897.fourierHadamard` provides the specialized
    integer-valued transform for $\mathbb{F}_2^n \to \mathbb{Z}$.

## Source & Attribution

- **Title**: *The Maximum Nonlinearity of 8-variable Balanced Boolean Functions is 116*
- **Author(s)**: Yueying Lou, Youle Xu, Qichun Wang
- **Copyright**: Copyright © 2026 Yueying Lou, Youle Xu, Qichun Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.17897 (`arXiv:2610.17897v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This directory formalizes the results of `arXiv:2610.17897v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), proving Theorem 1 ($NLB_8 = 116$), all supporting lemmas and propositions, the covering radius corollary for $\mathrm{RM}(1, 8)$ in $0$-resilient functions, and the open problem statements of Section 4.

Two minor background remarks in Section 2 (`line 104` and `line 106` of the source TeX) have side-condition omissions under their literal wording; both are formally refuted and amended in Lean and recorded in `## Formalization Notes` (`errata_andTwoZMod_bent_algDeg_two` and `errata_fourierHadamardReal_not_int_valued`). Neither affects Section 3 or Theorem 1.

Specifically, the formalization covers:
1. **Boolean Function Preliminaries (Section 2)**: Canonical representations of $n$-variable Boolean functions `BoolFun n := (Fin n → ZMod 2) → ZMod 2` using shared `Mathlib`, `TauCeti`, and `PaperLib` carriers (`PaperLib.InformationTheory.Coding.ReedMuller.AlgebraicDegree` and `PaperLib.InformationTheory.Coding.RelativeCoveringRadius`): `BooleanFunction.algebraicDegree`, `TauCeti.reedMullerCode`, `hammingNorm`, `hammingDist`, `TauCeti.hammingDistInf`, `ReedMuller.reedMullerNonlinearity`, `ReedMuller.reedMullerCoveringRadius`, `TauCeti.coveringRadius`, `Set.hammingMinDist`, `BooleanFunction.zmodFourier`, `BooleanFunction.zmodWalshTransform`, `BooleanFunction.IsZModBalanced`, `BooleanFunction.IsResilient`, and `BooleanFunction.IsZModBent`, together with arbitrary-order Reed–Muller bridges (`reedMullerNonlinearity_eq_inf_algebraicDegree_le`, `reedMullerCoveringRadius_eq_max_reedMullerNonlinearity`, `reedMullerCoveringRadius_eq_tauCeti_coveringRadius`, `hammingMinDist_reedMullerCode_eq`), `InformationTheory.relativeCoveringRadius`, `fourierHadamardReal`, `fourierHadamard`, `walshTransform`, `maxAbsWalsh`, `concatBoolFun`, and both Section 2 formalization notes.
2. **Dobbertin's Recursive Lower Bound, Rothaus's Degree Bound, and Bent Distance Bound (Sections 1, 2, and 3.5)**: Formalization of Dobbertin's recursive step `dobbertinStep`, maximum balanced nonlinearity `maxBalancedNonlinearity` ($NLB_n$), the general equivalence `coveringRadiusRM_one_isResilient_zero_eq_nlb`, general balanced upper bound `reedMullerNonlinearity_le_two_pow_sub_two_of_isZModBalanced`, tightness for $n \in \{2, 3\}$ (`reedMullerNonlinearity_bound_tight_two_three`, `reedMullerNonlinearity_bound_tight_two_three_int`, plus `maxBalancedNonlinearity_two_gt_int_bound` and `not_forall_ge_one_reedMullerNonlinearity_le_signed_bound` clarifying the signed formula at $n = 1$), and explicit balanced witnesses `balancedOneWitness` ($NLB_1 = 0$), `balancedTwoWitness` ($NLB_2 = 0$), `balancedThreeWitness` ($NLB_3 = 2$), `balancedFourWitness` ($NLB_4 = 4$), `balancedSixWitness` ($NLB_6 = 26$), and `balancedEightWitness` (balanced $8$-variable function of nonlinearity $116$ and Walsh peak $24$); proof of $6$-variable bent duality `dualBentSix`, general Rothaus degree bound `algebraicDegree_le_of_isZModBent_two_mul` ($2k \ge 4$) and `algebraicDegree_le_three_of_isZModBent_six` ($n = 6$), Lemma 6 (`reedMullerNonlinearity_le_26_of_isZModBent_of_hammingDist_mem`) showing $\mathrm{nl}(f_2) \le 26$ whenever $d(f_1, f_2) \in \{4, 5, 6\}$ with $f_1 \in B_6$ bent, and explicit distance-$4, 5, 6$ non-vacuity witnesses (`bentSixWitness`, `bentDistFourWitness`, `bentDistFiveWitness`, `bentDistSixWitness`).
3. **Modulo-8 Congruence, Linear Normalization, and Modulo-16 Reduction (Sections 3 and 3.1)**: Equation (1) (`walshTransform_eq_neg_256_add_four_mul_card`), modulo-$8$ congruence (`walshTransform_mod_eight_of_isZModBalanced_eight`) via support sum `suppSum`, dual linear change of variables normalizing `suppSum` to `e8Vec` (`exists_suppSum_eq_e8Vec_of_nonlinearity_118`), Lemma 1 (`xor_sum_mod_four`), Proposition 1 (`IsNormalized118Pair`, `exists_isNormalized118Pair_of_nonlinearity_118`, and `exists_isNormalized118Pair_of_maxBalancedNonlinearity_eight_eq_118`), Table 1 value constraints, and spectrum counts `walshCount`.
4. **Polar Form and Rank of $Q$ (Section 3.2)**: Polar form `polarForm`, bilinear map `polarFormLinear`, radical `polarRadical` and `polarRadicalSubmodule`, polar rank `polarRank` (`finrank_range_polarFormLinear`), Lemma 2 including affine support characterization `exists_affineSubspace_support_walshTransform_of_isQuadraticBoolFun` via `AffineSubspace.mk'` and `Submodule.euclideanDual`, non-affine rank-$6$ witnesses `quadSixWitness` and `quadSevenWitness`, $(u, v)$ splitting vectors `splitVecU` and `splitVecV`, Equation (3), Lemma 3 (`innerProdInt_walshTransform_snoc_one_zmod2SignInt_quad`), and Proposition 2 (`polarRank_eq_six_of_isNormalized118Pair`, `two_le_walshCount_zero_of_isNormalized118Pair`).
5. **Radical Complement Splitting and $\mathrm{wt}(Q) = 56$ (Section 3.3)**: Basis normalization `IsRadicalNormalized118Pair` placing `e7Vec` in `polarRadical Q`, decomposition $Q(a, j) = p(a) + \lambda j$ via bent restriction `quadRestriction` (`isZModBent_quadRestriction`) and `quadRadVal` with sign vector `bentSignEps`, subvectors `splitVecVL`, `splitVecVR`, `splitVecUL`, `splitVecUR`, counts `countZeroVL` ($z$), `countNegEpsVL` ($w$), `suppCardVR`, Equations (9)–(10), Lemma 4 (`two_mul_suppCardVR_le`), Proposition 3 (`hammingNorm_quad_eq_56_of_isNormalized118Pair`), `quadRadVal_eq_zero`, `hammingNorm_quadRestriction_eq_28`, and Equation (15).
6. **Impossibility of Nonlinearity $118$, Theorem 1, and Section 4 Open Problems (Sections 3.4, 3.5, and 4)**: Divisibility `four_dvd_fourierHadamard_splitVecUL` (Equation (16)), Lemma 5 (`six_le_card_quadRestriction_zero_abs_fourierHadamard_four`), Proposition 4 (`countZeroVL_eq_zero`, `abs_splitVecVL_eq_one`), $w \in \{4, 5, 6\}$ (`countNegEpsVL_mem`), contradiction via Lemma 6 (`not_isRadicalNormalized118Pair`, `not_isNormalized118Pair`, `reedMullerNonlinearity_ne_118_of_isZModBalanced_eight`, `maxBalancedNonlinearity_eight_ne_118`), Theorem 1 (`reedMullerNonlinearity_le_116_of_isZModBalanced_eight`, `max_reedMullerNonlinearity_isZModBalanced_eight_eq_116`, `maxBalancedNonlinearity_eight_eq_116`, `dobbertin_recursion_four`), minimum Walsh peak bound (`twenty_four_le_maxAbsWalsh_of_isZModBalanced_eight`, `min_maxAbsWalsh_isZModBalanced_eight_eq_24`), relative covering radius equality `coveringRadiusRM_one_eight_isResilient_zero_eq_116`, Dobbertin's conjecture predicates (`DobbertinConjectureAt`, `DobbertinConjecture`, `dobbertinConjecture_iff_forall_ge_four`, conditional derivations at $n = 4$), the Parseval-parity upper bound `reedMullerCoveringRadius_one_nine_le_244` on $\rho(\mathrm{RM}(1, 9))$ (note: the lower bound $\rho(\mathrm{RM}(1, 9)) \ge 242$ via Kavut–Yücel's unbalanced 9-variable construction is a literature citation in Section 1), and the Section 4 open problems (`OpenProblemOne`, `OpenProblemTwoValue`, `OpenProblemThree`, `OpenProblemFour`, `openProblemFour_at_four`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (lines 59–85, 117–120) | `Papers.arxiv_2610_17897.BoolFunBasics` | `BoolFun`, `boolSupp`, `IsAffineBoolFun`, `IsQuadraticBoolFun`, `affineBoolFun`, `concatBoolFun`, `BooleanFunction.mem_reedMullerCode_iff_algebraicDegree_le`, `BooleanFunction.two_pow_sub_le_hammingNorm_of_algebraicDegree_le`, `reedMullerNonlinearity_eq_inf_algebraicDegree_le`, `reedMullerNonlinearity_one_eq_inf_affineBoolFun`, `reedMullerCoveringRadius_eq_max_reedMullerNonlinearity`, `reedMullerCoveringRadius_eq_tauCeti_coveringRadius`, `hammingMinDist_reedMullerCode_eq`, `InformationTheory.relativeCoveringRadius` |
| Section 2 (lines 86–116) | `Papers.arxiv_2610_17897.SpectralTransforms` | `zmod2SignInt`, `fourierHadamardReal`, `fourierHadamard`, `walshTransform`, `sum_fourierHadamardReal_sq`, `sum_fourierHadamard_sq`, `sum_walshTransform_sq`, `isZModBalanced_iff_walshTransform_zero`, `isResilient_iff_walshTransform`, `isZModBent_iff_walshTransform_sq`, `maxAbsWalsh`, `two_mul_reedMullerNonlinearity_add_maxAbsWalsh`, `errata_fourierHadamardReal_not_int_valued` |
| Section 1 (lines 40–48, 53) | `Papers.arxiv_2610_17897.DobbertinLowerBound` | `dobbertinStep`, `maxBalancedNonlinearity`, `coveringRadiusRM_one_isResilient_zero_eq_nlb`, `reedMullerNonlinearity_le_two_pow_sub_two_of_isZModBalanced`, `balancedOneWitness`, `balancedTwoWitness`, `balancedThreeWitness`, `balancedFourWitness`, `balancedSixWitness`, `balancedEightWitness`, `maxBalancedNonlinearity_one_eq_zero`, `maxBalancedNonlinearity_two_eq_zero`, `not_forall_ge_one_reedMullerNonlinearity_le_signed_bound`, `maxBalancedNonlinearity_three_eq_two`, `maxBalancedNonlinearity_four_eq_four`, `maxBalancedNonlinearity_six_eq_26`, `dobbertin_recursion_one`, `dobbertin_recursion_two`, `dobbertin_recursion_three`, `reedMullerNonlinearity_bound_tight_two_three`, `reedMullerNonlinearity_bound_tight_two_three_int`, `reedMullerNonlinearity_le_116_or_eq_118_of_isZModBalanced_eight` |
| Section 2 (line 104) & Subsection 3.5 (Lemma 6, lines 467–506) | `Papers.arxiv_2610_17897.BentDistance` | `dualBentSix`, `walshTransform_dualBentSix_eq`, `isZModBent_dualBentSix`, `algebraicDegree_le_of_isZModBent_two_mul`, `algebraicDegree_le_three_of_isZModBent_six`, `errata_andTwoZMod_bent_algDeg_two`, `even_reedMullerNonlinearity_of_even_hammingNorm`, `reedMullerNonlinearity_le_26_of_isZModBent_of_hammingDist_mem`, `bentSixWitness`, `bentDistFourWitness`, `bentDistFiveWitness`, `bentDistSixWitness` |
| Section 3 opening (lines 122–134, Equation (1)) | `Papers.arxiv_2610_17897.BasisNormalization` | `suppSum`, `e8Vec`, `walshTransform_eq_neg_256_add_four_mul_card`, `walshTransform_mod_eight_of_isZModBalanced_eight`, `suppSum_ne_zero_of_isZModBalanced_of_nonlinearity_118`, `exists_dual_linearEquiv_single_last`, `exists_suppSum_eq_e8Vec_of_nonlinearity_118` |
| Subsection 3.1 (lines 135–222, Lemma 1, Proposition 1, Table 1) | `Papers.arxiv_2610_17897.WalshCongruence` | `xor_sum_mod_four`, `IsNormalized118Pair`, `exists_isNormalized118Pair_of_nonlinearity_118`, `abs_walshTransform_le_twenty_of_isNormalized118Pair`, `walshCount`, `walshCount_zero_eq_card_snoc_zero`, `one_le_walshCount_zero`, `walshCount_one_eq_card_snoc_one`, `walshCount_two_eq_hammingNorm` |
| Subsection 3.2 (lines 223–231, Lemma 2) | `Papers.arxiv_2610_17897.PolarForm` | `polarForm`, `polarRadical`, `polarRadicalSubmodule`, `polarFormLinear`, `polarRank`, `walshTransform_sq_eq_two_pow_mul_sum_polarRadical`, `card_polarRadical_eq_two_pow`, `card_walshTransform_ne_zero_of_isQuadraticBoolFun`, `finrank_range_polarFormLinear`, `exists_affineSubspace_support_walshTransform_of_isQuadraticBoolFun`, `even_polarRank`, `abs_walshTransform_of_isQuadraticBoolFun`, `hammingNorm_mem_of_isQuadraticBoolFun`, `quadSixWitness`, `quadSevenWitness` |
| Subsection 3.2 (lines 233–297, Eq. (3), Lemma 3, Proposition 2) | `Papers.arxiv_2610_17897.PolarRank` | `splitVecU`, `splitVecV`, `walshTransform_snoc_zero_eq_two_mul_fourierHadamard`, `walshTransform_snoc_one_eq_two_mul_fourierHadamard`, `innerProdInt_walshTransform_snoc_one_zmod2SignInt_quad`, `polarRank_eq_six_of_isNormalized118Pair`, `hammingNorm_quad_mem_of_isNormalized118Pair`, `two_le_walshCount_zero_of_isNormalized118Pair` |
| Subsection 3.3 (lines 298–317) | `Papers.arxiv_2610_17897.RadicalNormalization` | `e7Vec`, `IsRadicalNormalized118Pair`, `exists_isRadicalNormalized118Pair_of_isNormalized118Pair`, `quadRestriction`, `quadRadVal`, `isZModBent_quadRestriction`, `polarRadical_quadRestriction_eq`, `bentSignEps`, `fourierHadamard_bentSignEps` |
| Subsection 3.3 (lines 318–391, Eqs. (9)–(15), Lemma 4, Proposition 3) | `Papers.arxiv_2610_17897.RadicalSplit` | `splitVecVL`, `splitVecVR`, `splitVecUL`, `splitVecUR`, `countZeroVL`, `countNegEpsVL`, `suppCardVR`, `eq_nine_relation`, `eq_ten_relation`, `two_mul_suppCardVR_le`, `hammingNorm_quad_eq_56_of_isNormalized118Pair`, `quadRadVal_eq_zero`, `hammingNorm_quadRestriction_eq_28`, `eq_fifteen_relations` |
| Subsections 3.4–3.5 & Section 4 (lines 392–536, Lemma 5, Prop. 4, Theorem 1, Open Problems 1–4) | `Papers.arxiv_2610_17897.MainTheorem` | `four_dvd_fourierHadamard_splitVecUL`, `six_le_card_quadRestriction_zero_abs_fourierHadamard_four`, `countZeroVL_eq_zero`, `abs_splitVecVL_eq_one`, `exists_isNormalized118Pair_of_maxBalancedNonlinearity_eight_eq_118`, `countNegEpsVL_mem`, `not_isRadicalNormalized118Pair`, `not_isNormalized118Pair`, `maxBalancedNonlinearity_eight_ne_118`, `reedMullerNonlinearity_le_116_of_isZModBalanced_eight`, `max_reedMullerNonlinearity_isZModBalanced_eight_eq_116`, `maxBalancedNonlinearity_eight_eq_116`, `dobbertin_recursion_four`, `twenty_four_le_maxAbsWalsh_of_isZModBalanced_eight`, `min_maxAbsWalsh_isZModBalanced_eight_eq_24`, `coveringRadiusRM_one_eight_isResilient_zero_eq_116`, `DobbertinConjectureAt`, `DobbertinConjecture`, `reedMullerCoveringRadius_one_nine_le_244`, `OpenProblemOne`, `OpenProblemTwoValue`, `OpenProblemThree`, `OpenProblemFour`, `openProblemFour_at_four` |
