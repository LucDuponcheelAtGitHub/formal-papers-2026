# Degree Lower Bounds for Torus Polynomials and `MAJORITY` vs `ACC⁰`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Degree Lower Bounds for Torus Polynomials and $MAJORITY$ vs
$ACC^0$* by Vaibhav Krishan and Sundar Vishwanathan (`arXiv:2607.12346v1`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Open conjectures discussed in the paper
are formalized as `Prop` definitions and passed as explicit hypotheses to conditional implications.

## Source & Attribution

- **Title**: *Degree Lower Bounds for Torus Polynomials and $MAJORITY$ vs $ACC^0$*
- **Author(s)**: Vaibhav Krishan, Sundar Vishwanathan
- **Copyright**: Copyright © 2026 Vaibhav Krishan, Sundar Vishwanathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.12346v1 (`arXiv:2607.12346v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The paper states three open
  conjectures as `Prop` definitions: Barrington's conjecture `BarringtonConjecture` (`conj:majlb`,
  `intro.tex:11`), the asymmetric majority torus-degree conjecture `AsymMajorityTorusConjecture`
  (`conj:asymlb`, `intro.tex:125`, proved to imply `BarringtonConjecture` in
  `barringtonConjecture_of_asymMajorityTorusConjecture`), and the minimum-`ℓ¹` symmetric nullspace
  conjecture `MinL1SymNullspaceConjecture` (`sym_lb.tex:241`, used only in the conditional corollary
  `symTdeg_andFn_tradeoff_of_conjecture` matching `sym_lb.tex:237`). Every compiled theorem, lemma,
  claim, fact, and corollary of the paper (including the cited theorems of
  Bhrushundi–Hosseini–Lovett–Rao 2019, Razborov 1987, Bombieri–Vaaler 1983, and Minkowski 1910) is
  proved under standard Lean axioms.

## Module Structure & Result Mapping

Reusable foundations are factored into `PaperLib.Computability.Circuit.TorusPolynomial`,
`PaperLib.Computability.Circuit.ACC0TorusDegree`, and
`PaperLib.LinearAlgebra.IntegralLattice.ShortVector` (building on `Cslib.Circuits.Boolean.ACC0`,
`Cslib.majority`, `Cslib.threshold`, `Cslib.BooleanFunction.IsSymmetric`,
`Cslib.BitString.lowDegree`, `Cslib.BitString.orTest`, `Polynomial.parityAmplifier`,
`Matrix.not_exists_mulVec_le_iff`, and `TauCeti`'s Bombieri–Vaaler and Minkowski short-vector
theorems), and formalized in `Papers/arxiv_2607_12346/*.lean`:

- `Papers/arxiv_2607_12346/Defs.lean`:
  - Conjecture 1 (`conj:majlb`, `intro.tex:11`): `BarringtonConjecture`.
  - Definition 1 (`def:torus`, `intro.tex:67`): `IsTorusPolynomialApprox`, `tdeg`,
    `IsSymTorusPolynomialApprox`, `symTdeg`.
  - Theorem 1.1 (`thm:bhrushacc`, `intro.tex:83`): `acc0_torusDegree_polylog`.
  - Conjecture 2 (`conj:asymlb`, `intro.tex:125`): `AsymMajorityTorusConjecture` and
    `barringtonConjecture_of_asymMajorityTorusConjecture`.
  - Construction 1 (`cons:matm`, `prelims.tex:36`) & Theorem 2.1 (`thm:asymconvert`,
    `prelims.tex:50`): `matM`, `IsGood`, `IsGood.of_sub_eq_vecMul`, `asym_torus_lb_iff`,
    `lt_tdeg_iff_forall_isGood`.
  - Lemma 4.1 (`lem:shorttolb`, `lb.tex:11`): `asym_dual_of_odd_int_nullvec`.
  - Construction 5 (`cons:symmatm`, `sym_lb.tex:7`), Theorem 5.1 (`thm:symconvert`,
    `sym_lb.tex:16`), & Lemma 5.2 (`lem:symshorttolb`, `sym_lb.tex:31`): `symMatM`,
    `sym_torus_lb_iff`, `sym_dual_of_odd_int_nullvec`.
  - Conjecture 4 (`sym_lb.tex:241`): `MinL1SymNullspaceConjecture`.
- `Papers/arxiv_2607_12346/MajorityPlan.lean`:
  - Lemma 3.1 (`lem:zerozs`, `maj_plan.tex:24`): `exists_zero_lowWeight_torusPoly`.
  - Construction 2 (`cons:genray`, `maj_plan.tex:67`), Fact 3 (`fact:degzerosum`,
    `maj_plan.tex:129`), & Lemma 3.2 (`lem:genray`, `maj_plan.tex:92`): `genRayPoly`, `genRay`,
    `alternating_choose_poly_sum_eq_zero`, `matM_mulVec_genRay`.
  - Theorem 3.3 (`thm:zbounds`, `maj_plan.tex:146`): `isGood_of_abs_dualTarget_gt`,
    `abs_dualTarget_le_of_isTorusApprox`, `abs_dualTarget_le_majority`, and
    `zbounds_literal_counterexample`.
- `Papers/arxiv_2607_12346/MajorityInference.lean`:
  - Definition 2 (`maj_plan.tex:189`), Theorem 3.4 (`maj_plan.tex:200`), & Theorem 3.5
    (`thm:inferz`, `maj_plan.tex:206`): `IsIsolator`, `exists_isolator_of_sq_le_card`, `inferExpr`,
    `isGood_of_inferExpr_gt`, `unique_int_of_inferExpr_le`.
  - Construction 3 (`cons:orthvec`, `maj_plan.tex:310`) & Lemma 3.6 (`lem:orthvec`,
    `maj_plan.tex:328`): `orthVec`, `matM_mulVec_orthVec`, `orthVec_ne_zero`.
- `Papers/arxiv_2607_12346/AndLowerBound.lean`:
  - Construction 4 (`cons:extremebasis`, `lb.tex:44`), Lemma 4.2 (`lem:nullbasis`, `lb.tex:71`),
    Lemma 4.3 (`lem:dinv`, `lb.tex:80`), Lemma 4.4 (`lb.tex:113`), & Claim 4.5
    (`clm:extremebasis`, `lb.tex:122`): `extremeBasisInt`, `extremeBasisMatrix`,
    `fullInclusionMatrix_mul_mobius`, `mobius_mul_fullInclusionMatrix`, `nullBasisPrimeBasis`,
    `extremeBasisMatrix_eq_mul_basisChangeMatrix`, `isUnit_basisChangeMatrix`, `extremeBasis`.
  - Theorem 1.3 (`thm:andlb`, `intro.tex:158`, `lb.tex:4`): `lt_tdeg_andFn_of_lt`,
    `tdeg_andFn_ge_omega_log`, `tdeg_andFn_ge_logb`.
  - Lemma 4.6 (`lem:andub`, `lb.tex:143`): `tdeg_andFn_le_logb_sq`.
  - Theorem 4.7 (`thm:tightlb`, `lb.tex:175`): `tdeg_andFn_eq_of_tiny_err`,
    `tdeg_majorityFn_pow_two_eq_of_tiny_err`, `tdeg_and_majority_eq_infinitely_many`,
    `exists_torusApprox_deg_pred_of_ge`, `exists_symTorusApprox_deg_pred_of_ge`.
- `Papers/arxiv_2607_12346/SymmetricBounds.lean`:
  - Lemma 5.5 (`lem:latticebasis`, `sym_lb.tex:100`), Lemma 5.6 (`lem:symdet`, `sym_lb.tex:111`),
    & Lemma 5.7 (`lem:rotation`, `sym_lb.tex:122`): `symMatBBasis`, `mem_int_ker_symMatM_iff`,
    `det_symMatBInt_gram_eq`, `det_symMatB_gram_le`, `symMatM_mulVec_shiftVec`.
  - Theorem 5.4 (`thm:linfvec`, `sym_lb.tex:87`): `bombieri_vaaler_colSpan`,
    `bombieri_vaaler_colLattice`, `linfvec_literal_exponent_counterexample`.
  - Claim 5.3 (`clm:shortvec`, `sym_lb.tex:49`), Theorem 1.4 (`thm:andsymlb`, `intro.tex:174`),
    Theorem 1.2 (`thm:bhrushlb`, `intro.tex:117`), & Corollary 1 (`corr:symsep`, `sym_lb.tex:72`):
    `exists_unit_linf_symNullVec`, `symTdeg_andFn_omega`, `symTdeg_majorityFn_omega`,
    `sym_vs_asym_torus_separation`.
- `Papers/arxiv_2607_12346/SymmetricTradeoff.lean`:
  - Lemma 5.9 (`corr:lattice`, `sym_lb.tex:170`), Lemma 5.10 (`lem:symtradeoff`, `sym_lb.tex:183`),
    Lemma 5.11 (`lem:majdeltareduction`, `sym_lb.tex:219`), & Theorem 5.8 (`thm:symtradeoff`,
    `sym_lb.tex:161`): `minkowski_colLattice_l1`, `minkowski_literal_exponent_counterexample`,
    `exists_weight_symTdeg_exactWeight_tradeoff`, `symTdeg_exactWeight_le_of_majority`,
    `symTdeg_majorityFn_tradeoff`, `symTdeg_majorityFn_inv_sq_omega_sqrt`,
    `symTdeg_andFn_tradeoff_of_conjecture`, and `headline_nonvacuity_witness`.

## Formalization Notes

Three minor statement discrepancies in `arXiv:2607.12346v1` are clarified with exact repairs and
accompanied by verified counterexamples under standard Lean axioms; all downstream results hold as
stated:

1. **Shifted target in Theorem 3.3 (`thm:zbounds`, `maj_plan.tex:146–182`, `arXiv:2607.12346v1`):**
   The proof at `maj_plan.tex:163` and `172–180` establishes the exact bound
   `|Z(a) + f(a) / 2| ≤ ε · 2^{d+1} · C(|a|, d + 1)` (hence
   `|Z(a)| ≤ ε · 2^{d+1} · C(|a|, d + 1) + f(a) / 2`), formalized in
   `Papers.arxiv_2607_12346.isGood_of_abs_dualTarget_gt`,
   `Papers.arxiv_2607_12346.abs_dualTarget_le_of_isTorusApprox`, and
   `Papers.arxiv_2607_12346.abs_dualTarget_le_majority`. When `f(a) = 1` and `Z(a) = -1`, the
   unshifted bound `|Z(a)| ≤ ε · 2^{d+1} · C(|a|, d + 1)` (stated at `maj_plan.tex:151–154` for any
   `f` vanishing on inputs of Hamming weight at most `d`) can fall short by `1 / 2`: for every
   `n ≥ 20` and `ε = 1 / (20 n)`, `Papers.arxiv_2607_12346.zbounds_literal_counterexample`
   exhibits `1 ≤ d < n / 2`, a Boolean function `f` and normalized integer witness `Z` both
   vanishing on all inputs of Hamming weight at most `d`, and a degree-`≤ d` torus
   `ε`-approximation `P` of `f` with `|Z(a)| = 1 > ε · 2^{d+1} · C(|a|, d + 1)`.
2. **Lattice-rank exponent in Theorem 5.4 (`thm:linfvec`, `sym_lb.tex:87–95`, `arXiv:2607.12346v1`,
   citing Bombieri and Vaaler 1983):** For a full-column-rank `n × m` integer matrix `B`
   (`1 ≤ m < n`), the exponent in Bombieri–Vaaler's `ℓ^∞` short-vector bound is `1 / m` (the rank
   of the column lattice, as subsequently applied at `sym_lb.tex:143` with `m = n - d` and
   maximal-minor GCD `D = 1`) rather than `1 / (n - m)`, with division by `D` applying to the
   saturated lattice `col_ℚ(B) ∩ ℤⁿ` (which coincides with `B ℤᵐ` when `D = 1`). This is formalized
   in `Papers.arxiv_2607_12346.bombieri_vaaler_colSpan` and
   `Papers.arxiv_2607_12346.bombieri_vaaler_colLattice`, with the primitive `3 × 1` witness
   `B = [3, 4, 0]ᵀ` (`D = 1`, `√det(Bᵀ B) = 5`, minimum nonzero `‖v‖_∞ = 4 > √5`) verified in
   `Papers.arxiv_2607_12346.linfvec_literal_exponent_counterexample`. All downstream results
   (Claim 5.3, Theorem 1.4, Theorem 1.2, Corollary 1) hold unchanged.
3. **Lattice-rank exponent in Lemma 5.9 (`corr:lattice`, `sym_lb.tex:170–175`, `arXiv:2607.12346v1`,
   Minkowski's theorem):** Similarly, for a full-column-rank `n × m` integer matrix `B`
   (`1 ≤ m < n`), the determinant exponent in `‖v‖₁ ≤ √(m n) · det(Bᵀ B)^{1 / (2 m)}` is
   `1 / (2 m)` rather than `1 / (2 n)`, formalized in
   `Papers.arxiv_2607_12346.minkowski_colLattice_l1` with the primitive `2 × 1` witness
   `B = [5, 1]ᵀ` (`det(Bᵀ B) = 26`, minimum nonzero `‖v‖₁ = 6 > √2 · 26^{1/4}`) verified in
   `Papers.arxiv_2607_12346.minkowski_literal_exponent_counterexample`. Since `B̂(n, d)` has rank
   `m = n - d ≥ n / 2` in the regime of Lemma 5.10, both Lemma 5.10 and Theorem 5.8 hold unchanged.
