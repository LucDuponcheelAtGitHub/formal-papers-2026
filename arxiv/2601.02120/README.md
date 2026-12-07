# On the Subtractive Ideal Structure of Commutative Semirings

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Subtractive Ideal Structure of Commutative Semirings*
(`arXiv:2601.02120v2`) inside `namespace Papers.arxiv_2601_02120`, proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
external axioms.

## Source & Attribution

- **Title**: *On the Subtractive Ideal Structure of Commutative Semirings*
- **Author(s)**: Pubali Sengupta, Amartya Goswami, Pronay Biswas, Sujit Kumar Sardar
- **Copyright**: Copyright © 2026 Pubali Sengupta, Amartya Goswami, Pronay Biswas, Sujit Kumar Sardar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.02120 (`arXiv:2601.02120v2`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Verification status**: Every compiled definition, lemma, proposition, theorem, corollary, and
  separation example in `paper.tex` (`v2`, Sections 1–6.1) is
  formalized. Where a compiled statement in `arXiv:2601.02120v2` does not hold as literally
  stated under its printed hypotheses, both an explicit counterexample on genuine commutative
  semirings and a sharp repaired theorem are formally proved; see
  [Formalization Notes](#formalization-notes).
- **Canonical carriers**: `CommSemiring`, `Ideal`, `Ideal.IsPrime`, `Ideal.IsPrimary`,
  `Ideal.IsRadical`, `Ideal.radical`, `Submodule.colon`, `Submonoid`, `Localization`,
  `IsLocalization`, `UniqueFactorizationMonoid`, `GCDMonoid`, `IsPrincipalIdealRing`,
  `IdemCommSemiring`, `MinTropical`, `WithTop`, `Lex`, `RingCon`, `IsCancelAdd`,
  `IsCancelMulZero`, `IsOrderedRing`, `Subsemiring`, `MvPolynomial`, `Polynomial`, `NNRat`,
  `NNReal`, `ENNReal`, `ContinuousMap`, `IsBezout`, `T35Space`, `MeasurableSpace`,
  `Measurable` (from `Mathlib`), `Ideal.IsSubtractive`, `Ideal.subtractiveClosure`,
  `Ideal.bourneCon`, `Ideal.BourneQuotient` (from `PaperLib.Algebra.Semiring.BourneQuotient`),
  `Submodule.IsStrong` (from `PaperLib.Algebra.Semimodule.Subtractive`),
  `Semiring.IsLeftSubtractive`, `Semiring.IsVonNeumannRegular` (from
  `PaperLib.RingTheory.Artinian.PiRegular`), `Ideal.IsStronglyIrreducible` (from
  `PaperLib.RingTheory.Ideal.ZIdeal`), `TopologicalSpace.IsFSpace` (from
  `PaperLib.Topology.ContinuousMap.FSpace`), and `IsZeroSumFree` (from
  `PaperLib.Algebra.Semimodule.Boolean`). Note: `BoundedDistribLatticeSemiring` is retained as a
  local wrapper in `BasicResults.lean` because `PaperLib.Algebra.Semiring.Provenance` currently
  cannot be imported due to an upstream build failure in `PaperLib.Algebra.Tropical.Semiring`.

## Module Map

| Module | Paper Section | Key Declarations |
|---|---|---|
| [`Papers/arxiv_2601_02120.lean`](Papers/arxiv_2601_02120/) | Root | Public re-export of all 9 submodules |
| [`Defs.lean`](Papers/arxiv_2601_02120/Defs.lean) | Sec. 2 (`Preliminaries`) | `not_isStrong_span_two_nat`, `kContract`, `kExtend`, `IsKStronglyIrreducible`, `IsKIrreducible`, `IsKPrime`, `IsKSemiprime`, `IsKPrimary`, `IsKMaximal`, `SpecK`, `kRadical`, `IsKCongruence`, `subtractiveIdealOrderIsoKCongruence`, `isSubtractive_iff_le_mem`, `exists_subtractiveClosure_inf_ne`, `exists_subtractiveClosure_inf_ne_remark26` |
| [`BasicResults.lean`](Papers/arxiv_2601_02120/BasicResults.lean) | Sec. 3 (`Basic results`) & Rem. 2.6 | `IsKSimpleSemiring`, `CInfty`, `isKSimpleSemiring_cInfty`, `IsStronglyKSemiring`, `BoundedDistribLatticeSemiring`, `ideal_inf_sup_eq_of_isStronglyKSemiring`, `IsKMaximal.isKPrime`, `one_mem_subtractiveClosure_span_iff_forall_isKMaximal`, `krull_isKPrime_of_maximal_disjoint`, `isKPrime_iff_isKPrimary_of_isVonNeumannRegular`, `subtractiveClosure_inf_eq_of_isVonNeumannRegular`, `subtractiveClosure_finsetInf_eq_of_isVonNeumannRegular`, `IsIKSystem`, `isKStronglyIrreducible_tfae`, `isKStronglyIrreducible_tfae_of_ne_top`, `top_satisfies_principal_cond_not_isKStronglyIrreducible_and_not_isIKSystem`, `IsArithmeticSemiring`, `isArithmeticSemiring_iff_span_singleton`, `exists_isArithmeticSemiring_isKIrreducible_not_isKStronglyIrreducible`, `isKStronglyIrreducible_iff_isKIrreducible_of_isLeftSubtractive` |
| [`Quotients.lean`](Papers/arxiv_2601_02120/Quotients.lean) | Sec. 4 (`On quotient semirings`) | `isKPrime_kContract`, `ker_le_span_iff_span_eq`, `isKStronglyIrreducible_kContract`, `exists_surjective_hom_isKStronglyIrreducible_not_kContract`, `quotientIdeal`, `subtractiveIdealQuotientOrderIso`, `quotientIdeal_inf_eq_iff`, `isKStronglyIrreducible_quotientIdeal`, `exists_isArithmeticSemiring_isKStronglyIrreducible_quotientIdeal_not`, `isKStronglyIrreducible_quotientIdeal_iff_of_isArithmeticSemiring_isLeftSubtractive`, `isKIrreducible_iff_bot_quotient` |
| [`Localization.lean`](Papers/arxiv_2601_02120/Localization.lean) | Sec. 5 (`Under localisation`) & Cor. 6.7(1) | `locContractedSet`, `kContract_map_eq_self_of_mem_locContractedSet`, `localizationKStronglyIrreducibleOrderIso`, `isKPrimary_imp_isKStronglyIrreducible_tfae`, `kContract_kExtend_localization_eq`, `kExtend_localization_eq_top_iff`, `specKMap`, `isKPrime_mem_range_specKMap_iff`, `forall_isKContracted_isKPrime_iff_surjective_specKMap`, `injective_specKMap_of_forall_isKExtended`, `isKPrimary_map_localization`, `kContract_map_eq_of_isKPrimary_disjoint`, `colon_map_localization_eq`, `le_of_map_localization_le_of_isKPrimary`, `isKStronglyIrreducible_kContract_map_localization`, `isKStronglyIrreducible_map_localization_of_isKPrimary`, `isKStronglyIrreducible_of_map_localization_of_isKPrimary`, `isKStronglyIrreducible_and_isKPrimary_map_localization` |
| [`SpecialSemirings.lean`](Papers/arxiv_2601_02120/SpecialSemirings.lean) | Sec. 6 (Laskerian, VNR, PID, cones, weakly Noetherian) | `HasKPrimaryDecomposition`, `IsKLaskerianSemiring`, `isKPrime_iff_kRadical_eq_of_isKStronglyIrreducible`, `IsKStronglyIrreducible.isKPrimary_of_isKLaskerianSemiring`, `isKStronglyIrreducible_iff_isKPrimary_of_isVonNeumannRegular`, `vnrLocalizationKStronglyIrreducibleOrderIso`, `IsKPrime.isKMaximal_of_isPrincipalIdealRing`, `positiveCone`, `exists_positiveCone_diff_eq_not_isSubtractive_span_singleton`, `isSubtractive_span_singleton_positiveCone`, `exists_prime_mem_of_isKPrime`, `exists_ordered_conic_semidomain_prime_in_isKPrime_not_ufm`, `nonempty_ufm_of_isSubtractive_span_singleton_of_prime_mem_isKPrime`, `IsWeaklyNoetherianSemiring`, `exists_isWeaklyNoetherianSemiring_isKIrreducible_not_isKPrimary`, `IsKIrreducible.isKPrimary_of_isWeaklyNoetherianSemiring` |
| [`UniqueFactorization.lean`](Papers/arxiv_2601_02120/UniqueFactorization.lean) | Sec. 6 (UFSDs: Lem. 6.4, Thm. 6.5, Cor. 6.6, Cor. 6.7(2)) | `isKStronglyIrreducible_span_singleton_iff`, `isKStronglyIrreducible_span_singleton_iff_of_isLeftSubtractive`, `isKStronglyIrreducible_iff_forall_prime_pow_prod_mem`, `isKStronglyIrreducible_iff_forall_prime_pow_prod_mem_pos`, `isKStronglyIrreducible_iff_forall_prime_pow_prod_mem_of_isLeftSubtractive`, `isKStronglyIrreducible_iff_mem_or_mem_of_lcm_mem`, `isKStronglyIrreducible_iff_mem_or_mem_of_lcm_mem_ufm_of_isLeftSubtractive`, `IsKStronglyIrreducible.isKPrimary_of_principal_isSubtractive`, `IsKStronglyIrreducible.isKPrimary_of_isLeftSubtractive`, `exists_span_prime_pow_eq_of_isKStronglyIrreducible`, `exists_span_prime_pow_eq_of_isKStronglyIrreducible_of_isLeftSubtractive`, `ufsdLocalizationKStronglyIrreducibleOrderIso`, `ufsdLocalizationKStronglyIrreducibleOrderIso_of_isLeftSubtractive`, sharpness witnesses in `MinTropical (WithTop (Lex (ℕ × ℕ)))` and `ℤ` |
| [`AdditivelyIdempotent.lean`](Papers/arxiv_2601_02120/AdditivelyIdempotent.lean) | Sec. 6.1 (Order-theoretic ideal characterizations) | `IsKCancellationIdeal`, `exists_idemCommSemiring_mul_not_isSubtractive`, `exists_idemCommSemiring_isKCancellationIdeal_colon_ne`, `isKCancellationIdeal_tfae_of_mul_isSubtractive`, `isKPrime_iff_of_mul_le_mem`, `isKPrime_iff_forall_mul_le_mem_of_ne_top`, `isKSemiprime_iff_forall_sq_le_mem`, `exists_idemCommSemiring_ufsd_isKStronglyIrreducible_lcm_le_mem`, `isKStronglyIrreducible_iff_forall_lcm_le_mem`, `isKStronglyIrreducible_iff_forall_lcm_le_mem_ufm_of_isLeftSubtractive` |
| [`IdempotentCongruences.lean`](Papers/arxiv_2601_02120/IdempotentCongruences.lean) | Sec. 6.1 (Congruences, saturated & absolutely `k`-prime ideals) | `IsPrimeCongruence`, `IsKPrimeCongruence`, `excellentCon`, `satClosure`, `IsSaturated`, `isSubtractive_satClosure`, `satClosure_eq_subtractiveClosure`, `isSaturated_iff_isSubtractive`, `IsKMaximalCongruence`, `IsKMaximalCongruence.isKPrimeCongruence`, `isKMaximalCongruence_bourneCon_iff`, `IsKPrimeCongruence.isKIrreducibleCongruence`, `IsKIrreducible.isKIrreducibleCongruence`, `isExcellentIrreducibleCongruence_of_isKIrreducible_satClosure`, `IsAbsolutelyPrime`, `IsAbsolutelyKPrime`, `IsAbsolutelyKPrime.isKPrime`, `exists_idemCommSemiring_isKMaximal_not_isAbsolutelyKPrime`, `isAbsolutelyKPrime_of_unit_mod_excellentCon`, `IsKMaximal.isAbsolutelyKPrime_of_add_one_eq_one` |
| [`Examples.lean`](Papers/arxiv_2601_02120/Examples.lean) | Secs. 1–3 (Examples, separations, refutations) | `natTailModCon`, `exists_ringCon_nat_zeroClass_bot_ne_bot`, `isKPrimary_and_not_isKPrime_span_prime_sq_nat`, `mvPolyIdealXY`, `remark29_mvPoly_refutation`, `exists_isKIrreducible_not_isKStronglyIrreducible`, `isKStronglyIrreducible_of_isStronglyIrreducible`, `nnratPolyNonConstIdeal`, `eq_nnratPolyNonConstIdeal_of_isMaximal`, `isStronglyIrreducible_nnratPolyNonConstIdeal`, `not_isSubtractive_nnratPolyNonConstIdeal`, `qPlusSqrt2`, `isKSimpleSemiring_qPlusSqrt2`, `exists_ne_zero_not_isUnit_qPlusSqrt2`, `isFSpace_of_discreteTopology`, `isLeftSubtractive_continuousMap_nnreal`, `MeasurableNNRealFun`, `isLeftSubtractive_measurableNNRealFun`, `real_t35Space_isCancelAdd_not_isLeftSubtractive`, `not_forall_t35Space_not_isLeftSubtractive` |

## Standing Conventions

Following Golan (*Semirings and Their Applications*, Ch. 6–7), `k`-prime (`IsKPrime`), `k`-primary
(`IsKPrimary`), `k`-maximal (`IsKMaximal`), `k`-strongly irreducible (`IsKStronglyIrreducible`),
and `k`-irreducible (`IsKIrreducible`) ideals (as well as prime, `k`-maximal, `k`-irreducible, and
excellent-irreducible congruences) are proper (`I ≠ ⊤`, `θ ≠ ⊤`). `k`-semiprime ideals
(`IsKSemiprime`) allow `⊤`, matching `kRadical I = I`.

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled `v2` source
`paper.tex` (`arXiv:2601.02120v2`) of Pubali Sengupta, Amartya
Goswami, Pronay Biswas, and Sujit Kumar Sardar, *On the Subtractive Ideal Structure of
Commutative Semirings*. Each item below is backed by a Lean 4 counterexample on genuine
commutative semirings and a sharp repaired theorem proved under standard Lean axioms.

### Revisions Incorporated by the Authors in `v2`

Compared with the initial preprint (`v1`), `arXiv:2601.02120v2` (`2026-09-03`) resolved several
items directly in `paper.tex`:
- **Lemma 2.5(3)** (`paper.tex:149-156`) now asserts
  inclusion in general and equality when every $I_\lambda$ is a $k$-ideal, supplemented by
  **Remark 2.6** (`paper.tex:159-202`) giving a 4-element counterexample and
  stating finite-intersection distributivity in von Neumann regular semirings (both formalized in
  `exists_subtractiveClosure_inf_ne_remark26`,
  `subtractiveClosure_inf_eq_of_isVonNeumannRegular`, and
  `subtractiveClosure_finsetInf_eq_of_isVonNeumannRegular`).
- **Theorem 3.14** (`paper.tex:442-444`) and **Theorem 4.4** (`paper.tex:498-500`, formerly
  Theorem 4.6) now explicitly assume an arithmetic *$k$-semiring* (`Semiring.IsLeftSubtractive`);
  the `Cex6` counterexamples
  (`exists_isArithmeticSemiring_isKIrreducible_not_isKStronglyIrreducible` and
  `exists_isArithmeticSemiring_isKStronglyIrreducible_quotientIdeal_not`) remain in the package as
  sharpness witnesses showing that the $k$-semiring hypothesis is essential.
- **Proposition 4.2** of `v1` was removed in `v2` and replaced by a remark at `paper.tex:471`
  (witnessed by `exists_surjective_hom_isKStronglyIrreducible_not_kContract`); the conditional
  `k`-contraction stability lemmas are retained in `Quotients.lean` as supplementary results.
- **Equation `(\star)`** (`paper.tex:533`) now specifies $k$-ideals of $T^{-1}S$ (`locContractedSet`),
  **Lemma 5.5** (`paper.tex:599-601`, formerly Lemma 5.4) restricts the colon union to $s \in T$,
  and **Proposition 6.2(3)** (`paper.tex:752-764`) avoids Lemma 2.5(3).
- **Lemma 6.4**, **Theorem 6.5**, **Corollary 6.6**, **Corollary 6.7(2)** (UFSD case), and
  **Theorem 6.17** (`paper.tex:773-863, 984-986`) now assume a *subtractive* unique factorisation
  semidomain (`Semiring.IsLeftSubtractive`); the `MinTropical (WithTop (Lex (ℕ × ℕ)))` witnesses
  in `UniqueFactorization.lean` and `AdditivelyIdempotent.lean` remain as sharpness proofs showing
  that subtractivity cannot be omitted.
- **Theorem 6.31** of `v1` ("every $k$-maximal ideal is absolutely $k$-prime") was withdrawn in
  `v2` (with an explanatory commented remark at `paper.tex:1116-1118`); the `Zoi3` counterexample
  and the sufficient-condition theorems (`x + 1 = 1` and bounded distributive lattices) remain in
  `IdempotentCongruences.lean` as supplementary results.

### 1. Proposition 5.6(2)–(3) (`paper.tex:616-619`)

- **Compiled statements**: With $P \in \mathrm{Spec}_k(S)$ and $Q \in \mathrm{Spec}_k(S')$ fixed
  in the header (`paper.tex:610`), part (2) states "$P$ is a $k$-contracted ideal iff $\varphi_!$
  is surjective", and part (3) states "$Q$ is a $k$-extended ideal implies $\varphi_!$ is
  injective".
- **Counterexamples**:
  - Along $\mathbb{Z} \to \mathbb{Z}[1/2]$, $P = 3\mathbb{Z}$ is $k$-prime and $k$-contracted,
    while $\varphi_!$ misses $2\mathbb{Z}$ (`exists_isKContracted_isKPrime_not_surjective_specKMap`).
  - Along $\mathbb{Z} \hookrightarrow \mathbb{Z}[X]$, $Q = (0)$ is $k$-prime and $k$-extended,
    while $(0)$ and $(X)$ have the same contraction (`exists_isKExtended_isKPrime_not_injective_specKMap`).
- **Repair**: Quantifying universally over all $P \in \mathrm{Spec}_k(S)$ in (2) and all
  $Q \in \mathrm{Spec}_k(S')$ in (3) (matching the proof at `paper.tex:627-630`) holds in full
  generality (`forall_isKContracted_isKPrime_iff_surjective_specKMap`,
  `injective_specKMap_of_forall_isKExtended`).

### 2. Proposition 5.7(1) (`paper.tex:642`) — Missing disjointness hypothesis

- **Compiled statement**: If $I$ is a $k$-primary ideal of $S$ with $\mathcal{R}_k(I) = P$, then
  $I S_T$ is a $k$-primary ideal of $S_T$ (without assuming $P \cap T = \emptyset$, which appears
  in parts (2)–(4)).
- **Counterexample**: For $S = \mathbb{N}$, $I = 4\mathbb{N}$, and $T = \{2^k\}$, $I$ is
  $k$-primary yet $I S_T = S_T$ is improper and hence not $k$-primary
  (`exists_isKPrimary_localization_not_isKPrimary` in `Localization.lean`).
- **Repair**: Under $P \cap T = \emptyset$ (equivalently $I \cap T = \emptyset$), $I S_T$ is
  $k$-primary (`isKPrimary_map_localization`).

### 3. Lemma 6.4(1) (`paper.tex:777`) — Distinct vs. non-associated primes

- **Compiled statement**: In a subtractive unique factorisation semidomain $S$, a proper ideal
  $I$ is $k$-strongly irreducible iff whenever $p_1^{n_1} \cdots p_r^{n_r} \in I$ with distinct
  prime elements $p_i$ and $n_i \ge 1$, one has $p_j^{n_j} \in I$ for some $j$.
- **Counterexample**: In the subtractive UFSD $\mathbb{Z}$, $(4)$ is $k$-strongly irreducible and
  $2 \neq -2$ are distinct associated primes with $2^1 (-2)^1 \in (4)$ yet $2, -2 \notin (4)$
  (`int_isKStronglyIrreducible_span_four_and_distinct_primes_associated` in
  `UniqueFactorization.lean`).
- **Repair**: Requiring the prime elements $p_i$ to be pairwise non-associated makes the
  characterization hold in full generality (`isKStronglyIrreducible_iff_forall_prime_pow_prod_mem_pos`,
  `isKStronglyIrreducible_iff_forall_prime_pow_prod_mem_of_isLeftSubtractive`).

### 4. Lemma 6.9 (`paper.tex:885-887`) — Principal ideals in positive cones

- **Compiled statement**: If $S = R^+$ is the positive cone of a partially ordered ring $R$ with
  $D(S) = R$, then every principal ideal of $S$ is a $k$-ideal.
- **Cause**: From $y = a(t - s) \ge 0$ with $a \ge 0$, one cannot infer $t - s \ge 0$ in a general
  partially ordered ring.
- **Counterexample**: In $R = \mathbb{Z}[X]$ with coefficientwise partial order, $S = R^+ =
  \mathbb{N}[X]$ satisfies $D(S) = R$, yet for $a = 1 + X$ we have
  $(1 + X^3) + (X + X^2) = (1 + X)(1 + X^2) \in \langle 1 + X \rangle$ and
  $X + X^2 = (1 + X)X \in \langle 1 + X \rangle$, while $1 + X^3 = (1 + X)(1 - X + X^2)$ is not
  divisible by $1 + X$ in $\mathbb{N}[X]$
  (`exists_positiveCone_diff_eq_not_isSubtractive_span_singleton` in `SpecialSemirings.lean`).
- **Repair**: Every principal ideal of $R^+$ is subtractive whenever $0 < a$ and $0 \le a u$
  imply $0 \le u$ (`isSubtractive_span_singleton_positiveCone_of_mul_nonneg_right`), in particular
  for every linearly ordered commutative ring (`isSubtractive_span_singleton_positiveCone`).

### 5. Theorem 6.11 (`paper.tex:908-910`) — Converse of Theorem 6.10

- **Compiled statement**: If $S$ is a cancellative, partially ordered, conic semidomain in which
  every nonzero $k$-prime ideal contains a prime element, then $S$ is a UFSD.
- **Cause**: The proof applies Lemma 6.9 to deduce that $\langle x \rangle$ is a $k$-ideal.
- **Counterexample**: The subsemiring $S = \{0\} \cup \{q \in \mathbb{Q} \mid q \ge 1\} \subseteq
  \mathbb{Q}$ is cancellative, linearly ordered, zero-sum-free, and $k$-ideal simple (so it has no
  nonzero $k$-prime ideals, making the hypothesis vacuously true), yet $S$ has no irreducible
  elements and is not a UFSD
  (`exists_ordered_conic_semidomain_prime_in_isKPrime_not_ufm` in `SpecialSemirings.lean`).
- **Repair**: Assuming every principal ideal of $S$ is subtractive (for instance, when $S = R^+$
  for a linearly ordered integral domain $R$), the conclusion holds
  (`nonempty_ufm_of_isSubtractive_span_singleton_of_prime_mem_isKPrime`,
  `nonempty_ufm_positiveCone_of_prime_mem_isKPrime`).

### 6. Proposition 6.12 (`paper.tex:918-920`)

- **Compiled statement**: In a weakly Noetherian semiring, every $k$-irreducible ideal is
  $k$-primary.
- **Cause**: The proof intersects $A = \langle a^m \rangle + I$ and $B = \langle b \rangle + I$
  and invokes $k$-irreducibility of $I$, which requires $A$ and $B$ to be $k$-ideals.
- **Counterexample**: In the 4-element finite (hence weakly Noetherian) commutative semiring
  `WNCex4` (`SpecialSemirings.lean`), the zero ideal $\perp$ is $k$-irreducible (in fact the
  only proper subtractive ideal) yet $a b = 0$ with $b \neq 0$ and $a^n = a \neq 0$ for all
  $n \ge 1$ (`exists_isWeaklyNoetherianSemiring_isKIrreducible_not_isKPrimary`).
- **Repair**: In any weakly Noetherian $k$-semiring, every $k$-irreducible ideal is $k$-primary
  (`IsKIrreducible.isKPrimary_of_isWeaklyNoetherianSemiring`).

### 7. Product of $k$-ideals (`paper.tex:931`) & Proposition 6.14 `(1) ⇒ (2)` (`paper.tex:939-962`)

- **Compiled statements**: `paper.tex:931` and `paper.tex:955` assert that in an additively
  idempotent semiring the product $IJ$ of two $k$-ideals is a $k$-ideal, and Proposition 6.14
  claims that for a nonzero $k$-ideal $I$, (1) $I$ is $k$-cancellation, (2) $(IJ : I) = J$ for
  all $k$-ideals $J$, and (3) $IJ \subseteq IK \Rightarrow J \subseteq K$ for all $k$-ideals
  $J, K$ are equivalent.
- **Counterexample**: In the 5-element additively idempotent commutative semiring `CancelCex5`
  (`AdditivelyIdempotent.lean`), $I = \{0, 3, 4\}$ is a nonzero $k$-cancellation ideal (the
  $k$-ideals are $\{0\}, I, S$ with distinct products $\{0\}, \{0, 4\}, I$), yet $I^2 = \{0, 4\}$
  is not subtractive ($3 \le 4$ while $3 \notin I^2$) and $2 \in (I^2 : I) \setminus I$, so
  $(I^2 : I) \neq I$. Formalized as `exists_idemCommSemiring_mul_not_isSubtractive` and
  `exists_idemCommSemiring_isKCancellationIdeal_colon_ne`.
- **Repair**: Implications `(2) ⇒ (3) ⇒ (1)` hold unconditionally (`le_of_mul_le_of_colon_eq`,
  `isKCancellationIdeal_of_mul_le_imp`), and full equivalence `(1) ⇔ (2) ⇔ (3)` holds whenever
  $I J$ is subtractive for every subtractive ideal $J$
  (`isKCancellationIdeal_tfae_of_mul_isSubtractive`).

### 8. Remark 2.10(2) (`paper.tex:235`) — $\langle x, y \rangle$ in $\mathbb{N}[x, y]$

- **Compiled statement**: In $\mathbb{N}[x, y]$, $\langle x, y \rangle$ is $k$-irreducible, and
  for $I = \langle x, y^2 \rangle$ and $J = \langle x^2, y \rangle$ we have
  $\langle x, y^2 \rangle \cap \langle x^2, y \rangle \subseteq \langle x, y \rangle$ with
  $\langle x, y^2 \rangle \nsubseteq \langle x, y \rangle$ and
  $\langle x^2, y \rangle \nsubseteq \langle x, y \rangle$.
- **Refutation**: In $\mathbb{N}[x, y]$ (`MvPolynomial (Fin 2) ℕ`), $y^2 = y \cdot y \in
  \langle x, y \rangle$ and $x^2 = x \cdot x \in \langle x, y \rangle$, so both
  $\langle x, y^2 \rangle \subseteq \langle x, y \rangle$ and
  $\langle x^2, y \rangle \subseteq \langle x, y \rangle$ hold. Moreover,
  $\langle x, y \rangle = \ker(\mathrm{constantCoeff})$ is $k$-prime (`isKPrime_mvPolyIdealXY`),
  and hence $k$-strongly irreducible as well as $k$-irreducible (`remark29_mvPoly_refutation` in
  `Examples.lean`).
- **Repair (separation witness)**: The existence of a $k$-irreducible ideal that is not
  $k$-strongly irreducible holds in the 6-element commutative semiring `Cex6`
  (`exists_isKIrreducible_not_isKStronglyIrreducible` in `Examples.lean`, via
  `exists_isArithmeticSemiring_isKIrreducible_not_isKStronglyIrreducible` in `BasicResults.lean`).

### 9. Remark 2.10 (`paper.tex:237`) — $\mathbb{Q}_+[X] \setminus \mathbb{Q}_+$ omits $0$

- **Compiled statement**: Remark 2.10 states *"take the unique maximal ideal
  $\mathbb{Q}_+[X] \setminus \mathbb{Q}_+$ in the semiring $\mathbb{Q}_+[X]$, which is not a
  $k$-ideal"*.
- **Discrepancy**: Because $0 \in \mathbb{Q}_+$, the literal set difference
  $\mathbb{Q}_+[X] \setminus \mathbb{Q}_+$ omits $0$ (`zero_notMem_nnratPoly_diff_const` in
  `Examples.lean`) and is not an ideal.
- **Repair**: Adjoining $0$ yields $(\mathbb{Q}_+[X] \setminus \mathbb{Q}_+) \cup \{0\} =
  \{0\} \cup \{f \in \mathbb{Q}_+[X] \mid \deg(f) > 0\}$ (`nnratPolyNonConstIdeal`,
  `coe_nnratPolyNonConstIdeal_eq` in `Examples.lean`), which is indeed the unique maximal ideal of
  $\mathbb{Q}_+[X]$ (`isMaximal_nnratPolyNonConstIdeal`, `eq_nnratPolyNonConstIdeal_of_isMaximal`)
  and is prime, radical, and strongly irreducible while failing to be subtractive
  (`not_isSubtractive_nnratPolyNonConstIdeal`).

### 10. Remark 3.4 (`paper.tex:334-336`) — $C^+(X)$ over Tychonoff spaces

- **Compiled statement**: Remark 3.4 states *"take the semiring $C^+(X)$ for any Tychonoff
  space $X$, Then with pointwise addition and multiplication, $C^+(X)$ is a cancellative
  semiring, but not all ideals are $k$-ideals; see Biswas–Bag–Sardar (Example 3.1)"*.
- **Refutation**: The existential claim holds (for $X = \mathbb{R}$, $T_{3\frac{1}{2}}$ holds and
  $C(\mathbb{R}, \mathbb{R}_{\ge 0})$ is additively cancellative yet not a $k$-semiring, proved in
  `real_t35Space_isCancelAdd_not_isLeftSubtractive` in `Examples.lean`), whereas the literal
  universal quantifier over *"any Tychonoff space $X$"* fails: every discrete space (in particular
  `Fin 2`) is both Tychonoff and an $F$-space, so $C(\mathrm{Fin}\ 2, \mathbb{R}_{\ge 0})$ is a
  $k$-semiring (`t35Space_fin_two_and_isLeftSubtractive`,
  `not_forall_t35Space_not_isLeftSubtractive`).
- **Repair**: For a Tychonoff space $X$, $C(X, \mathbb{R}_{\ge 0})$ is a $k$-semiring whenever
  $X$ is an $F$-space (`isLeftSubtractive_continuousMap_nnreal`), and fails to be a $k$-semiring on
  non-$F$ Tychonoff spaces such as $\mathbb{R}$.

### 11. Theorem 3.11 (`paper.tex:396-403`) — Properness at $I = S$

- **Compiled statement**: For any $k$-ideal $I$ of a semiring $S$ (without assuming $I \neq S$),
  the following are equivalent: (1) $I$ is $k$-strongly irreducible, (2) whenever
  $\mathcal{C}_k(\langle a \rangle) \cap \mathcal{C}_k(\langle b \rangle) \subseteq I$ we have
  $a \in I$ or $b \in I$, and (3) $S \setminus I$ is an $i_k$-system.
- **Counterexample**: For any commutative semiring $S$, the improper $k$-ideal $I = S$ (`⊤`)
  satisfies (2) vacuously, whereas (1) fails (since $k$-strongly irreducible ideals are proper)
  and (3) fails (since $S \setminus S = \emptyset$ is empty, whereas $i_k$-systems are non-empty by
  Definition 3.10). Formalized in
  `top_satisfies_principal_cond_not_isKStronglyIrreducible_and_not_isIKSystem` (and
  `not_isIKSystem_compl_top`) in `BasicResults.lean`.
- **Repair**: Equivalence `(1) ⇔ (3)` holds unconditionally for all $k$-ideals
  (`isKStronglyIrreducible_iff_isIKSystem_compl`); conjoining $I \neq S$ to (2) yields the full
  three-way equivalence for all $k$-ideals (`isKStronglyIrreducible_tfae`); and restricting to
  proper $k$-ideals $I \neq S$ yields the literal three-way equivalence
  (`isKStronglyIrreducible_tfae_of_ne_top`).

### 12. Theorem 6.15 — Properness at $I = S$

- **Compiled statement**: For a $k$-ideal $I$ of an additively idempotent semiring $S$ (without
  explicitly assuming $I \neq S$), $I$ is $k$-prime if and only if whenever $x y \le z$ for
  some $z \in I$ (with respect to the natural partial order $a \le b \iff a + b = b$), one has
  $x \in I$ or $y \in I$.
- **Discrepancy**: For any additively idempotent commutative semiring $S$, the improper
  $k$-ideal $I = S$ (`⊤`) satisfies the order-theoretic condition vacuously (since every element
  lies in $S$), whereas $I = S$ is not $k$-prime because $k$-prime ideals are proper
  ($I \neq \top$).
- **Repair**: Conjoining $I \neq \top$ to the order-theoretic condition yields an equivalence
  valid for every $k$-ideal $I$ (`isKPrime_iff_of_mul_le_mem` in `AdditivelyIdempotent.lean`),
  and restricting to proper $k$-ideals $I \neq \top$ yields the literal equivalence
  (`isKPrime_iff_forall_mul_le_mem_of_ne_top`).
