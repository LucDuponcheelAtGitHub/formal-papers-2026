# Power Sums of Critical Points of Gap Polynomials for Symmetric and Pseudo-Symmetric Numerical Semigroups

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pavel Grinfeld, *"Power sums of critical points of gap polynomials for symmetric and pseudo-symmetric numerical semigroups"* (`arXiv:2609.03049v2`, submitted 2026-09-04).

## Formalization Notes

Source audited: Pavel Grinfeld, *"Power sums of critical points of gap polynomials for symmetric and pseudo-symmetric numerical semigroups"*, `arXiv:2609.03049v2` (submitted 2026-09-04; `PowerSumsOfCriticalPoints.tex`).

### 1. Nonzero Hypothesis `i ≠ 0` in the Section 3 Unnumbered Shift Lemma

- **Source location**: Section 3, unnumbered Lemma (`PowerSumsOfCriticalPoints.tex`, lines 154–156 of `arXiv:2609.03049v2`).
- **Source statement**: *"Lemma. For a pseudo-symmetric semigroup $S$, if $i \in S$ then $F/2 + i \in S$."*
- **Discussion**: In Section 1 (lines 42–46), a numerical semigroup $S$ is defined to contain $0$, while for any numerical semigroup with an even Frobenius number $F$, $F/2$ is a gap ($F/2 \notin S$, lines 68–69 and 156). Taking $i = 0 \in S$ therefore gives $F/2 + 0 = F/2 \notin S$ for every pseudo-symmetric numerical semigroup $S$. In the proof on line 156, the step *"suppose, on the contrary, that $F/2 + i \in G$. Then, by symmetry, $F - (F/2 + i) = F/2 - i \in S$"* applies the pseudo-symmetry condition ($x \in G \implies F - x \in S$ for $x \neq F/2$, lines 70–72) to $x = F/2 + i$, which requires $F/2 + i \neq F/2$, i.e., $i \neq 0$.
- **Lean counterexample and general sharpness**:
  - Concrete counterexample on $S = \langle 4, 5, 7 \rangle = \{0, 4, 5, 7, 8, \ldots\}$ ($F = 6$, $G = \{1, 2, 3, 6\}$): `Papers.arxiv_2609_03049.not_forall_half_frobenius_add_mem_examplePseudoSymmetricSemigroup` (`Papers/arxiv_2609_03049/GapPowerSums.lean`), showing `IsPseudoSymmetric S`, `S.numericalFrobenius = 6`, and `¬ ∀ i ∈ S, 6 / 2 + i ∈ S` (since $0 \in S$ and $3 \notin S$).
  - General sharpness across all pseudo-symmetric numerical semigroups: `Papers.arxiv_2609_03049.zero_mem_and_half_frobenius_add_zero_notMem` (`Papers/arxiv_2609_03049/Defs.lean`).
- **Amended statement and downstream impact**: Formalized with `(hi0 : i ≠ 0)` as `Papers.arxiv_2609_03049.half_frobenius_add_mem_of_isPseudoSymmetric` (`Papers/arxiv_2609_03049/Defs.lean`). When the lemma is applied in the proof of the main theorem (lines 161–167), the summation index satisfies $1 \le i \le F/2 - 1$, so $i \neq 0$ holds automatically and the main theorem and all corollaries of the paper are completely unaffected.

## Source & Attribution

- **Title**: *Power sums of critical points of gap polynomials for symmetric and pseudo-symmetric numerical semigroups*
- **Author(s)**: Pavel Grinfeld (Drexel University)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.03049 (`arXiv:2609.03049v2`); arXiv math.AC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, remark, corollary, and concrete example in `PowerSumsOfCriticalPoints.tex` (`arXiv:2609.03049v2`) is formalized inside `namespace Papers.arxiv_2609_03049` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems and no conditional or conjecture hypotheses.

Results over characteristic-zero fields are provided in two complementary forms:

1. **Tuple form (`[Field K] [CharZero K]`)**: given any characteristic-zero field `K` and any `(F - 1)`-tuple `r : Fin (F - 1) → K` of critical points counted with multiplicity (`IsCriticalPointTuple P r`), the power sums `∑ i, r i ^ g`, power-sum products, homogeneous symmetric polynomials of gap degree, and critical-value sums vanish.
2. **Multiset form (`[Field K] [CharZero K] [IsAlgClosed K]`)**: over any algebraically closed field of characteristic zero (such as `ℂ`), `criticalPoints P = P.derivative.roots` has cardinality `F - 1`, and the corresponding identities hold directly on `criticalPoints P` and `criticalPowerSum P`.

## Canonical Carriers Reused

- Numerical semigroups, gaps, conductor, genus, Frobenius number, and symmetric numerical semigroups: `AddSubmonoid ℕ`, `AddSubmonoid.IsNumericalSemigroup`, `AddSubmonoid.numericalGaps`, `AddSubmonoid.numericalConductor`, `AddSubmonoid.numericalFrobenius`, and `AddSubmonoid.IsSymmetricNumerical` (`TauCeti.NumberTheory.NumericalSemigroup.Basic`, `PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup`).
- Univariate polynomials, derivatives, roots with multiplicity, and Vieta relations: `Polynomial`, `Polynomial.derivative`, `Polynomial.roots`, and `Multiset.esymm` (`Mathlib`).
- Symmetric and homogeneous multivariate polynomials, integer partitions, Newton's identities, and the power-sum basis of homogeneous symmetric polynomials: `MvPolynomial.IsSymmetric`, `MvPolynomial.IsHomogeneous`, `MvPolynomial.psum`, `MvPolynomial.psumPart`, `MvPolynomial.esymm`, `MvPolynomial.symmetricSubalgebra.aevalMultiset`, `Nat.Partition`, and `TauCeti.span_psumPart_eq_symmetricHomogeneousSubmodule` (`Mathlib`, `TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis`).

## Module Map

- `Papers/arxiv_2609_03049/Defs.lean`:
  - Section 1 (lines 42–85): largest-gap characterization of the Frobenius number (`isGreatest_numericalGaps_iff`), gap-reflection characterizations of symmetric numerical semigroups (`isSymmetricNumerical_iff_mem_iff_notMem`, `isSymmetricNumerical_iff_sub_mem`), oddness of `F` in the symmetric case (`not_isSymmetricNumerical_of_even_frobenius`, `odd_of_isSymmetricNumerical`), pseudo-symmetric numerical semigroups (`IsPseudoSymmetric`), and gap and pseudo-gap polynomials (`IsGapPolynomial`, `IsPseudoGapPolynomial`).
  - Section 3 (lines 107–110, 154–156): formal derivative expansion (`IsGapPolynomial.derivative_eq_sum_range`), repaired pseudo-symmetric shift lemma (`half_frobenius_add_mem_of_isPseudoSymmetric`), and universal `i = 0` sharpness (`zero_mem_and_half_frobenius_add_zero_notMem`).
- `Papers/arxiv_2609_03049/CriticalPoints.lean`:
  - Section 2 (lines 91–96): critical-point multiset (`criticalPoints`), `(F - 1)`-tuples of critical points (`IsCriticalPointTuple`, `IsGapPolynomial.exists_isCriticalPointTuple`), Vieta formulas, and critical power sums (`criticalPowerSum`).
  - Section 3 (lines 111–135, 158–162): normalized derivative coefficients `C_n` (`monicDerivCoeff`), monic derivative `M(z)` (`monicDerivative`, `IsGapPolynomial.monicDerivative_eq_sum_range`), and Newton's identities (`criticalPowerSum_eq_neg_sum_sub`, `sum_pow_eq_neg_sum_sub`, `criticalPowerSum_one_eq_neg_monicDerivCoeff`, `criticalPowerSum_half_frobenius_eq_neg_sum_sub`).
- `Papers/arxiv_2609_03049/GapPowerSums.lean`:
  - Section 2 & Section 3 (lines 89–101, 132–168): main theorem proving `p_g = 0` for every gap `g ∈ S.numericalGaps` in the symmetric case (`sum_pow_eq_zero_of_isSymmetricNumerical`, `criticalPowerSum_eq_zero_of_isSymmetricNumerical`) and pseudo-symmetric case (`sum_pow_eq_zero_of_isPseudoSymmetric`, `criticalPowerSum_eq_zero_of_isPseudoSymmetric`), plus unified forms (`sum_pow_eq_zero`, `criticalPowerSum_eq_zero`).
  - Section 3, Remark (lines 169–173): vanishing of `p_g` for `g ∉ {F / 2, F}` and exact formulas `p_{F/2} = -(F c_{F/2}) / (4 c_F)` and `p_F = (F c_{F/2}^2) / (8 c_F^2)` (together with `c_{F/2} ≠ 0` nonvanishing equivalences) when the `z^{F/2}` term is retained for a pseudo-symmetric semigroup.
  - Concrete witnesses: symmetric semigroup `⟨4, 5⟩` (`F = 11`, gaps `{1, 2, 3, 6, 7, 11}`, Section 1 lines 44–66) with complex gap polynomial `z^11 + z^7 + z^3 + z`, and pseudo-symmetric semigroup `⟨4, 5, 7⟩` (`F = 6`, gaps `{1, 2, 3, 6}`) with `z^6 + z^2 + z` and unomitted middle-term benchmark `z^6 + z^3 + z`.
- `Papers/arxiv_2609_03049/Corollaries.lean`:
  - Section 4, Corollary 1 (lines 181–186): vanishing of power-sum products with at least one gap exponent (`aeval_prod_psum_eq_zero`, `prod_sum_pow_eq_zero`, `prod_criticalPowerSum_eq_zero`, `aeval_psumPart_eq_zero`, `aevalMultiset_psumPart_eq_zero`).
  - Section 4, Corollary 2 (lines 188–207): partition gap-part lemma (`exists_mem_parts_mem_numericalGaps`), vanishing of homogeneous symmetric polynomials of gap degree (`aeval_eq_zero_of_isHomogeneous`, `aevalMultiset_eq_zero_of_isHomogeneous`), and vanishing of elementary symmetric polynomials of gap degree (`aeval_esymm_eq_zero`, `esymm_criticalPoints_eq_zero`).
  - Section 4, Corollary 3 (lines 209–230): vanishing of the sum of the critical values (`sum_eval_eq_zero`, `sum_map_eval_criticalPoints_eq_zero`), plus concrete complex instantiations on `⟨4, 5⟩` and `⟨4, 5, 7⟩`.
