# Prime Quadruplets and Jump Conditions on Arithmetic Functions (`arXiv:2606.10331`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Himaghna Roy Choudhury and Shicheng Wei, *Prime Quadruplets and Jump Conditions on Arithmetic Functions* (`arXiv:2606.10331`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) under `namespace Papers.arxiv_2606_10331`.

## Formalization Notes

None.

All compiled definitions, theorems, proofs, and the 166 computed solutions in Appendix A of `arXiv:2606.10331` (*Prime Quadruplets and Jump Conditions on Arithmetic Functions*, Himaghna Roy Choudhury and Shicheng Wei) verify without modification. (The paper itself explicitly identifies and corrects the printed `64 (mod 72)` typographical slip in R. Stephan's earlier conjecture to `65 (mod 72)`.)

## Source & Attribution

- **Title**: *Prime Quadruplets and Jump Conditions on Arithmetic Functions*
- **Author(s)**: Himaghna Roy Choudhury, Shicheng Wei
- **Copyright**: Copyright © 2026 Himaghna Roy Choudhury, Shicheng Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.10331 (`arXiv:2606.10331v4`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Verified unconditionally under standard Lean axioms**:
  - All definitions (`SatisfiesJumpConditions`, `IsCompositeJumpSolution`, `IsPrimeQuadruplet`), minimality of `n = 65` among composite solutions (`smallest_isCompositeJumpSolution_65`), and non-redundancy/sharpness witnesses (`n = 5`, `n = 45`, `n = 4`, `k = 1`).
  - Forward construction `isCompositeJumpSolution_mul_add_eight_of_isPrimeQuadruplet` and the complete squarefree-semiprime characterization (`satisfiesJumpConditions_semiprime_iff`, `satisfiesJumpConditions_semiprime_iff_unordered`, `satisfiesJumpConditions_of_isSemiprime_squarefree_iff`).
  - Unconditional residue congruence `p * (p + 8) ≡ 65 [MOD 72]` for every prime quadruplet (`mul_add_eight_modEq_65_of_isPrimeQuadruplet`).
  - Auxiliary functions `A(m)`, `B(m)`, `T(m)`, `Q(m)`, the rational Euler product for `φ(m) * σ(m) / m ^ 2`, bounds `Q(r ^ e) < r ^ e` and `m < Q(m)` for `2 ≤ m.primeFactors.card`, and Theorem 3.1 (`not_satisfiesJumpConditions_prime_pow`, `not_isPrimePow_of_isCompositeJumpSolution`).
  - Section 4 (Algorithmic Method) sieve primality criterion (`n.Prime ↔ φ n = n - 1` for `2 ≤ n`), complete OEIS `A007530` prefix up to `2081` (`a007530Prefix_complete`), and verification that all 166 Appendix A entries are strictly increasing below `10 ^ 12`, satisfy `n = p * (p + 8)` for verified prime quadruplets `5 ≤ p ≤ 983441`, satisfy `IsCompositeJumpSolution n`, are squarefree semiprimes, and satisfy `n ≡ 65 [MOD 72]`.
- **Conditional implications on open conjectures**: `McCranieConjecture`, `StephanResidueConjecture`, and `PrimeQuadrupletsInfinite` are formulated as `Prop` predicates and assumed explicitly as hypotheses in `stephanResidueConjecture_of_mcCranieConjecture`, `primeQuadrupletsInfinite_of_mcCranieConjecture`, and `infinite_isCompositeJumpSolution_of_primeQuadrupletsInfinite`.
- **Computational search boundary**: The negative exhaustiveness claim that no further composite integers in `[65, 10 ^ 12)` outside the 166 tabulated entries satisfy the jump conditions originates from the authors' external C++ segmented-sieve run and is not re-executed inside Lean (`n < 65` completeness and all 166 tabulated solutions are formally proved in Lean).

## Section-to-Module Map

| Source section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1, Section 2 Def. 2.1 | `Papers/arxiv_2606_10331/Defs.lean` | `SatisfiesJumpConditions`, `IsCompositeJumpSolution`, `IsPrimeQuadruplet`, `McCranieConjecture`, `StephanResidueConjecture`, `PrimeQuadrupletsInfinite`, `smallest_isCompositeJumpSolution_65`, `not_stephan_printed_64_mod_72` |
| Section 1–2 | `Papers/arxiv_2606_10331/Semiprime.lean` | `satisfiesJumpConditions_semiprime_iff`, `satisfiesJumpConditions_semiprime_iff_unordered`, `satisfiesJumpConditions_of_isSemiprime_squarefree_iff`, `mul_add_eight_modEq_65_of_isPrimeQuadruplet`, `stephanResidueConjecture_of_mcCranieConjecture`, `primeQuadrupletsInfinite_of_mcCranieConjecture` |
| Section 3 | `Papers/arxiv_2606_10331/PrimePower.lean` | `totientDeficit`, `sigmaExcess`, `jumpGap`, `quadDefect`, `totient_mul_sigma_div_sq_eq_prod`, `quadDefect_lt_self_of_prime_pow`, `self_lt_quadDefect_of_two_le_card_primeFactors`, `not_satisfiesJumpConditions_prime_pow`, `not_isPrimePow_of_isCompositeJumpSolution` |
| Section 2 (`A007530`), Section 4, Appendix A | `Papers/arxiv_2606_10331/Empirical.lean` | `sieve_prime_iff_totient_eq_sub_one`, `a007530Prefix_complete`, `computedSolutionsUpTo10Pow12`, `forall_mem_computedSolutionsUpTo10Pow12_isCompositeJumpSolution`, `forall_mem_computedSolutionsUpTo10Pow12_modEq_65` |
| Umbrella export | `Papers/arxiv_2606_10331.lean` | Re-exports `Defs`, `Semiprime`, `PrimePower`, `Empirical` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_10331'
lake exe axioms --module 'Papers.arxiv_2606_10331'
```
