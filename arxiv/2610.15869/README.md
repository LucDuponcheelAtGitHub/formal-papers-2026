# Semiprime and Real Submodules of Arbitrary Modules (`arXiv:2610.15869`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jakob Cimprič's preprint *Semiprime and real submodules of arbitrary modules are intersections of prime and real prime submodules* (`arXiv:2610.15869`).

## Source & Attribution

- **Title**: *Semiprime and real submodules of arbitrary modules are intersections of prime and real prime submodules*
- **Author(s)**: Jakob Cimprič
- **Copyright**: Copyright © 2026 Jakob Cimprič (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15869v1 (`arXiv:2610.15869v1`); arXiv math.AC, math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, main theorems (Theorems A, B, and C), examples, and noncommutative / $*$-ring remarks from the compiled source (`semiprime-real-decomposition-arxiv.tex`). Every theorem is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

The two open research questions posed at the end of Section 6 (Question 6.3 on noncommutative decomposition and Question 6.4 on commutative rings with nontrivial involution) are open questions in the source paper rather than asserted results and are not formalized as theorems.

## Namespace & Module Map

All declarations sit strictly inside `namespace Papers.arxiv_2610_15869`. The entrypoint `Papers/arxiv_2610_15869.lean` re-exports the following eight modules:

| Module | Source sections / items | Main formal content |
|:--- |:--- |:--- |
| [`SemiprimeDefs.lean`](Papers/arxiv_2610_15869/SemiprimeDefs.lean) | Definition 1.1, Section 2, Lemma 2.1 | `IsPrimeModule`, `IsColonSemiprimeModule`, `IsColonSemiprime`, quotient/intersection/submodule/product/direct-sum permanence, coordinate characterizations on `Fin n → R` and `ι →₀ R` |
| [`SemiprimeDecomposition.lean`](Papers/arxiv_2610_15869/SemiprimeDecomposition.lean) | Proposition 2.2, Lemma 2.3, Lemma 2.4, Lemma 3.1, Theorem A | Dauns' radical-colon comparison, Dedekind-domain equivalence, $\mathbb{Z}$-module torsion criterion (`ZMod 6`, `ℤ × ZMod 2`, `¬ ZMod (p^k)`), prime components `primeComponent`, minimal-prime lemmas and $k[X]$ sharpness, key separation lemma, prime decomposition theorem (`isColonSemiprime_tfae`, `isLeast_primeRadical`) |
| [`SemiprimeExamples.lean`](Papers/arxiv_2610_15869/SemiprimeExamples.lean) | Example 3.2, Example 3.3 | Over $k[x, y]$: $R/(x) \oplus R/(y)$ prime decomposition (Example 3.2) and infinite-rank non-finitely-generated decomposition in $R^{(\mathbb{N})}$ (Example 3.3) |
| [`RealModules.lean`](Papers/arxiv_2610_15869/RealModules.lean) | Definition 1.2, Lemma 4.1, Lemma 4.2, Proposition 4.3, Theorem B | `IsRealModule`, `IsRealSubmodule`, `IsRealPrimeSubmodule`, `IsSemirealModule`, `realRadical`, permanence lemmas, formal reality of $\mathrm{Frac}(R/\mathfrak{p})$ and realness of `primeComponent` for real primes $\mathfrak{p}$, colon-ideal characterization, and Theorem B (`isRealSubmodule_tfae`, `isLeast_realRadical`, semireal & maximal proper real consequences) |
| [`RealExamples.lean`](Papers/arxiv_2610_15869/RealExamples.lean) | Example 4.4, Example 4.5, Example 4.6 | Formal reality of $R[x_0, \dots, x_{d-1}]$; Example 4.4 (Dauns-semiprime but not colon-semiprime or real over $\mathbb{R}[x, y]$); Example 4.5 ($\mathbb{Z}/p\mathbb{Z}$, $\mathbb{R}[x, y]/(x^2 + y^2 + 1)$, projective modules over formally real rings, torsion-free abelian groups); Example 4.6 ($\bigoplus_{a \in \mathbb{R}} \mathbb{R}[x, y]/(x - a)$) |
| [`CoordinateComparison.lean`](Papers/arxiv_2610_15869/CoordinateComparison.lean) | Lemma 5.1, Theorem C, free presentations | Tensor-square kernel `ker_tensorSquare_mkQ`, flatness embeddings, coordinate condition `(C)` (`IsCoordinateReal`), Theorem C (`isRealSubmodule_fin_pi_tfae`), and arbitrary presentation corollary (`IsCoordinateRealFinsupp`) |
| [`NoncommutativeSemiprime.lean`](Papers/arxiv_2610_15869/NoncommutativeSemiprime.lean) | Remark 6.1 | Two-sided residual `twoSidedColon`, `IsTwoSidedSemiprimeModule`, `IsTwoSidedSemiprime`, comparisons with `IsTwoSidedPrime` (Dauns/Koh) and `IsDaunsSemiprime` (Dauns/Saraç), commutative bridges, and $M_2(k)$ witness (`not_elementwise_colon_semiprime_bot_matrix_two`) |
| [`StarRealModules.lean`](Papers/arxiv_2610_15869/StarRealModules.lean) | Remark 6.2 | Conjugate right module `ConjugateModule`, balanced tensor `M* ⊗_R M`, `IsStarRealModule`, `IsStarRealSubmodule`, trivial-star commutative bridge, $(R/I)^* \otimes_R (R/I) \simeq_+ R/(I+I^*)$, CHKMN left-ideal criterion, $M_2(\mathbb{Q})$ witness `firstColIdeal`, and `IsStarRealModule.isTwoSidedSemiprimeModule` |

## Upstream Infrastructure Reused

- `Mathlib`: `Submodule`, `Ideal`, `PrimeSpectrum`, `Ideal.minimalPrimes`, `Localization.AtPrime`, `IsDedekindDomain`, `LocalizedModule`, `TensorProduct`, `MvPolynomial`, `Module.Projective`, `IsFormallyReal`, `Matrix`.
- `TauCeti`: `TauCeti.BalancedTensorProduct` (`TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic`).
- `PaperLib`: `Submodule.IsPrime`, `Submodule.IsSemiprime`, `Submodule.isPrime_bot_of_isTorsionFree`, `Submodule.isPrime_bot_quotient_iff` (`PaperLib.RingTheory.Submodule.Prime`), `Submodule.primeRadical` (`PaperLib.RingTheory.Submodule.Multiplication`), `Ideal.IsReal` (`PaperLib.Algebra.Order.QuadraticModule.RealRadical`), `Polynomial.instIsFormallyReal`, `RingEquiv.isFormallyReal_iff` (`PaperLib.Algebra.Ring.FormallyRealSign`), and `RealSpectrum.isFormallyReal_iff_isReal_bot` (`PaperLib.RingTheory.PrimeSpectrum.RealSpectrum.Basic`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2610_15869
lake exe axioms --module Papers.arxiv_2610_15869
```
