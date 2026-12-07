# Marshall Quotients of the Rings $\mathbb Z/n\mathbb Z$ (`arXiv:2608.22435`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **Lucas Colucci, Mathuzalem Ferreira de Lima, and Kaique Matias de Andrade Roberto, *Marshall Quotients of the Rings $\mathbb Z/n\mathbb Z$*** (`arXiv:2608.22435`).

## Formalization Notes

Source: Lucas Colucci, Mathuzalem Ferreira de Lima, and Kaique Matias de Andrade Roberto, *Marshall Quotients of the Rings $\mathbb Z/n\mathbb Z$*, `arXiv:2608.22435` (`new-version.tex`, dated `2026-08-23`).

None.

## Source & Attribution

- **Title**: *Marshall Quotients of the Rings $\mathbb Z/n\mathbb Z$*
- **Authors**: Lucas Colucci, Mathuzalem Ferreira de Lima, and Kaique Matias de Andrade Roberto
- **Source**: [https://arxiv.org/abs/2608.22435](https://arxiv.org/abs/2608.22435) (`arXiv:2608.22435v1`, dated `2026-08-23`)
- **Copyright**: Copyright © 2026 Lucas Colucci, Mathuzalem Ferreira de Lima, and Kaique Matias de Andrade Roberto (retained under the Creative Commons license below).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of `CC BY 4.0`, the original work is provided "as-is" and "as-available", without warranties of any kind.
- **Modifications & Adaptation**: These Lean 4 modules (`Papers/arxiv_2608_22435.lean` and `Papers/arxiv_2608_22435/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from `new-version.tex` (formalization code licensed under Apache-2.0).
- **Non-Endorsement**: Nothing in this formalization or documentation implies endorsement, approval, or sponsorship by the original authors or licensors.

## Scope

- **Scope**: Formalizes all formalizable definitions, examples, lemmas, propositions, theorems, and corollaries of **Sections 2–5** of `new-version.tex` (covering all summary results `(i)–(v)` in Section 1 and Section 6).
- **Modeling Notes**:
  - The reusable algebraic foundations from Section 2 (Marshall's `M1`–`M4` multigroup axioms, commutative `Multiring`s, `Submultiring`s, Cartesian products, general submonoid `MarshallQuotient`s, hyperbolicity, real reducedness, formal reality, and canonical examples `KrasnerTwo` and `SignHyperfield`) are housed in `PaperLib.Algebra.Hyperstructure.{Multiring,MarshallQuotient}` and imported directly.
  - For `n ≥ 1` (`[NeZero n]`), `Papers.arxiv_2608_22435.MarshallQuotient n` is defined directly as the Marshall quotient of `DiscreteHyper (ZMod n)` modulo `Papers.arxiv_2608_22435.sqUnitsSubmonoid n`, proved to coincide with `(ZMod n)^2 ∩ nonZeroDivisors (ZMod n)` (`Papers.arxiv_2608_22435.sq_inter_nonZeroDivisors_eq_sqUnits`) and to form a commutative Krasner hyperring (`Papers.arxiv_2608_22435.MarshallQuotient.instCommKrasnerHyperring`).
  - Induced hyperfields on `U(n) = M(n)ˣ ∪ {[0]}` (`IsInducedHyperfield` / `isHyperfieldSubmultiring_unitPart_iff`) require `U(n)` to be closed under hyperaddition as a `Submultiring` of `M(n)` carrying a `KrasnerHyperfield` structure extending the induced operations.

## Modules

| Module | Coverage |
|:--- |:--- |
| [`Papers/arxiv_2608_22435.lean`](Papers/arxiv_2608_22435/) | Umbrella module re-exporting all six submodules |
| [`Basic.lean`](Papers/arxiv_2608_22435/Basic.lean) | Section 3 & Section 5.4: `Sₙ`, `A² ∩ nzd(A) = Sₙ`, `M(n)`, congruence & hyperaddition model (`lem:basic-description`), GCD invariance (`cor:gcd-invariant`), CRT decompositions (`prop:crt-Mn`), unit characterization (`lem:units-Mn`), and `U(n)` |
| [`SmallExamples.lean`](Papers/arxiv_2608_22435/SmallExamples.lean) | Section 2 & Section 4: `DiscreteHyper`, `KrasnerTwo`, `SignHyperfield` (`ex:basic-examples`) and full finite calculations for `M(9)` (`ex:M9`) and `M(21)` (`ex:M21`) |
| [`PrimePower.lean`](Papers/arxiv_2608_22435/PrimePower.lean) | Section 3 & Section 5.1: odd prime powers (`prop:odd-prime-powers`), odd primes (`prop:prime-case`), and triviality characterization `n ∣ 24` (`lem:square-subgroup-trivial`) |
| [`Hyperbolic.lean`](Papers/arxiv_2608_22435/Hyperbolic.lean) | Section 5.2: hyperbolicity for primes `p ≥ 7` (`lem:prime-hyp`), prime powers (`lem:prime-power-hyp`), and `gcd(n, 30) = 1` (`teo:hyperbolic`) |
| [`Reality.lean`](Papers/arxiv_2608_22435/Reality.lean) | Sections 5.3–5.4: local two-squares obstruction (`lem:two-squares-local`), failure of real reducedness (`teo:not-real-reduced`) and formal reality (`teo:not-formally-real`), submultiring/hyperfield characterizations of `U(n)` (`teo:unit-submultiring`, `cor:unit-hyperfield`), and failure of real reducedness on `U(n)` (`cor:unit-not-real-reduced`) |
| [`Classification.lean`](Papers/arxiv_2608_22435/Classification.lean) | Sections 5.1 & 5.4: arithmetically elementary quotients (`defn:arith-elementary`, `teo:arith-elementary`), hyperbolic unit-part hyperfields (`cor:unit-hyp`), and non-degenerate witnesses at `n = 7, 9, 24` |

## Paper-to-Lean Correspondence

All paper-specific declarations below live inside `namespace Papers.arxiv_2608_22435`.

| Paper Item (`new-version.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Def. 2.1 (`\label{defn:multimonoid}`: commutative multigroup / multimonoid) | `Hyperop.IsCommMultimonoid`, `Hyperop.IsCommMultigroup`, `AddCanonicalHypergroup.ofCommMultigroup`, `AddCanonicalHypergroup.isCommMultigroup_iff` |
| Def. 2.2 (`\label{defn:multiring}`: multiring, hyperring, multifield) | `Multiring`, `CommKrasnerHyperring`, `KrasnerHyperfield`, `Multiring.toCommKrasnerHyperring`, `Multiring.toKrasnerHyperfield` |
| Ex. 2.3 (`\label{ex:basic-examples}`: rings, `K`, `Q₂`) | `MarshallQuotient.basicExamples_discrete_multiring`, `MarshallQuotient.basicExamples_krasnerTwo`, `MarshallQuotient.basicExamples_signHyperfield` |
| Def. 2.4 (`\label{defn:strangeloc}`: Marshall quotient `A /_m S`) | `marshallRel`, `_root_.MarshallQuotient`, `_root_.MarshallQuotient.mk`, `_root_.MarshallQuotient.instMultiring`, `_root_.MarshallQuotient.mem_hadd_mk_iff` |
| Def. 2.6 (`\label{defn:hyperbolic}`: hyperbolic multiring) | `Multiring.IsHyperbolic`, `Multiring.isHyperbolic_iff` |
| Def. 2.7 (`\label{defn:mfrealreduced}`: real reduced hyperfield) | `KrasnerHyperfield.IsRealReduced`, `KrasnerHyperfield.isRealReduced_iff` |
| Def. 2.8 (`\label{defn:mrrealreduced}`: real reduced multiring) | `Multiring.IsRealReduced`, `KrasnerHyperfield.isRealReduced_iff_multiring` |
| Def. 2.9 (`\label{defn:formally-real}`: formally real multiring) | `Multiring.IsFormallyReal`, `Multiring.isFormallyReal_iff`, `Multiring.isFormallyReal_iff_fin` |
| Def. 3.1 (`\label{defn:Mn}`: `Sₙ`, `A² ∩ nzd(A) = Sₙ`, `M(n)`) | `sqUnitsSubgroup`, `mem_nonZeroDivisors_iff_isUnit`, `sq_inter_nonZeroDivisors_eq_sqUnits`, `MarshallQuotient`, `MarshallQuotient.mk` |
| Lem. 3.2 (`\label{lem:basic-description}`: congruence & hyperaddition) | `MarshallQuotient.mk_eq_mk_iff`, `MarshallQuotient.mem_hadd_mk_iff` |
| Cor. 3.3 (`\label{cor:gcd-invariant}`: `gcd(a, n)` invariant) | `MarshallQuotient.gcd_val_eq_of_mk_eq`, `MarshallQuotient.int_gcd_eq_of_mk_eq` |
| Prop. 3.4 (`\label{prop:crt-Mn}`: Chinese remainder decomposition) | `MarshallQuotient.crtProdEquiv`, `MarshallQuotient.crtPiEquiv` |
| Prop. 3.5 (`\label{prop:odd-prime-powers}`: odd prime powers) | `MarshallQuotient.oddPrimePow_exists_nonSquare`, `MarshallQuotient.oddPrimePowRep_bijective`, `MarshallQuotient.oddPrimePow_eq_set`, `MarshallQuotient.oddPrimePow_card` |
| Lem. 3.6 (`\label{lem:square-subgroup-trivial}`: trivial quotient iff `n ∣ 24`) | `MarshallQuotient.tfae_trivial_quotient`, `MarshallQuotient.discreteEquivOfDvd24`, `MarshallQuotient.exists_discreteEquiv_iff_dvd_24` |
| Ex. 4.1 (`\label{ex:M9}`: `M(9)` and `U(9)`) | `MarshallQuotient.sqUnits_nine`, `univ_nine`, `card_nine`, `preimage_mk_zero_nine`–`preimage_mk_six_nine`, `units_nine`, `unitPart_nine`, `mk_three_mem_hadd_one_two_nine`, `not_isSubmultiring_unitPart_nine` |
| Ex. 4.2 (`\label{ex:M21}`: `M(21)` and `U(21)`) | `MarshallQuotient.sqUnits_twentyOne`, `univ_twentyOne`, `card_twentyOne`, `preimage_mk_zero_twentyOne`–`preimage_mk_fourteen_twentyOne`, `units_twentyOne`, `unitPart_twentyOne`, `mk_three_mem_hadd_one_two_twentyOne`, `not_isSubmultiring_unitPart_twentyOne` |
| Def. 5.1 (`\label{defn:arith-elementary}`: arithmetically elementary) | `MarshallQuotient.IsArithElementary` |
| Prop. 5.2 (`\label{prop:prime-case}`: `M(p) = {0, 1, s}`) | `MarshallQuotient.oddPrime_eq_triple`, `MarshallQuotient.oddPrime_card` |
| Thm. 5.3 (`\label{teo:arith-elementary}`: elementary iff `n ∣ 24 ∨ Prime n`) | `MarshallQuotient.isArithElementary_iff_dvd_24_or_prime` |
| Lem. 5.5 (`\label{lem:prime-hyp}`: `M(p)` hyperbolic iff `p ≥ 7`) | `MarshallQuotient.isHyperbolic_prime_iff` |
| Lem. 5.6 (`\label{lem:prime-power-hyp}`: `M(p ^ α)` hyperbolic for `p ≥ 7`) | `MarshallQuotient.isHyperbolic_prime_pow` |
| Thm. 5.7 (`\label{teo:hyperbolic}`: `M(n)` hyperbolic iff `gcd(n, 30) = 1`) | `MarshallQuotient.isHyperbolic_iff`, `MarshallQuotient.isHyperbolic_iff_not_dvd` |
| Lem. 5.8 (`\label{lem:two-squares-local}`: `u² + v²` nonsquare mod `p`) | `exists_sq_add_sq_not_nonzero_sq`, `exists_sq_add_sq_eq_zero_or_not_isSquare` |
| Thm. 5.9 (`\label{teo:not-real-reduced}`: no `M(n)` is real reduced) | `MarshallQuotient.not_isRealReduced` |
| Thm. 5.10 (`\label{teo:not-formally-real}`: no `M(n)` with `n ≥ 2` is formally real) | `MarshallQuotient.not_isFormallyReal` |
| Lem. 5.11 (`\label{lem:units-Mn}`: units of `M(n)`) | `MarshallQuotient.isUnit_mk_iff` |
| Thm. 5.12 (`\label{teo:unit-submultiring}`: `U(n)` submultiring iff `n = 1 ∨ Prime n`) | `MarshallQuotient.isSubmultiring_unitPart_iff` |
| Cor. 5.13 (`\label{cor:unit-hyperfield}`: `U(n)` hyperfield iff `Prime n`) | `MarshallQuotient.isInducedHyperfield_unitPart_iff`, `MarshallQuotient.isHyperfieldSubmultiring_unitPart_iff` |
| Cor. 5.14 (`\label{cor:unit-hyp}`: `U(n)` hyperbolic hyperfield iff `Prime n ∧ 7 ≤ n`) | `MarshallQuotient.isHyperbolic_unitPart_of_prime_iff`, `MarshallQuotient.isInducedHyperfield_and_isHyperbolic_unitPart_iff`, `MarshallQuotient.isHyperfield_and_isHyperbolic_unitPart_iff` |
| Cor. 5.15 (`\label{cor:unit-not-real-reduced}`: `U(n)` never real reduced hyperfield) | `MarshallQuotient.not_isRealReduced_unitPart`, `MarshallQuotient.not_isInducedRealReducedHyperfield_unitPart` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2608_22435'
```
