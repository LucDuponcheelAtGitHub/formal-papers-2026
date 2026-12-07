# Formalization of `arXiv:2609.38865`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of every compiled definition, lemma (Lemmas 2.1–2.9 and 3.1–3.7),
introductory bound, and Theorem 1.1 in Shi-Qiang Chen's preprint *On a problem of Nathanson related
to strongly minimal asymptotic bases of order $h$* (`arXiv:2609.38865`), verified entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms or
external megatheorems.

## Formalization Notes

Source inspected: Shi-Qiang Chen, *On a problem of Nathanson related to strongly minimal asymptotic
bases of order $h$*, `arXiv:2609.38865` (`Chen20260930.tex`).

None.

## Source & Attribution

- **Title**: *On a problem of Nathanson related to strongly minimal asymptotic bases of order $h$*
- **Author(s)**: Shi-Qiang Chen
- **Copyright**: Copyright © 2026 Shi-Qiang Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38865 (`arXiv:2609.38865v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: 100% of compiled mathematical results in `Chen20260930.tex`
  (Section 1 introductory bounds and Theorem 1.1, Section 2 Lemmas 2.1–2.9, Section 3 Lemmas
  3.1–3.7 and proof of Theorem 1.1) are formalized faithfully on canonical `Mathlib` and
  `PaperLib.NumberTheory.AsymptoticBasis.Basic` carriers (`Set.IsAsymptoticAddBasisOfOrder`,
  `Set.essentialSumset`, `Set.IsStronglyMinimalAsymptoticAddBasisOfOrder`, `Set.posRealCount`,
  `Finset`, `ZMod`, `Asymptotics.IsTheta`, `padicValNat`).
- **Formalization notes**: None; see `## Formalization Notes`.

## Main Results

| Paper Result | Lean Declaration (`Papers.arxiv_2609_38865`) | Module |
|:--- |:--- |:--- |
| Section 1 bounds ($A(x) \gg x^{1/h}$, $A(x) \ll x^{1/(h-1)}$) | `asymptoticBasis_countingFun_lower`, `stronglyMinimalBasis_countingFun_upper` | `Defs.lean` |
| Theorem 1.1 | `thm11`, `thm11_nathanson_problem`, `thm11_paperLib` | `MainTheorem.lean` |
| Lemma 2.1 | `lem21` | `Defs.lean` |
| Lemma 2.2 | `lem22` | `ModularSumsets.lean` |
| Lemma 2.3 | `lem23` | `ModularSumsets.lean` |
| Lemma 2.4 | `lem24` | `ModularSumsets.lean` |
| Lemma 2.5 | `lem25` | `IntervalPlacement.lean` |
| Lemma 2.6 | `lem26` | `IntervalPlacement.lean` |
| Lemma 2.7 | `lem27`, `lem27_two_singleton` | `ResidueAvoidance.lean` |
| Lemma 2.8 | `lem28_i`, `lem28_ii`, `lem28_iii` | `ResidueAvoidance.lean` |
| Lemma 2.9 | `lem29` | `IntervalPlacement.lean` |
| Lemma 3.1 | `lem31` | `BlockParameters.lean` |
| Lemma 3.2 | `lem32`, `lem32_int` | `BlockParameters.lean` |
| Lemma 3.3 | `lem33`, `lem33_orderTwo_subset_resRq` | `BlockParameters.lean` |
| Lemma 3.4 | `lem34` | `ExteriorSet.lean` |
| Lemma 3.5 | `lem35` | `WindowDecomposition.lean` |
| Lemma 3.6 | `lem36` | `OrderTwoStep.lean` |
| Lemma 3.7 | `lem37` | `StepConstruction.lean` |

## Module Structure

- `Papers/arxiv_2609_38865.lean`: Root export module importing all fourteen paper modules.
- `Papers/arxiv_2609_38865/Defs.lean`: Nonnegative counting function `countingFun`, strong
  minimality predicate `IsStronglyMinimalBasis` and equivalence with
  `Set.IsStronglyMinimalAsymptoticAddBasisOfOrder`, Section 1 counting bounds, discrete intervals
  `intInterval`, prime-growth / residue-isolation predicates, and Lemma 2.1.
- `Papers/arxiv_2609_38865/ModularSumsets.lean`: Modular shift covering, Chinese remainder lifts,
  and small residue sumset coverings modulo primes (Lemmas 2.2, 2.3, and 2.4).
- `Papers/arxiv_2609_38865/IntervalPlacement.lean`: Base-$M$ digit-block interval placement,
  sum-of-intervals interior margins, and periodic block coverage (Lemmas 2.5, 2.6, and 2.9).
- `Papers/arxiv_2609_38865/ResidueAvoidance.lean`: Residue-avoiding Chinese remainder lifts and
  sumset interval coverings with prefix-residue avoidance (Lemmas 2.7 and 2.8).
- `Papers/arxiv_2609_38865/BlockParameters.lean`: Combinatorial block weights, real and discrete
  block intervals, fixed parameter hierarchy `FixedParamBounds`, and modulo-$q$ shift separation
  (Lemmas 3.1, 3.2, and 3.3).
- `Papers/arxiv_2609_38865/ExteriorSet.lean`: Exterior covering set $E(L)$ and mixed-sum exclusion
  on $K \cap (t + q_j\mathbb{Z})$ (Lemma 3.4).
- `Papers/arxiv_2609_38865/WindowDecomposition.lean`: Isolated interior subwindows
  $J_1 \subseteq J_0 \subseteq K$ and outer window cover $V + \sum_i U_i$ (Lemma 3.5).
- `Papers/arxiv_2609_38865/OffCongruenceStep.lean`: Off-congruence window cover
  $D_o + \sum_i H_{o,i}$ and upper-tail sifted padding $F_0$ for Lemma 3.7.
- `Papers/arxiv_2609_38865/HigherOrderStep.lean`: Higher-order ($h \ge 3$) interior congruence
  cover and essential representation set $\mathcal{P}_a$ for Lemma 3.7.
- `Papers/arxiv_2609_38865/OrderTwoSieve.lean`: Order-two ($h = 2$) sieve-pair construction,
  subinterval $K_d$ binary lifts, complement structure, and tail-collision bounds.
- `Papers/arxiv_2609_38865/OrderTwoStep.lean`: Order-two ($h = 2$) interior window covering and
  essential binary representations (Lemma 3.6).
- `Papers/arxiv_2609_38865/StepConstruction.lean`: Assembly of the complete single-stage inductive
  extension for all $h \ge 2$ (Lemma 3.7).
- `Papers/arxiv_2609_38865/StageSchedule.lean`: Geometric stage scales $L_s$, dyadic valuation
  target schedule $i(s) = 1 + v_2(s)$, and successive prime-isolation extension.
- `Papers/arxiv_2609_38865/MainTheorem.lean`: Coherent inductive tower construction, asymptotic
  basis coverage, two-sided growth $A(x) \asymp x^\theta$, and strong minimality (Theorem 1.1).
