# $m$-Bell and $m$-Stirling Numbers (`arXiv:2608.12011v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *$m$-Bell and $m$-Stirling numbers: Iterated binomial transforms, hyper-Bessel functions, and moments of the Conway--Maxwell--Poisson distribution*
- **Author(s)**: Vencislav Popov
- **Copyright**: Copyright © 2026 Vencislav Popov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12011 (`arXiv:2608.12011`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization (proved unconditionally under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) of the mathematical results in Vencislav Popov's preprint (`arXiv:2608.12011v1`, dated 2026-08-12). All declarations specific to this formalization live inside `namespace Papers.arxiv_2608_12011` and are exported through [Papers/arxiv_2608_12011.lean](Papers/arxiv_2608_12011/).

The formalization covers all definitions, theorems, propositions, lemmas, corollaries, tables, and diagram identities across Sections 1–9 and Appendices A–D:

- **Generalized $m$-Bell sequences & e.g.f.s**: $m$-binomial-shift invariance ($\mathrm{BINOM}^m a = \mathrm{L}^m a$), primitive basis sequences $B^{(m,r)}$ and composite sequence $B^{(m)}$, formal and real-analytic exponential generating functions solving $y^{(m)}(x) = e^{mx} y(x)$, recovery of classical Bell numbers at $m = 1$, and numerical tables for $m \le 4$.
- **Generalized $m$-Stirling numbers of the second kind**: two-term recurrence with weights $m\lfloor k/m \rfloor$, upper-triangular and identity-block properties, the elementary $m$-fold shift identity, identification of residue-class row sums with $B^{(m,r)}$ and full row sums with $B^{(m)}$, column ordinary generating functions, closed formulas for low columns and the subdiagonal, and distant/standard hockey-stick identities (including the `k = 0` boundary via `mStirlingSecondZ`).
- **Dual triangles, factorials, & symmetric functions**: unsigned/signed $m$-Stirling numbers of the first kind, $m$-falling and $m$-rising factorials, $m$-Lah numbers, matrix orthogonality, all 12 polynomial-basis conversion arrows and composition identities among monomials, classical Pochhammer bases, and Bessel factorials, specializations of `esymm`/`hsymm`, and doubled-staircase file placements.
- **Carrier systems, hyper-Bessel functions, & Dobiński formulas**: Euler operator $(xD)^n = \sum_k \genfrac{\{}{\}}{0pt}{}{n}{k} x^k D^k$, logarithmic pullback to $(tD_t)^m f = t^m f$, cyclic first-order carrier systems, Delerue's hyper-Bessel functions $C^{(m)}_r$ and ${}_0F_{m-1}$ bridge, linear ODE uniqueness and basis dimension, explicit $I_0/K_0$ formulas for $2$-Bell e.g.f.s (`A007472`, `A351143`, `A351028`), Bessel--Touchard polynomials, and generalized Dobiński series.
- **Explicit & unified limit formulas ($m = 2$)**: rational and power-series partial-fraction decompositions of $P_k(x)$ and $A_k(x)$, the finite partial-fraction formula with harmonic-number corrections for $n, k \ge 2$, and the Gamma/digamma limit representation valid for all $n, k \ge 0$.
- **Combinatorial models**: the $m$-compartment sequential urn model modulo urn and within-urn compartment symmetries, canonical first-use constrained finite partitions, succession-rule generating trees (verified explicitly up to level 5 for $m = 2$), restricted permutation insertion histories and cycle-deletion characterizations, and odd-order permutation row sums (`A000246`) including the $n = 4$ non-coincidence and $n = 5$ cycle-count breakdown.
- **Conway--Maxwell--Poisson moments**: canonical CMP probability measure on $\mathbb{N}$ matching `poissonMeasure` at $\nu = 1$, powered factorial moments, $m$-falling moments as carrier ratios $y^n C^{(m)}_{n \bmod m}(y) / C^{(m)}_0(y)$, raw moments via carrier-Touchard sums, and primitive $m$-Bell / Dobiński moment formulas at unit rate.

Expository subsections (Section 9.1 on related Stirling generalizations and Section 9.3 listing open problems) contain no formal claims; the summary comparison table in Appendix D mirrors the definitions and theorems proved in the modules below.

## Module Structure & Source Map

| Module | Paper Sections | Key Formalized Contents |
|:--- |:--- |:--- |
| [MBell.lean](Papers/arxiv_2608_12011/MBell.lean) | Sections 1–3, 7.1 | `binomTransform`, `leftShift`, `IsMBellSeq`, `mBellPrim`, `mBell`, `egfSeries`, `egfFun`, formal/analytic ODE equivalence (`prop:mbell-egf`), $m \le 4$ tables (`tab-mbell-numbers`). |
| [MStirling.lean](Papers/arxiv_2608_12011/MStirling.lean) | Sections 4, 7.1; Appendix B | `mStirlingSecond`, `mStirlingSecondZ`, `mStirlingSecond_shift`, residue-class and full row sums (`cor-mbell-rowsums`), `mStirlingSecondZ_add_eq` (`lemma-dist-hockey`), hockey-stick identities, `columnOgfSeries`, low columns & subdiagonal (`eq-column-ogf`, `tab-bessel-stirling2`, `tab-3stirling`). |
| [DualsAndFactorials.lean](Papers/arxiv_2608_12011/DualsAndFactorials.lean) | Sections 6.1–6.2, 6.4–6.5, 7.4 | `mStirlingFirst`, `mSignedStirlingFirst`, `mRisingFactorial`, `mFallingFactorial`, `mLah`, orthogonality, all 12 arrows of `fig:commutative-diagram`, `esymm`/`hsymm` identities, `FilePlacement`, `thm-general-duals` (i)–(v). |
| [HyperBessel.lean](Papers/arxiv_2608_12011/HyperBessel.lean) | Sections 3.1, 4.1, 7.2 | `eulerDerivOp`, `formalEulerDerivOp`, Stirling identity (`eq-xd-operator-identity`), log pullback (`prop-general-ode`), `IsCarrierSystemOn`, `IsFormalCarrierSystem`, Wronskian (`eq-bessel-wronskian-general`), `hyperBessel`, `hyperBesselPS`, ${}_0F_{m-1}$ bridge (`prop-hyper-bessel`). |
| [CarrierSystems.lean](Papers/arxiv_2608_12011/CarrierSystems.lean) | Sections 3, 4.1, 7.2–7.3 | `carrierTouchard`, `formalCarrierTouchard`, carrier expansions (`thm-carrier-expansion`, `thm-general-carrier-expansion`), ODE uniqueness & basis (`thm-m2-egf`), `mTouchardPoly`, `besselTouchardPoly` (`thm-bb-polynomials`, `cor-2bell-rowsums`), `besselDobinskiSum`, `generalDobinskiSum` (`thm-bessel-dobiski`, `thm-besselk-dobinski`, `thm-general-dobinski`). |
| [ExplicitFormula.lean](Papers/arxiv_2608_12011/ExplicitFormula.lean) | Section 4.1; Appendix A | `dCoeff`, `cCoeff`, `explicitFormulaEval`, `colOgfCore`, `colOgfEval`, rational & power-series partial fractions, finite formula (`thm-bs-formula`), `psiK`, `limitIntegrand`, `limitTerm`, unified Gamma/digamma limit formula (`eq-limit-claim`). |
| [CombinatorialModels.lean](Papers/arxiv_2608_12011/CombinatorialModels.lean) | Sections 5, 7.4; Appendix C | `ValidUrnPlacement`, `UrnArrangement`, `ConstrainedFinpartition`, urn enumerations (`thm-urn-model`, `thm-general-urn`, `tab-bs-enumeration`), `GenTree` & `canonicalGenTree` (`fig:generating-tree`, `def-succession-general`). |
| [ConwayMaxwellPoissonMoments.lean](Papers/arxiv_2608_12011/ConwayMaxwellPoissonMoments.lean) | Section 8 | `cmpZ`, `cmpSummable`, `cmpMeasure`, Poisson specialization, powered factorial moments (`lem-cmp-factorial`), $m$-falling moments (`thm-cmp-falling`), raw moments (`thm-cmp-moments`), unit-rate primitive $m$-Bell moments (`cor-cmp-mbell`). |
| [RestrictedPermutations.lean](Papers/arxiv_2608_12011/RestrictedPermutations.lean) | Sections 6.3, 7.4 | `numCycles`, `embedLast`, `deleteMax`, `insertMax`, `restrictPerm`, `InsertionHistory`, `IsRestrictedPerm`, `IsParityAdmissiblePerm`, restricted-insertion bijections and enumerations (`thm-insertion-model`, `thm-general-duals` (vi)). |
| [OddOrderPermutations.lean](Papers/arxiv_2608_12011/OddOrderPermutations.lean) | Sections 6.4, 9.2 | Odd-order cycle/orbit characterization, recurrence & product formula, row-sum identity for `A000246` (`prop-a000246`), formal e.g.f. derivation, $n = 4$ set separation, and $n = 5$ cycle-count breakdown. |

## Verification

Build the full paper formalization with:

```bash
lake build
```

All declarations depend only on Lean's standard axioms (`propext`, `Classical.choice`, and `Quot.sound`). See `## Formalization Notes` for source discrepancies (`None.`).
