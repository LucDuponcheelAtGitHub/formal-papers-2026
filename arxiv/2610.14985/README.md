# Formalization of `arXiv:2610.14985`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Hilbert functions over the exterior algebra and f-vectors in higher rank II: Generalizing Linusson's count to sumsets of f-vectors*
- **Author(s)**: Jan Snellman
- **Copyright**: Copyright © 2026 Jan Snellman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.14985 (`arXiv:2610.14985v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, unconditional Lean 4 formalization of every compiled definition, lemma, proposition, theorem, corollary, and worked delimiting example in Jan Snellman's paper *Hilbert functions over the exterior algebra and $f$-vectors in higher rank II: Generalizing Linusson's count to sumsets of f-vectors* (`arXiv:2610.14985v1`).

All results — including Linusson's recursion (Theorem 3.2), polynomiality and leading-coefficient asymptotics (Theorem 3.3 and Proposition 2.8), Kruskal–Katona compression, the exterior-algebra lexicographic submodule bijection, transfer-matrix factorizations, zero-gap polynomial degrees and mixed-radix digit characterization, Perron–Frobenius spectral growth and asymptotics, and two-parameter polynomiality and decoupling in $p$ — are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

The numerical figure (`img/perron-vs-delta-n5.pdf`) illustrates the exact $n = 5$ Perron-root threshold behavior proved in `PerronGrowth.lean` (`prop-perron-threshold`); all theoretical statements, small worked examples, and counterexamples are formalized, along with the general theorems and representative cases underlying the empirical verification tables (`sec-verification`, `tab-delta0-polys`, `ex-poly-p-tables`).

## Module Structure

All declarations live strictly in `namespace Papers.arxiv_2610_14985` and are exported through `Papers/arxiv_2610_14985.lean`.

| Module | Contents & Paper Correspondence |
|---|---|
| `Basic.lean` | Order ideals (`LowerSet (Finset (Fin p))` via `PaperLib.RingTheory.StanleyReisner.FVector`), $f$-vectors (`fVec`), shifts (`shift`), sumsets (`FFSetGen`, `FFSet`, `FFProperGen`, `FFProper`), statistics (`indegStat`, `topStat`), Alexander dual (`dualOrderIdeal`, `dualBoxMap`), Linusson's counts (`linussonF`, `linussonE`), joint distributions (`jointDistGen`, `jointDist`), and chained tuples (`IsChainedGen`, `CTSetGen`, `CTSet`, `CTProperGen`, `CTProper`). Covers `def-fn`, `def-linusson`, `def-stats`, `def-A`, `def-alexander`, `def-chained`, `def-twoparam`. |
| `DualityInverse.lean` | Gap-only dependence (`rem-shift-only-gaps`), Alexander duality on $f$-vectors (`lem-alexander`), joint distribution as differences of $E^p$ (`lem-joint`), persymmetry of $A_n$ (`cor-persymmetry`), $|S_n| = F^n(n - 2)$ (`prop-fnn2`, `rem-fnn2-sharp`, `obs-fnn2`), structural entries of $A_n$ (`lem-A-structure`), gap-reversal involution on chained tuples (`rem-gap-reversal`), and the explicit water-filling inverse $\Phi_{\boldsymbol{d}}$ (`lem-explicit-inverse`). |
| `KruskalShadow.lean` | Colexicographic initial segments (`colexInitSeg` via `PaperLib.Combinatorics.SetFamily.Cascade`), compressed order ideals (`IsCompressed`, `compressedIdeal`), Kruskal–Katona shadow operator (`kkShadow`), characterization of $\mathcal{F}_n$ (`mem_FSet_iff_kkShadow`), and greedy filling bounds. |
| `Linusson.lean` | Unconditional proof of Linusson's Theorem 3.2 (`linussonE_rec_lt`, `linussonF_rec_lt`, `linussonF_self_eq_one_add`, `linussonE_self_of_lt`, `linussonE_self_self`) and Theorem 3.3 / Proposition 2.8 (`linussonEPoly`, `linussonFPoly`, `properCardPoly` with exact evaluations, degrees, and leading-coefficient recursions). |
| `ExteriorModules.lean` | Exterior algebra $\bigwedge V$, monomial ideals and graded/monomial submodules (`def-setup`, via `TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading` and `PaperLib.LinearAlgebra.ExteriorAlgebra.{MonomialIdeal,InitialSubmodule}`), initial-degree/top-degree dictionary (`lem-dictionary`), lexicographic ideals and submodules (`IsLexSubmoduleDef26`, `IsLexSubmoduleDef27`), existence and uniqueness of lex representatives, the chaining bijection (`thm-chaining`), and properness preservation (`lem-lexproper`, `lexSubmodule_proper_of_mem_FFProperGen`). |
| `TransferMatrix.lean` | Joint-distribution matrices $A_n^{(p)}$ and $A'^{(p)}_n$, initial vectors $\boldsymbol{u}_n^{(p)}$ and $\boldsymbol{u}'^{(p)}_n$, transfer matrices $T_n^{(p)}(\delta)$ and $T'^{(p)}_n(\delta)$, principal-block reduction on $\tau \in \{1, \dots, n\}$, exact support characterization (`lem-transfer-support`), and the $(B_n, P_n)$ normal form (`prop-normalform`, `rem-normalform`). |
| `CountingTheorems.lean` | Main transfer-matrix counting theorems (`thm-main`, `thm-proper`, `eq:auto-20`, `eq:proper-p-product`), rank-1 specialization (`cor-r1`), gap-reversal symmetry (`rem-gap-reversal`), normal-form product identity (`eq:normalform-product`), sharpness at $n = 0$, and exact product thresholds (`prop-threshold`, `prop-proper-threshold`). |
| `ZeroGapPoly.lean` | Unipotence and nilpotence of $T_n(0)$ and the proper block (`prop-delta0`), exact degrees, constant terms, and leading coefficients of $|\mathrm{FF}(n; 0^r)|$ and $|\mathrm{FF}_{\mathrm{pr}}(n; 0^r)|$ as polynomials in $r$ (`thm-delta0-degrees`, `tab-delta0-polys`), and the mixed-radix digit characterization (`rem-delta0-structure`). |
| `PerronGrowth.lean` | Irreducibility and primitivity of $T_n(\delta)$ and the proper block for $\delta \ge 1$ (`lem-transfer-support`), block-triangular characteristic polynomials, Cayley–Hamilton and shortened `X ∣ charpoly` recurrences (`prop-recurrence`, `mex-recurrences`, `constGapCount_short_recurrence`), $r$-th root growth rates, zero-gap counterexample (`rem-recurrence-not-asymptotic`), exponential asymptotics $a_r = K \lambda^r + O(\varrho^r)$ for $\delta \ge 1$ (`prop-growth-constant`), and exact Perron-root thresholds (`prop-perron-threshold`). |
| `PolyAsymptotics.lean` | Polynomiality in $p$ (`thm-poly-p`), exact degrees, gap-monotonicity, positivity of leading coefficients, $n = 2$ zero-gap formula (`rem-proper-p`, `FFProperPoly_two_zeroShift`), and asymptotic decoupling in $p$ for both improper (`thm-asymptotics-p`) and proper (`thm-asymptotics-p-proper`) sumsets. |
| `Examples.lean` | Verified concrete examples and delimiting counterexamples: `ex-A`, `ex-uT`, `ex-factors` ($T_3(1)T_3(2) \ne T_3(2)T_3(1)$, count $607$), `rem-gap-reversal` ($96, 111, 96$), `rem-proper-not-reversible` ($45 \ne 51$), `rem-reversal-only-at-p-n` ($6696 \ne 6592$), `ex-water-filling`, `rem-sorted` ($(1, 2) \notin \mathrm{FF}(1; 0, 0)$), `mex-recurrences` ($n = 2, 3$ at $\delta = 1$), `rem-asymptotics-zero-gaps` ($1 \ne 1/6$), and `rem-proper-sequences`. |

## Formalization Notes

None.

## Related formalizations

- **exterior-convex (Lean 4 formalization by Jan Snellman)** ([https://gitlab.liu.se/jansn19/exterior-convex](https://gitlab.liu.se/jansn19/exterior-convex)) — Author's original Lean 4/Mathlib formalization (in lean/, also included in the arXiv ancillary directory) accompanying arXiv:2610.14985 (report LiTH-MAT-R 2026:06, 2026); this Lean 4 package is an independent AI-generated formalization from the paper.
- **exterior-convex (Zenodo v1 archive of Lean 4/Mathlib formalization by Jan Snellman)** ([https://zenodo.org/records/24288405](https://zenodo.org/records/24288405)) — Author's archived Lean 4/Mathlib formalization snapshot (doi:10.5281/zenodo.24288405, concept doi:10.5281/zenodo.24288404) accompanying arXiv:2610.14985 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
