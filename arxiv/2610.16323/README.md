# A Lean Formalisation of the Disproof of Ramaekers's Conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical definitions, lemmas, corollaries, and
theorems in Jeremy Tan's preprint *A Lean formalisation of the disproof of Ramaekers's conjecture*
(`arXiv:2610.16323v1`).

## Formalization Notes

All theorem, lemma, and corollary statements in `arXiv:2610.16323v1` hold as stated. One minor
typographical sign omission in a displayed intermediate inequality in Section 6 is recorded below.

### 1. Missing Absolute Value / Sign Flip on `(8 - u_k)` in the Section 6 Radical Bound

- **Source location**: `arXiv:2610.16323v1`, `main.tex`, Section 6, proof of
  Theorem `quality_ramaekersTuples_four_ge`, lines 676–678.
- **Note**: Along the evaluation sequence $u_k = (35(2 M + 1)^k + 3) / 2$, the displayed
  radical upper bound writes
  $$\mathrm{rad}(a_0 a_1 a_2 a_3) \le 105 \cdot u_k \cdot (8 - u_k) \cdot (u_k^2 + 20 u_k + 280) \cdot \mathrm{rad}(2 u_k - 3) \cdot a_3.$$
  Because $u_k \ge 19$ for every $k \ge 0$, we have $8 - u_k \le -11 < 0$ while $105 > 0$,
  $u_k > 0$, $u_k^2 + 20 u_k + 280 > 0$, $\mathrm{rad}(2 u_k - 3) > 0$, and $a_3 = Q(u_k) > 1$.
  Consequently, the literal right-hand side is strictly negative, whereas
  $\mathrm{rad}(a_0 a_1 a_2 a_3) \ge 1$ is strictly positive; bounding
  $\mathrm{rad}((8 - u_k)^5) = \mathrm{rad}(8 - u_k) \le |8 - u_k|$ requires the negated factor
  $u_k - 8$ rather than $8 - u_k$.
- **Lean counterexample**: `Papers.arxiv_2610_16323.Four.not_radical_prod_tup_evalSeq_zero_le_unflipped`
  (`Papers/arxiv_2610_16323/Main.lean`) verifies at $k = 0$ ($u_0 = 19$) on the paper's exact
  definitions `Four.tup` and `Four.evalSeq` that the unflipped inequality fails.
- **Amended bound**: `Papers.arxiv_2610_16323.Four.radical_prod_tup_evalSeq_le_poly` and
  `Papers.arxiv_2610_16323.Four.radical_prod_tup_evalSeq_le` (`Papers/arxiv_2610_16323/Four.lean`)
  prove the intended positive bound with factor `Four.evalSeq k - 8`, yielding Theorem
  `Papers.arxiv_2610_16323.quality_ramaekersTuples_four_ge` unchanged.

## Source & Attribution

- **Title**: A Lean formalisation of the disproof of Ramaekers's conjecture
- **Author**: Jeremy Tan
- **Copyright**: Copyright © 2026 Jeremy Tan (retained under the Creative Commons Attribution 4.0
  International license)
- **Source**: [https://arxiv.org/abs/2610.16323](https://arxiv.org/abs/2610.16323)
  (formalized version: `arXiv:2610.16323v1`, 12 October 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as
  set forth in Section 5 of the CC BY 4.0 legal code
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2610_16323/`,
  `Papers/arxiv_2610_16323.lean`, and the companion documentation `README.md` are an
  AI-generated formalization adapted from `arXiv:2610.16323v1`, translating and proving its
  mathematical statements in Lean 4 over `Mathlib`, `TauCeti`, and
  `PaperLib/NumberTheory/UnitEquation/NConjecture/`. No endorsement by, or affiliation with, the
  original author is implied.

## Mathematical Scope

Every mathematical definition, lemma, corollary, and theorem presented in `arXiv:2610.16323v1` is
proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s, zero custom axioms, and zero imported megatheorems:

- **Higher-arity $abc$ variants and Browkin–Brzeziński's lower bound**
  (`PaperLib/NumberTheory/UnitEquation/NConjecture/`):
  - Tuple maximum magnitude `DiophantineQuality.maxAbs`, single-tuple quality
    `DiophantineQuality.tupleQuality`, set quality `DiophantineQuality.quality` in `ℝ≥0∞`, cofinite
    and sequential `limsup` characterizations (`DiophantineQuality.quality_eq_limsup_cofinite`,
    `DiophantineQuality.quality_eq_limsup_atTop_of_equiv`), and the asymptotic polynomial-degree
    sequence bound (`DiophantineQuality.div_le_quality_of_seq_bound`).
  - Subsum condition `DiophantineQuality.SSC`, pairwise coprimality
    `DiophantineQuality.PairwiseCoprime`, $\{-1, 0, 1\}$-weighted subsum blocks
    `DiophantineQuality.IsSubsumBlock`, strong subsum condition `DiophantineQuality.StrongSSC`,
    subsum-block contraction `DiophantineQuality.tupReduce`
    (`DiophantineQuality.strongSSC_tupReduce`), and tail dominance criteria
    (`DiophantineQuality.IsSubsumBlock.of_sum_natAbs_lt`,
    `DiophantineQuality.IsSubsumBlock.pair_of_sum_natAbs_lt`).
  - Formulations of Browkin–Brzeziński's $n$-conjecture (`DiophantineQuality.NConjecture`),
    Browkin's strong $n$-conjecture (`DiophantineQuality.StrongNConjecture`), Ramaekers's
    conjecture (`DiophantineQuality.RamaekersConjecture`), and Hölzl–Kleine–Stephan's factor-free
    sets (`DiophantineQuality.factorFreeTuples`), together with Browkin–Brzeziński's unconditional
    lower bound `((2 * n - 5 : ℕ) : ENNReal) ≤ quality (nConjectureTuples n)` for $n \ge 3$
    (`DiophantineQuality.quality_nConjectureTuples_ge`) and the unconditional equivalences
    `NConjecture 3 ↔ TauCeti.AbcConjecture` and `RamaekersConjecture 3 ↔ TauCeti.AbcConjecture`.
- **Disproof of Ramaekers's conjecture for all $n \ge 4$** (`Papers/arxiv_2610_16323/`):
  - **Odd $n \ge 5$ (`OddCaseTuples.lean`, `OddCase.lean`)**: Hölzl, Kleine, and Stephan's
    Theorem 1.13, `(5 / 3 : ENNReal) ≤ quality (factorFreeTuples F n)` whenever $n \ge 5$ is odd
    and $F$ avoids $\{0, 1, 2, 5, 10\}$
    (`Papers.arxiv_2610_16323.quality_factorFreeTuples_ge_of_odd_of_disjoint`), via the identity
    $8 = (x - 1)^5 + 10(x^2 + 1)^2 - (x + 1)^5$ and Pell evaluation points solving
    $(y s_k)^2 + 1 = (y^2 + 1) t_k^2$.
  - **General $n \ge 6$ (`GeneralCaseTuples.lean`, `GeneralCaseCoprime.lean`,
    `GeneralCase.lean`)**: Hölzl, Kleine, and Stephan's Theorem 1.14,
    `(5 / 4 : ENNReal) ≤ quality (factorFreeTuples F n)` whenever $n \ge 6$ and $F$ avoids
    $\{0, 1, 2\}$ (`Papers.arxiv_2610_16323.quality_factorFreeTuples_ge`), via
    $(100 y - 2) y^5 = (x^2 + 10 y^3)^2 + (10 y - 1) x^4 + (x - y)^5 - (x + y)^5$ at
    $y = 33330 \prod_{f \in F \setminus \{0\}} f$ and $x = (y + 1)^{h!}$.
  - **Konyagin's warm-up for $n = 5$ (`KonyaginPrelude.lean`)**: direct proof of
    `(3 / 2 : ENNReal) ≤ quality (ramaekersTuples 5)`
    (`Papers.arxiv_2610_16323.quality_ramaekersTuples_five_ge_three_halves`, Theorem 2.1 of
    Hölzl, Kleine, and Stephan, 2025) via the cubic splitting $(x - 1)^3 + 6 x^2 - (x + 1)^3 = -2$
    along $x_k = 2 \cdot 36^{k+1}$.
  - **Arity $n = 4$ (`Four.lean`)**: disproof of `RamaekersConjecture 4` via the degree-$9$
    Davenport–Zannier-inspired polynomial 4-tuple evaluated along $u_k = (35 (2 M + 1)^k + 3) / 2$,
    proving `(9 / 8 : ENNReal) ≤ quality (ramaekersTuples 4)`
    (`Papers.arxiv_2610_16323.quality_ramaekersTuples_four_ge`).
  - **All arities synthesis (`Main.lean`)**: refutation `¬RamaekersConjecture n` and uniform lower
    bound `(9 / 8 : ENNReal) ≤ quality (ramaekersTuples n)` for all $n \ge 4$
    (`Papers.arxiv_2610_16323.not_ramaekersConjecture`,
    `Papers.arxiv_2610_16323.quality_ramaekersTuples_ge_nine_eighths`), vanishing for $n < 3$,
    and the complete classification `RamaekersConjecture n ↔ n = 3 ∧ TauCeti.AbcConjecture` for
    $n \ge 3$ (`Papers.arxiv_2610_16323.ramaekersConjecture_iff_of_three_le`).

Sections 1, 2, 5, and 7 (together with the expository tactic/style commentary in Section 6) are
narrative prose. As explicitly noted in Section 4.1 (line 507) of `arXiv:2610.16323v1`, Theorem 2.3
of Hölzl, Kleine, and Stephan (2025) is mentioned only in passing as unformalized in the author's
library and is not needed to disprove Ramaekers's conjecture.

## Module Structure

| Source Section (`arXiv:2610.16323v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §3 Common structures (quality & `limsup`) | `Papers/arxiv_2610_16323/Prerequisites/NumberTheory/UnitEquation/NConjecture/Quality.lean` | `DiophantineQuality.maxAbs`, `DiophantineQuality.tupleQuality`, `DiophantineQuality.quality`, `DiophantineQuality.quality_eq_limsup_cofinite`, `DiophantineQuality.div_le_quality_of_seq_bound` |
| §3.1 Tuple predicates & subsum blocks | `Papers/arxiv_2610_16323/Prerequisites/NumberTheory/UnitEquation/NConjecture/Subsum.lean` | `DiophantineQuality.SSC`, `DiophantineQuality.PairwiseCoprime`, `DiophantineQuality.IsSubsumBlock`, `DiophantineQuality.StrongSSC`, `DiophantineQuality.tupReduce`, `DiophantineQuality.strongSSC_tupReduce` |
| §3.1 Conjecture sets & $n = 3$ equivalence | `Papers/arxiv_2610_16323/Prerequisites/NumberTheory/UnitEquation/NConjecture/Conjectures.lean` | `DiophantineQuality.nConjectureTuples`, `DiophantineQuality.NConjecture`, `DiophantineQuality.strongNConjectureTuples`, `DiophantineQuality.StrongNConjecture`, `DiophantineQuality.ramaekersTuples`, `DiophantineQuality.RamaekersConjecture`, `DiophantineQuality.factorFreeTuples` |
| §4.3 Browkin–Brzeziński lower bound | `Papers/arxiv_2610_16323/Prerequisites/NumberTheory/UnitEquation/NConjecture/LowerBound.lean` | `DiophantineQuality.girardWaringPoly`, `DiophantineQuality.quality_nConjectureTuples_ge`, `DiophantineQuality.nConjecture_three_iff_abcConjecture`, `DiophantineQuality.ramaekersConjecture_three_iff_abcConjecture` |
| §3.2 Prime chains | `Papers/arxiv_2610_16323/PrimeChain.lean` | `Papers.arxiv_2610_16323.primeChain`, `Papers.arxiv_2610_16323.seqChainTup`, `Papers.arxiv_2610_16323.chainTup`, `Papers.arxiv_2610_16323.strongSSC_seqChainTup`, `Papers.arxiv_2610_16323.strongSSC_chainTup` |
| §3.3 VW pairs | `Papers/arxiv_2610_16323/VWPair.lean` | `Papers.arxiv_2610_16323.VWPair`, `Papers.arxiv_2610_16323.VWPair.of`, `Papers.arxiv_2610_16323.VWPair.of_coprime`, `Papers.arxiv_2610_16323.vwTup`, `Papers.arxiv_2610_16323.strongSSC_vwTup` |
| §4.1 Odd case tuples & coprimality | `Papers/arxiv_2610_16323/OddCaseTuples.lean` | `Papers.arxiv_2610_16323.OddCase.U`, `Papers.arxiv_2610_16323.OddCase.VW`, `Papers.arxiv_2610_16323.OddCase.tup`, `Papers.arxiv_2610_16323.OddCase.Y`, `Papers.arxiv_2610_16323.OddCase.pairwiseCoprime_tup`, `Papers.arxiv_2610_16323.OddCase.not_dvd_tup` |
| §4.1 Odd case subsum, Pell & bound | `Papers/arxiv_2610_16323/OddCase.lean` | `Papers.arxiv_2610_16323.OddCase.strongSSC_tup`, `Papers.arxiv_2610_16323.OddCase.pellS`, `Papers.arxiv_2610_16323.quality_factorFreeTuples_ge_of_odd_of_disjoint`, `Papers.arxiv_2610_16323.not_ramaekersConjecture_of_odd` |
| §4.2 General case tuples & factor avoidance | `Papers/arxiv_2610_16323/GeneralCaseTuples.lean` | `Papers.arxiv_2610_16323.GeneralCase.Y`, `Papers.arxiv_2610_16323.GeneralCase.X`, `Papers.arxiv_2610_16323.GeneralCase.tup`, `Papers.arxiv_2610_16323.GeneralCase.not_dvd_tup` |
| §4.2 General case eventual coprimality | `Papers/arxiv_2610_16323/GeneralCaseCoprime.lean` | `Papers.arxiv_2610_16323.GeneralCase.eventually_pairwiseCoprime_tup` |
| §4.2 General case subsum & bound | `Papers/arxiv_2610_16323/GeneralCase.lean` | `Papers.arxiv_2610_16323.GeneralCase.eventually_strongSSC_tup`, `Papers.arxiv_2610_16323.GeneralCase.eventually_tup_mem_factorFreeTuples`, `Papers.arxiv_2610_16323.quality_factorFreeTuples_ge` |
| §4.3 Konyagin warm-up ($n = 5$) | `Papers/arxiv_2610_16323/KonyaginPrelude.lean` | `Papers.arxiv_2610_16323.KonyaginPrelude.tup`, `Papers.arxiv_2610_16323.quality_ramaekersTuples_five_ge_three_halves` |
| §6 Arity four ($n = 4$) | `Papers/arxiv_2610_16323/Four.lean` | `Papers.arxiv_2610_16323.Four.Q`, `Papers.arxiv_2610_16323.Four.tup`, `Papers.arxiv_2610_16323.Four.evalSeq`, `Papers.arxiv_2610_16323.quality_ramaekersTuples_four_ge` |
| Global synthesis ($n \ge 4$) | `Papers/arxiv_2610_16323/Main.lean` | `Papers.arxiv_2610_16323.quality_ramaekersTuples_ge_nine_eighths`, `Papers.arxiv_2610_16323.not_ramaekersConjecture`, `Papers.arxiv_2610_16323.ramaekersConjecture_iff_of_three_le` |

## Related formalizations

- **Redhill (Lean 4 formalization by Jeremy Tan)** ([https://github.com/Parcly-Taxel/Redhill](https://github.com/Parcly-Taxel/Redhill)) — Author's original human-written Lean 4 formalization of the disproof of Ramaekers's conjecture described in arXiv:2610.16323.
