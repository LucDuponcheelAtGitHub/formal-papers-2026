# Formalization of `arXiv:2603.01669v3`: *Overcolored Partition Restricted by Parity of the Parts*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Overcolored Partition Restricted by Parity of the Parts*
- **Author(s)**: M. P. Thejitha, S. N. Fathima
- **Copyright**: Copyright © 2026 M. P. Thejitha, S. N. Fathima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.01669 (`arXiv:2603.01669v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Verification Scope

This directory contains a complete Lean 4 formalization of M. P. Thejitha and S. N. Fathima's preprint *Overcolored Partitions Restricted by Parity of the Parts* (`arXiv:2603.01669v3`, compiled source `Paper_4.tex`).

All definitions and proofs live inside `namespace Papers.arxiv_2603_01669`, use canonical upstream partition, colored-partition, overpartition, $q$-series, and Ramanujan-theta carriers from `Mathlib`, `TauCeti`, and `PaperLib`, and are proved with zero `sorry` strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Summary of coverage:
- **Section 1**: Combinatorial definitions and generating functions for $p_k(n)$, $a_{r,s}(n)$ (Eq. (1.1)), $\bar{p}(n)$, $\bar{a}_r^*(n)$ (Eq. (1.2)), $\bar{a}_s(n)$ (Eq. (1.3)), and $\bar{a}_{r,s}(n)$ (Eq. (1.4)), plus Theorems 1.1–1.8.
- **Section 2**: Ramanujan's theta function (Eq. (2.1)) and Jacobi triple product, $\phi(\pm q)$ Euler-product identities (Eqs. (2.2)–(2.3)), Frobenius congruence $f_m^{p^k} \equiv f_{mp}^{p^{k-1}} \pmod{p^k}$, Hirschhorn's 2-dissection of $f_1^{-2}$ (Lemma 2.1, Eq. (2.4)), and repaired Lemma 2.2.
- **Section 3**: Lemma 3.1 (both finite-step and convergent infinite product in `PowerSeries.WithPiTopology`), Theorems 1.1 and 1.3 modulo $4$, and repaired additive congruences for Theorems 1.2 and 1.4 modulo $8$.
- **Section 4**: Theorem 1.5 (Eqs. (1.5)–(1.13), all nine congruences), the $2$-dissections Eqs. (4.1)–(4.3) (exact in `v3`), and all eight infinite $2$-power congruence families of Theorem 1.6 (Eqs. (1.14)–(1.21)).
- **Section 5**: Theorem 1.7 (Eqs. (1.22)–(1.24), including repaired Eq. (1.24)) and Theorem 1.8 (Eqs. (1.25)–(1.26)) modulo odd primes $p \ge 3$.
- **Section 6 (Conjecture 6.1, Eqs. (6.1)–(6.3))**: All three congruence families of **Conjecture 6.1** are **proved unconditionally** under standard Lean axioms across all $k, j, i, n \in \mathbb{N}$ (extending the paper's $k \ge 1$ range to include $k = 0$).
- **Statement Discrepancies and Sharp Repairs**: In `v3`, the authors corrected the Eq. (4.3) $f_8$ exponent and split $n = (2k-1)^2$ vs. $n = (2k)^2$ in Theorem 1.4; the remaining statement and intermediate-display discrepancies in `Paper_4.tex` are documented in [Formalization Notes](#formalization-notes), with explicit counterexample theorems under standard Lean axioms in [`Counterexamples.lean`](Papers/arxiv_2603_01669/Counterexamples.lean) alongside the sharp repaired theorems.

## Module Architecture

| File | Mathematical scope |
| :--- | :--- |
| [`Papers/arxiv_2603_01669.lean`](Papers/arxiv_2603_01669/) | Umbrella re-exporting all nine submodules |
| [`Defs.lean`](Papers/arxiv_2603_01669/Defs.lean) | Combinatorial carriers, counting functions, series, and formal Euler units $f_m^z$ |
| [`GeneratingFunctions.lean`](Papers/arxiv_2603_01669/GeneratingFunctions.lean) | Bijections and generating-function identities in Section 1 |
| [`ThetaDissection.lean`](Papers/arxiv_2603_01669/ThetaDissection.lean) | Section 2 identities, 2-dissection of $f_1^{-2}$, repaired Lemma 2.2, 2-adic lemmas |
| [`ModFourEight.lean`](Papers/arxiv_2603_01669/ModFourEight.lean) | Lemma 3.1, modulo-$4$ Theorems 1.1 & 1.3, repaired modulo-$8$ Theorems 1.2 & 1.4 |
| [`ModEightFamilies.lean`](Papers/arxiv_2603_01669/ModEightFamilies.lean) | All nine congruences of Theorem 1.5 (Eqs. (1.5)–(1.13)) |
| [`TwoPowerFamilies.lean`](Papers/arxiv_2603_01669/TwoPowerFamilies.lean) | Section 4 dissections (Eqs. (4.1)–(4.3)) and all eight infinite $2$-power families of Theorem 1.6 |
| [`PrimeCongruences.lean`](Papers/arxiv_2603_01669/PrimeCongruences.lean) | Theorem 1.7 (mod $3$) and Theorem 1.8 (odd primes $p \ge 3$) |
| [`Conjecture61.lean`](Papers/arxiv_2603_01669/Conjecture61.lean) | Unconditional resolution of Conjecture 6.1 under standard Lean axioms |
| [`Counterexamples.lean`](Papers/arxiv_2603_01669/Counterexamples.lean) | Intended-domain non-vacuity checks and disproofs of compiled source discrepancies |

## Source-to-Lean Correspondence

All Lean declarations below reside in `namespace Papers.arxiv_2603_01669`.

| Paper item (`Paper_4.tex`, `v3`) | Lean declaration(s) | Status / notes |
| :--- | :--- | :--- |
| Sec. 1 $q$-Pochhammer & $f_m$ (`L118`, `L124`) | `qPochhammerInf`, `eulerSeries`, `eulerPow` | Exact (`QAnalogue.qPochhammer` upstream) |
| Sec. 1 $p_k(n)$ GF (`L122`) | `coloredPartitionSeries_eq_eulerPow` | Exact over any `[CommRing R]` |
| Eq. (1.1) (`L127–129`) | `parityColoredSeries_eq_eulerPow` | Exact |
| Sec. 1 $\bar{p}(3) = 8$, $\bar{p}(n)$ GF (`L132–137`) | `overcoloredCount_one_one_three`, `overpartitionSeries_eq_eulerPow` | Exact via `Nat.Partition.overpartitions` |
| Eq. (1.2) (`L140–142`) | `evenOvercoloredSeries_eq_eulerPow` | Exact ($\bar{a}_r^*(n) = \bar{a}_{r,1}(n)$) |
| Theorem 1.1 (`L145–155`) | `evenOvercoloredCount_mod4` | Exact for all $n \ge 1$ |
| Theorem 1.2 (`L156–169`) | `evenOvercoloredCount_mod8`, `evenOvercoloredCount_mod8_eq_zero_of_none` | Repaired additive sum; disproved literally in [`Counterexamples.lean`](Papers/arxiv_2603_01669/Counterexamples.lean) |
| Eq. (1.3) (`L174–176`) | `oddOvercoloredSeries_eq_eulerPow` | Exact ($\bar{a}_s(n) = \bar{a}_{1,s}(n)$) |
| Eq. (1.4) (`L178–180`) | `overcoloredSeries_eq_eulerPow`, `overcoloredSeries_mul_eulerPow_denom` | Exact over any `[CommRing R]` |
| Theorem 1.3 (`L184–194`) | `overcoloredCount_mod4` | Exact for all $n \ge 1$ |
| Theorem 1.4 (`L195–208`, `L337–355`) | `overcoloredSeries_zmod8`, `_odd_even_sq`, `overcoloredCount_mod8`, `_odd_even_sq`, `_eq_zero_of_none` | Repaired additive sum with `4 s (r + s) * sqAddTwoSqRepCount n`; `v3` statement disproved in [`Counterexamples.lean`](Papers/arxiv_2603_01669/Counterexamples.lean) |
| Theorem 1.5, Eq. (1.5) (`L213`) | `overcoloredCount_mod_two` | Exact for all $n \ge 1$ |
| Theorem 1.5, Eq. (1.6) (`L214`) | `overcoloredCount_four_mul_add_two_mod_four`, `_of_int` | Generalizes $1 \le n, r, s$ to `ℕ` |
| Theorem 1.5, Eq. (1.7) (`L215`) | `overcoloredCount_even_odd_four_mul_add_three_mod_four` | Generalizes $1 \le n, i, j$ to `ℕ` |
| Theorem 1.5, Eq. (1.8) (`L216`) | `overcoloredCount_three_mul_add_one_mod_four` | Generalizes $1 \le n, r, i$ to `ℕ` |
| Theorem 1.5, Eq. (1.9) (`L217`) | `overcoloredCount_three_mul_add_two_mod_four`, `_of_int` | Generalizes $1 \le n, r, s$ to `ℕ` |
| Theorem 1.5, Eqs. (1.10)–(1.11) (`L218–219`) | `overcoloredCount_nine_mul_add_three_mod_four`, `..._six_mod_four` | Generalizes $1 \le n, r, s$ to `ℕ` |
| Theorem 1.5, Eqs. (1.12)–(1.13) (`L220–221`) | `overcoloredCount_odd_nine_mul_add_three_mod_eight`, `..._six_mod_eight` | Generalizes $1 \le n, j, s$ to `ℕ` |
| Theorem 1.6, Eq. (1.14) (`L228`) | `overcoloredCount_two_pow_odd_modEq` | Generalizes to $r, k, n \in \mathbb{N}$ |
| Theorem 1.6, Eq. (1.15) (`L229`) | `overcoloredCount_two_pow_half_shift_odd_modEq` | Exact ($1 \le k$, $r, i, n \in \mathbb{N}$) |
| Theorem 1.6, Eqs. (1.16)–(1.21) (`L230–235`) | `overcoloredCount_two_pow_*_modEq` in [`TwoPowerFamilies.lean`](Papers/arxiv_2603_01669/TwoPowerFamilies.lean) | All 6 families generalized to $k, j, i, n \in \mathbb{N}$ |
| Theorem 1.7, Eqs. (1.22)–(1.23) (`L242–243`) | `overcoloredCount_mod_three_one`, `overcoloredCount_mod_three_two` | Exact ($j \le k$, $n \in \mathbb{N}$) |
| Theorem 1.7, Eq. (1.24) (`L244`) | `overcoloredCount_five_one_mod_three_two`, `e122_literal_false` | Repaired `3n + 2`; literal `3n + 1` disproved |
| Theorem 1.8, Eqs. (1.25)–(1.26) (`L248–259`) | `overcoloredCount_mod_prime_of_not_isSquare`, `..._inv_two_mul` | Generalizes $1 \le r \le p - 1$ to $r \le p - 1$ ($1 \le r$ is implied by the quadratic non-residue condition) |
| Sec. 2 Eq. (2.1) & JTP (`L265–271`) | `ramanujanTheta_eq_qPochhammerInf_analytic`, `_formal` | Exact |
| Sec. 2 Eqs. (2.2)–(2.3), Frobenius (`L273–281`) | `ramanujanPhi_eq_eulerPow`, `ramanujanPhi_rescale_neg_one_eq_eulerPow`, `eulerSeries_pow_prime_pow_zmod` | Exact |
| Lemma 2.1, Eq. (2.4) (`L283–288`) | `eulerPow_one_neg_two_two_dissect`, `eulerPow_one_neg_two_expand_two` | Exact |
| Lemma 2.2 (`L290–297`) | `eulerProd_dvd_prime_shift_modEq`, `lmodp_pointwise_false`, `lmodp_mismatched_lengths_false` | Repaired; literal statement disproved |
| Lemma 3.1 (`L302–318`) | `overcoloredSeries_step`, `overcoloredSeries_eq_finite_prod`, `overcoloredSeries_eq_tprod_phi` | Exact (finite and convergent `tprod` forms) |
| Sec. 4 dissections, Eqs. (4.1)–(4.3) (`L367`, `L371–380`) | `overcoloredSeries_two_dissect_binom`, `dissect_two_zero_overcoloredSeries_eq`, `dissect_two_one_overcoloredSeries_eq` | Exact in `v3` (Eq. (4.3) fixed at `L379–380`) |
| Conjecture 6.1, Eqs. (6.1)–(6.3) (`L528–535`) | `overcoloredCount_conjecture61_three_mul_add_two`, `..._nine_mul_add_three`, `..._nine_mul_add_six`, `overcoloredCount_conjecture61` | Proved unconditionally for all $k, j, i, n \in \mathbb{N}$ |

### Minor Proof-Display Notes

In addition to the discrepancies analyzed in [Formalization Notes](#formalization-notes), a few intermediate proof lines in `Paper_4.tex` (`v3`, after `v3` corrected earlier typos at `L344`, `L394`, `L403`, `L419–420`, `L453`, `L456`) contain minor typographical slips that do not affect the theorem statements:
- `L410` prints $3(3n+4)$ and $3(6n+2)$ in place of $3(3n+2)$ and $3(6n+4)$.
- `L435` writes $5(2^{k+1}i + 2^k)$ in place of $5(2^{k+1}j + 2^k)$ in the $f_8$ exponent during the proof of Eq. (1.16).
- `L519` prints $a_{p-1, p}(n)$ without the overbar for $\bar{a}_{p-1, p}(n)$ (lines `L257`, `L524` carry the overbar).

## Verification

On a clean checkout, verify compilation, module discipline, linters, and axiom usage via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system --require-oleans --module Papers.arxiv_2603_01669
lake exe axioms --module Papers.arxiv_2603_01669
```

## Formalization Notes

This section records the statement and intermediate-display discrepancies identified in M. P. Thejitha and S. N. Fathima, *Overcolored Partitions Restricted by Parity of the Parts* (`arXiv:2603.01669v3`, compiled source `Paper_4.tex`), together with Lean 4 disproofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Counterexamples.lean`](Papers/arxiv_2603_01669/Counterexamples.lean) and sharp repaired theorems across the formalization.

Every disproof theorem preserves all standing and local hypotheses of the corresponding statement in `Paper_4.tex`. Non-vacuity witnesses confirming that the standing parameter domain (`1 ≤ r`, `1 ≤ s`, `1 ≤ n`, `j ≤ k`, prime `p ≥ 3`) is jointly inhabited are proved in `intended_domain_congruence_witnesses` and `overcoloredPartition_two_three_four_witness` in [`Counterexamples.lean`](Papers/arxiv_2603_01669/Counterexamples.lean).

### 1. Theorems 1.2 and 1.4

- **Source locations**: `Paper_4.tex:156–169` (Theorem 1.2, citing Das–Maity–Saikia), `Paper_4.tex:195–208` (Theorem 1.4), and `Paper_4.tex:350–352`.
- **Discrepancy**:
  1. In `v3`, Theorem 1.4 separated $n = k^2$ into $n = (2k-1)^2$ and $n = (2k)^2$ (so $n = 4$ no longer overlaps between those two square forms), but still exhibits three discrepancies under $r, s, n \ge 1$ ($k, \ell \ge 1$):
     - Line 204 states $4(r+s) \pmod 8$ for $n = k^2 + 2\ell^2$, omitting the factor $s$ present in the proof (`L352`: $4s(r+s)$).
     - The fifth case $n = k^2 + 2\ell^2$ ($k, \ell \ge 1$) still overlaps the first four quadratic forms (for example $9 = 3^2 = 1^2 + 2\cdot 2^2$, $18 = 2\cdot 3^2 = 4^2 + 2\cdot 1^2$, and $36 = 6^2 = 2^2 + 2\cdot 4^2$), so the generating-series identity at `L350–352` adds their contributions modulo $8$.
     - The fifth case still omits representation multiplicity `sqAddTwoSqRepCount n` (e.g. $27 = 5^2 + 2\cdot 1^2 = 3^2 + 2\cdot 3^2$ has `sqAddTwoSqRepCount 27 = 2`).
  2. Theorem 1.2 (`L156–169`) is unchanged in `v3` and treats all five quadratic forms $n = k^2$, $n = 2(2k)^2$, $n = 2(2k-1)^2$, $n = 4k^2$, and $n = k^2 + 2\ell^2$ as mutually exclusive single-contribution cases.
- **Concrete counterexamples** (retaining `1 ≤ r`, `1 ≤ s`, `1 ≤ n`, `1 ≤ k`, `1 ≤ \ell`):
  - For `v3` Theorem 1.4:
    - At $(r, s, n) = (1, 2, 3)$ (first four cases false, unique positive representation `sqAddTwoSqRepCount 3 = 1`): $\bar{a}_{1,2}(3) \equiv 4 \cdot 2 \cdot 3 \equiv 0 \pmod 8$, whereas `L204` predicts $4(1+2) \equiv 4 \pmod 8$.
    - At $(r, s, n) = (2, 1, 9)$: $\bar{a}_{2,1}(9) \equiv 2 + 4 \equiv 6 \pmod 8$, whereas the $(2k-1)^2$ branch predicts $2 \pmod 8$ and the $k^2 + 2\ell^2$ branch predicts $4 \pmod 8$.
    - At $(r, s, n) = (2, 1, 36)$ (`sqAddTwoSqRepCount 36 = 1`): $\bar{a}_{2,1}(36) \equiv 2 + 4 \equiv 6 \pmod 8$, whereas the $(2k)^2$ branch predicts $2(1 + 3\cdot 4) \equiv 2 \pmod 8$.
    - At $(r, s, n) = (2, 1, 18)$ (`sqAddTwoSqRepCount 18 = 1`): $\bar{a}_{2,1}(18) \equiv 6 + 4 \equiv 2 \pmod 8$, whereas the $2(2k-1)^2$ branch predicts $2(2 + 1^2) \equiv 6 \pmod 8$.
    - At $(r, s, n) = (2, 1, 72)$ (`sqAddTwoSqRepCount 72 = 1`, $72 = 2(2\cdot 3)^2 = 8^2 + 2\cdot 2^2$): $\bar{a}_{2,1}(72) \equiv 2 + 4 \equiv 6 \pmod 8$, whereas the $2(2k)^2$ branch predicts $2(6 + 1^2 + 2) \equiv 2 \pmod 8$.
    - At $(r, s, n) = (2, 1, 27)$ (first four cases false, $s = 1$, `sqAddTwoSqRepCount 27 = 2`): $\bar{a}_{2,1}(27) \equiv 2 \cdot 4 \equiv 0 \pmod 8$, whereas the $k^2 + 2\ell^2$ branch predicts $4 \pmod 8$.
  - For Theorem 1.2: $(1, 4)$ gives $\bar{a}_1^*(4) \equiv 6 \pmod 8$ vs. $2$ or $4$; $(2, 9)$ gives $6 \pmod 8$ vs. $4$ or $2$; $(2, 27)$ gives $0 \pmod 8$ vs. $4$.
- **Lean disproofs** ([`Counterexamples.lean`](Papers/arxiv_2603_01669/Counterexamples.lean)):
  - `Papers.arxiv_2603_01669.tmod8_piecewise_false`, `Papers.arxiv_2603_01669.tmod8_branches_false`, and `Papers.arxiv_2603_01669.tmod8_two_mul_even_sq_branch_false` (with witnesses `overcoloredCount_one_two_three_mod8`, `overcoloredCount_two_one_nine_mod8`, `overcoloredCount_two_one_eighteen_mod8`, `overcoloredCount_two_one_twentySeven_mod8`, `overcoloredCount_two_one_thirtySix_mod8`, `overcoloredCount_two_one_seventyTwo_mod8`)
  - `Papers.arxiv_2603_01669.dasm8_piecewise_false` and `Papers.arxiv_2603_01669.dasm8_branches_false` (with `overcoloredCount_one_one_four_mod8`)
- **Sharp repairs** ([`ModFourEight.lean`](Papers/arxiv_2603_01669/ModFourEight.lean)):
  - `Papers.arxiv_2603_01669.overcoloredSeries_zmod8` and `Papers.arxiv_2603_01669.overcoloredSeries_zmod8_odd_even_sq`: exact identities in `(ZMod 8)⟦X⟧`.
  - `Papers.arxiv_2603_01669.overcoloredCount_mod8`, `Papers.arxiv_2603_01669.overcoloredCount_mod8_odd_even_sq`, and `Papers.arxiv_2603_01669.evenOvercoloredCount_mod8`: sum all active branches together with `4 * s * (r + s) * sqAddTwoSqRepCount n`.
  - `Papers.arxiv_2603_01669.overcoloredCount_mod8_eq_zero_of_none` and `Papers.arxiv_2603_01669.evenOvercoloredCount_mod8_eq_zero_of_none`: the vanishing case modulo $8$.

### 2. Quantifier Scope and Index Bounds in Lemma 2.2

- **Source location**: `Paper_4.tex:290–297` (Lemma 2.2, citing Thejitha–Sellers–Fathima).
- **Discrepancy**:
  1. Line 296 quantifies $n \ge 0$ outside the implication ("For all $n \ge 0$ ..., if $A(p^\lambda n + C) \equiv 0 \pmod p$, then $B(p^\lambda n + C) \equiv 0 \pmod p$"), which asserts pointwise congruence preservation at a single index $n$ rather than assuming the vanishing of the full arithmetic progression $A(p^\lambda m + C) \equiv 0 \pmod p$ for all $m \ge 0$.
  2. Line 294 prints distinct upper product limits $l, m$ in $B$ in place of $j, k$, permitting extra factors $f_{\alpha_i}^{a_i p^\lambda + \gamma_i}$ absent from $A$.
- **Concrete counterexamples** (all parameters positive $\ge 1$, $p = 2$, $\lambda = 1$, $C = 1$):
  - Matching lengths ($j = k = l = m = 1$): $A = f_1 / f_6$, $B = f_1^3 / f_6^3$, $n = 1$ gives $A(3) = 0 \equiv 0 \pmod 2$ while $B(3) \equiv 1 \pmod 2$.
  - Mismatched lengths ($j = 1, l = 2, k = m = 1$): $A = f_2 / f_4$ satisfies $A(2q + 1) = 0$ for *every* $q \ge 0$, while $B = f_2^3 f_1^3 / f_4^3$ satisfies $B(1) \equiv 1 \pmod 2$.
- **Lean disproofs** ([`Counterexamples.lean`](Papers/arxiv_2603_01669/Counterexamples.lean)):
  - `Papers.arxiv_2603_01669.lmodp_pointwise_false`
  - `Papers.arxiv_2603_01669.lmodp_mismatched_lengths_false`
- **Sharp repair** ([`ThetaDissection.lean`](Papers/arxiv_2603_01669/ThetaDissection.lean)):
  - `Papers.arxiv_2603_01669.eulerProd_dvd_prime_shift_modEq`: matches product lengths $j, k$ between $A$ and $B$, takes the global hypothesis $\forall m : \mathbb{N},\; A(p^\lambda m + C) \equiv 0 \pmod p$, and allows arbitrary integer shifts $a_i, b_i \in \mathbb{Z}$.

### 3. Section 4 Intermediate Display in Proof of Eq. (1.20) (`Paper_4.tex:477`)

- **Source location**: `Paper_4.tex:477` (within the proof of Theorem 1.6, Eq. (1.20); note that `v3` fixed the Eq. (4.3) exponent $f_8^{3s+5r+4}$ at `L379–380`, `L394`, `L403`, `L453`, `L456`, so `dissect_two_one_overcoloredSeries_eq` holds verbatim as printed in `v3`).
- **Discrepancy**: At `L477`, extracting even-index terms $q^{2n}$ from $\sum \bar{a}_{2^{k+1}j + 2^k, 2^k i}(2n) q^n$ yields argument $4n$, whereas `L477` prints $\bar{a}_{2^{k+1}j + 2^k, 2^k i}(4n + 2)$ whose constant term at $k = j = i = 1, n = 0$ is $0 \pmod 4$ rather than $1 \pmod 4$. (Eq. (1.20) itself is unaffected and holds at $8n + 4$.)
- **Lean disproof** ([`Counterexamples.lean`](Papers/arxiv_2603_01669/Counterexamples.lean)):
  - `Papers.arxiv_2603_01669.two_pow_four_mul_add_two_intermediate_false`
- **Formalized target theorem** ([`TwoPowerFamilies.lean`](Papers/arxiv_2603_01669/TwoPowerFamilies.lean)):
  - `Papers.arxiv_2603_01669.overcoloredCount_two_pow_eight_mul_add_four_modEq` proving Eq. (1.20) directly at $8n + 4$.

### 4. Congruence Eq. (1.24) Index Residue in Theorem 1.7 (`L244`)

- **Source location**: `Paper_4.tex:244` (Theorem 1.7, Eq. (1.24)) vs. proof at `Paper_4.tex:500–507`.
- **Discrepancy**: Line 244 states $\bar{a}_{3(k-j)+5, 3k+1}(3n+1) \equiv 0 \pmod 3$, whereas the Section 5 proof (`L500–507`) establishes the congruence for the residue class $3n + 2$. At $k = j = n = 0$, $\bar{a}_{5,1}(1) = 2 \not\equiv 0 \pmod 3$.
- **Lean disproofs**:
  - `Papers.arxiv_2603_01669.e122_literal_false` ([`Counterexamples.lean`](Papers/arxiv_2603_01669/Counterexamples.lean))
  - `Papers.arxiv_2603_01669.overcoloredCount_five_one_one_not_modEq` and `Papers.arxiv_2603_01669.overcoloredCount_five_one_mod_three_one_false` ([`PrimeCongruences.lean`](Papers/arxiv_2603_01669/PrimeCongruences.lean))
- **Sharp repair** ([`PrimeCongruences.lean`](Papers/arxiv_2603_01669/PrimeCongruences.lean)):
  - `Papers.arxiv_2603_01669.overcoloredCount_five_one_mod_three_two` proving $\bar{a}_{3(k-j)+5, 3k+1}(3n + 2) \equiv 0 \pmod 3$ for all $j \le k$ and $n \ge 0$.
