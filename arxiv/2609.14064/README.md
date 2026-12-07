# Matrices over Non-Commutative Rings as Sums of Fifth and Seventh Powers (`arXiv:2609.14064`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tanay Kochrekar and A. S. Garge, *Matrices over non-commutative rings as sums of fifth and seventh powers* (`arXiv:2609.14064`, submitted 2026-09-12).

## Source & Attribution

- **Title**: *Matrices over non-commutative rings as sums of fifth and seventh powers*
- **Author(s)**: Tanay Kochrekar, A. S. Garge
- **Copyright**: Copyright © 2026 Tanay Kochrekar, A. S. Garge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14064 (`arXiv:2609.14064v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, lemma, theorem, and corollary in `waring-noncomm-final.tex` (555 lines; no figures) is formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or external axioms. Matrix carriers use Mathlib's `Matrix (Fin n) (Fin n) R`, `Matrix.trace`, and `Matrix.single` over arbitrary universe-polymorphic unital rings `{R : Type*} [Ring R]`; non-commutative counterexamples and joint non-vacuity checks use `Matrix.upperTriangularSubring (Fin 2) ℤ` from `PaperLib.LinearAlgebra.Matrix.TriangularSubring`.

Several local boundary and sign discrepancies identified in the source preprint are refuted by explicit compiling counterexamples and proved with sharp repairs (see [Formalization Notes](#formalization-notes)):
- **Lemma 1 & Corollary 3**: Fail at `(p, n) = (2, 1)` over `ℤ` and `UT₂(ℤ)` (and with positive coprime multipliers `(2, 3)` over a congruence subring `congMod3Subring` and `UT₂(congMod3Subring)`). Proved sharply under `Odd p ∨ 2 ≤ n` (`lem_subgrouplem`, `cor_coprimecor`).
- **Remark 1**: `C(x, x, x, z, y)` is corrected to `C(x, x, x, y, z)` (`r52_trace_formula`, disproved in `UT₂(ℤ)` by `erratum_r52_formula_counterexample`).
- **Lemma 6 prose note**: Degree-`≤ 1` entries in `ℤ[X]` cannot represent `7 * X` modulo `2` (`erratum_l7_deg_le_one_obstruction`); `[G, Lemma 2.8]` (`7 • r ∈ T_{7, 2}`) is proved unconditionally via explicit companion matrices up to degree `10` (`lem_l7`).
- **Theorem 8 proof**: `tr(M₁⁷ + M₂⁷ - M₃⁷ - M₄⁷)` is refuted on `M₄(ℤ)` (`56 ≠ 0`); replacing it with `tr(-M₁⁷ + M₂⁷ + M₃⁷ - M₄⁷)` closes the identity (`t74_M1234_identity`, `thm_t74`).
- **Stronger unital-ring consequences**: Because `R` is unital, all ring commutators and all `5`-cycles (respectively `7`-cycles) lie in `T_{5, 2}` (respectively `T_{7, 3}`), proving all three cycles in Lemma 7 (`lem_lcalc73`), extending Theorem 9 and Theorem 10 to all `n ≥ 3` (including `n = 3, p = 7`), and simplifying the `n = 2, p = 5` trace criterion (`thm_t52final_all`).

## Module Map

All public declarations reside inside `namespace Papers.arxiv_2609_14064`:

| Module | Summary |
| :--- | :--- |
| [`Papers/arxiv_2609_14064.lean`](Papers/arxiv_2609_14064/) | Top-level module re-exporting all 9 submodules. |
| [`Defs.lean`](Papers/arxiv_2609_14064/Defs.lean) | Core definitions (`cyclicProd`, `cyclicSum`, `IsSumOfPowers`, `tracePowerSubmonoid`, `commutatorSubgroup`, `embedMatrix`, `embedTopLeft`, `embedPair`, `S52`, `S53`, `S53Prime`) and API lemmas. |
| [`KatreWadikar.lean`](Papers/arxiv_2609_14064/KatreWadikar.lean) | `[KW, Theorem 3.2]` (`thm_t2`): `IsSumOfPowers k A ↔ A.trace ∈ tracePowerSubmonoid R n k` for `n, k ≥ 2`. |
| [`MatrixTracePowers.lean`](Papers/arxiv_2609_14064/MatrixTracePowers.lean) | Section 1 results (`prop_p1`, `thm_strthm`, `cor_orbcor`, `cor_orbit_card_dvd`, `cor_prime_orbit_size`, `prop_p3`), repaired `tracePowerSubgroup`, `lem_subgrouplem`, `cor_coprimecor`, and general odd-prime binomial reductions. |
| [`KatreKrishnamurthi.lean`](Papers/arxiv_2609_14064/KatreKrishnamurthi.lean) | `[KK, Theorem 1]` (`thm_t1_i`–`thm_t1_vii`, `thm_t1`) including Vaserstein's theorem (`[V, Theorem 1]`) for `n ≥ p`. |
| [`TracePoly.lean`](Papers/arxiv_2609_14064/TracePoly.lean) | Computable normalizer `NCPoly` for non-commutative polynomials and matrix-power traces with soundness theorems `ncEval_*`. |
| [`FifthPowersTwo.lean`](Papers/arxiv_2609_14064/FifthPowersTwo.lean) | Subsection 2.1 (`n = 2`, `p = 5`): `r52_trace_formula`, `rem_r52`, `lem_lbi5`, `[G, Lemma 2.5]` (`lem_pg5r`), `lem_lcalc52`, `thm_t52`, `thm_t52final`, and unrestricted-cycle corollaries `thm_t52_all_cycles`, `thm_t52final_all`. |
| [`FifthPowersThree.lean`](Papers/arxiv_2609_14064/FifthPowersThree.lean) | Subsection 2.2 (`n = 3, 4`, `p = 5`): `lem_lcalc53`, `cor_c5r53`, `thm_t53`, `thm_t53final`, plus `n ≥ 3` extensions `thm_t53_*_of_three_le` and `thm_t53final_of_three_le`. |
| [`SeventhPowers.lean`](Papers/arxiv_2609_14064/SeventhPowers.lean) | Section 3 (`p = 7`): `[G, Lemma 2.8]` (`lem_l7`), `lem_lcalc73`, `lem_lbi7`, `thm_t74`, `thm_tcalc74`, `thm_seventh_powers_final` (`n ≥ 4`), and `n ≥ 3` extensions (`thm_seventh_powers_final_of_three_le`, `thm_seventh_powers_final_three`). |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2609_14064/ErrataCounterexamples.lean) | Strictly non-commutative `UT₂(ℤ)` / `congMod3Subring` / `M₄(ℤ)` errata counterexamples and joint non-vacuity theorem `nonvacuity_matrix_ut2`. |

## Source-to-Lean Correspondence

| Source item (`waring-noncomm-final.tex`) | Lean declarations |
| :--- | :--- |
| Definition 1 (L43–49) & commutator `[a, b]` (L52) | `cyclicProd`, `cyclicSum`, `cyclicSum_five`, `commutatorSet`, `commutatorSubgroup` |
| Proposition 1 (`[KK, Proposition 2.1]`, L54–61) | `cyclicSum_eq_sum_commutators_add_nsmul`, `prop_p1` |
| Proposition 2 (`[KK, Proposition 2.2]`, L65–66) | `trace_pow_eq_diag_add_cyclicSums`, `prop_p3` |
| Theorem 1 (`[KK, Theorem 1]`, L70–81) | `thm_t1_i`–`thm_t1_vii`, `thm_t1_vi_single`, `thm_t1_vii_isSumOfPowers`, `thm_t1` |
| Theorem 2 (`[KW, Theorem 3.2]`, L83–86) | `isSumOfPowers_of_trace_eq_zero`, `thm_t2` |
| Theorem 3 (L92–150) | `pow_apply_eq_sum_walks`, `trace_pow_eq_sum_fin_walks`, `thm_strthm` |
| Corollary 1 (L155–163) & Corollary 2 (L165–172) | `cor_orbcor`, `cor_orbit_card_dvd`, `cor_orbit_card_dvd_fintype`, `cor_prime_orbit_size` |
| Lemma 1 (L175–184) | `tracePowerSubgroup`, `lem_subgrouplem` (repaired under `Odd p ∨ 2 ≤ n`); `erratum_subgrouplem_int`, `erratum_subgrouplem_ut2` |
| Corollary 3 (L185–188) | `cor_coprimecor`, `cor_coprimecor_nat` (repaired under `Odd p ∨ 2 ≤ n`); `erratum_coprimecor_*` |
| Remark 1 (L196–231) | `S52`, `r52_trace_formula`, `r52_cycles_mem_S52`, `rem_r52`; `erratum_r52_formula_counterexample` |
| Lemma 2 (L234–258) | `lbi5_add`, `lbi5_add_eq`, `lbi5_cycles_mem_S52`, `lem_lbi5` |
| Lemma 3 (`[G, Lemma 2.5]`, L262–264) | `lem_pg5r` |
| Lemma 4 (L269–292) | `lcalc52_sub_C`, `lcalc52_add_D`, `lcalc52_typeA_diff`, `lcalc52_PT`, `lem_lcalc52_typeA`, `lem_lcalc52_typeB`, `lem_lcalc52` |
| Theorem 4 (L294–310) | `thm_t52_i`–`thm_t52_iii`, `thm_t52`, `thm_t52_all_cycles` |
| Theorem 5 (L313–327) | `thm_t52final`, `thm_t52final_all` |
| Definition 2 (L331–333) | `S53`, `S53Prime`, `exists_mem_S53_isCyclicShift`, `exists_fin9_range_subset` |
| Lemma 5 (L335–353) & Corollary 4 (L355–360) | `lcalc53_D_trace`, `lcalc53_F_trace`, `lcalc53_DF_sum`, `lem_lcalc53`, `cor_c5r53` |
| Theorem 6 (L361–381) | `thm_t53_i`–`thm_t53_v`, `thm_t53_ii_S53`, `thm_t53_iii_S53`, `thm_t53`, `thm_t53_*_of_three_le` |
| Theorem 7 (L383–387) | `thm_t53final`, `thm_t53final_S53`, `thm_t53final_commutator`, `thm_t53final_of_three_le` |
| Lemma 6 (`[G, Lemma 2.8]`, L392–395) | `lem_l7`; `erratum_l7_deg_le_one_obstruction` |
| Lemma 7 (L399–437) | `lcalc73_M1234_identity`, `lem_lcalc73_first`, `lem_lcalc73_first_of_le`, `commutator_mem_tracePowerSubmonoid_three_seven`, `cyclicSum_seven_mem_tracePowerSubmonoid_three`, `lem_lcalc73` |
| Lemma 8 (L439–471) | `lbi7_add`, `lbi7_add_eq`, `lem_lbi7` |
| Theorem 8 (L473–508) | `t74_M1234_identity`, `thm_t74`, `thm_t74_of_le`; `erratum_t74_sign_counterexample` |
| Theorem 9 (L509–521) | `thm_tcalc74_i`–`thm_tcalc74_v`, `thm_tcalc74`, `thm_tcalc74_of_three_le` |
| Theorem 10 (L524–528) & Remark 2 (L530–532) | `thm_seventh_powers_final`, `thm_seventh_powers_final_commutator`, `thm_seventh_powers_final_of_three_le`, `thm_seventh_powers_final_three` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2609_14064
```

## Formalization Notes

Statement discrepancies, boundary conditions, and minor typographical notes observed while formalizing `waring-noncomm-final.tex` (`arXiv:2609.14064`, 2026-09-12) in Lean 4. Every repaired statement and every counterexample below is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2609_14064/ErrataCounterexamples.lean), [`MatrixTracePowers.lean`](Papers/arxiv_2609_14064/MatrixTracePowers.lean), [`FifthPowersTwo.lean`](Papers/arxiv_2609_14064/FifthPowersTwo.lean), and [`SeventhPowers.lean`](Papers/arxiv_2609_14064/SeventhPowers.lean).

---

### 1. Boundary Condition in Lemma 1 and Corollary 3 (`p = 2, n = 1`)

- **Source location**: `waring-noncomm-final.tex`, Lemma 1 (lines 175–184) and Corollary 3 (lines 185–188).
- **Discrepancy**: Lemma 1 states unconditionally that for every prime `p` and `n ∈ ℕ`, `T_{p, n}` (the set of sums of traces of `p`-th powers of `n × n` matrices over `R`) is an additive subgroup of `R`, and Corollary 3 deduces that whenever `u a, v a ∈ T_{p, n}` with `gcd(u, v) = 1`, we have `a ∈ T_{p, n}`. The proof of Lemma 1 relies on `-B^p = (-B)^p`, which fails when `p = 2`. At `(p, n) = (2, 1)`, `T_{2, 1}` is the set of sums of squares in `R`, which need not be closed under additive inverses:
  - Over `ℤ` and over the strictly non-commutative upper-triangular ring `Matrix.upperTriangularSubring (Fin 2) ℤ` (`UT₂(ℤ)`), `1 ∈ T_{2, 1}` yet `-1 ∉ T_{2, 1}` (`erratum_subgrouplem_int`, `erratum_subgrouplem_ut2`).
  - Taking `u = -2, v = -3` and `a = -1` violates Corollary 3 over both `ℤ` and `UT₂(ℤ)` (`erratum_coprimecor_int`, `erratum_coprimecor_ut2_int`).
  - Even restricting `u, v` to positive coprime integers fails at `(p, n) = (2, 1)`: over the subring `congMod3Subring = {(a, b) ∈ ℤ × ℤ | 3 ∣ a - b}` and over `UT₂(congMod3Subring)`, the element `a = (1, 7)` (respectively `diag(a, a)`) satisfies `2 • a ∈ T_{2, 1}` and `3 • a ∈ T_{2, 1}` while `a ∉ T_{2, 1}` (`erratum_coprimecor_pos_congMod3`, `erratum_coprimecor_pos_ut2`).
- **Sharp repair**: Both results hold whenever `Odd p ∨ 2 ≤ n` (in particular for `p = 2, n ≥ 2`, using `-x² = tr([[x, 1], [-x², 0]]²)` and `-(uv + vu) = tr([[0, -u], [v, 0]]²)`). Formalized in `neg_trace_pow_mem_tracePowerSubmonoid`, `tracePowerSubgroup`, `lem_subgrouplem`, `cor_coprimecor`, and `cor_coprimecor_nat` in [`MatrixTracePowers.lean`](Papers/arxiv_2609_14064/MatrixTracePowers.lean).

---

### 2. Cyclic-Sum Typo in Remark 1

- **Source location**: `waring-noncomm-final.tex`, Remark 1 (line 212).
- **Discrepancy**: The expansion of `tr(A⁵)` for `A = [[x, y], [z, w]]` writes `C(x, x, x, z, y)` in place of `C(x, x, x, y, z)`. These two cyclic sums agree when `R` is commutative, or over `M₂(R)` only up to reversing off-diagonal order, and differ in general non-commutative rings: `erratum_r52_formula_counterexample` exhibits explicit upper-triangular matrices in `UT₂(ℤ)` where `tr(A⁵)` fails the printed formula and matches the corrected formula with `C(x, x, x, y, z)`.
- **Repair**: Proved as `r52_trace_formula` and `rem_r52` in [`FifthPowersTwo.lean`](Papers/arxiv_2609_14064/FifthPowersTwo.lean) via exact non-commutative polynomial normalization (`TracePoly.lean`).

---

### 3. Degree Obstruction in the Prose Note after Lemma 6 (`[G, Lemma 2.8]`)

- **Source location**: `waring-noncomm-final.tex`, Lemma 6 and its following remark (lines 392–396).
- **Discrepancy**: Line 395 states that the proof of `[G, Lemma 2.8]` uses `2 × 2` matrices with entries drawn from `{1, 0, r, 1 + r}`. Over `ℤ[X]`, every `2 × 2` matrix `M` whose entries have degree `≤ 1` satisfies `(φ(tr(M⁷))).eval 1 - (φ(tr(M⁷))).eval 0 - (φ(tr(M⁷))).coeff 7 = 0` after reduction modulo `2` (`φ : ℤ[X] → (ℤ/2ℤ)[X]`), whereas the invariant evaluates to `1` on `7 * X`. Hence `7 * X` cannot be written as any `ℤ`-linear combination of seventh-power traces of `2 × 2` matrices with degree-`≤ 1` entries (`erratum_l7_deg_le_one_obstruction` in [`ErrataCounterexamples.lean`](Papers/arxiv_2609_14064/ErrataCounterexamples.lean)).
- **Resolution**: Lemma 6 (`7 • r ∈ T_{7, 2}`) itself holds unconditionally over every unital ring `R` using companion matrices over `ℤ[X]` whose trace/determinant entries have degree up to `10`, proved in `lem_l7` ([`SeventhPowers.lean`](Papers/arxiv_2609_14064/SeventhPowers.lean)).

---

### 4. Sign Error in the Proof of Theorem 8

- **Source location**: `waring-noncomm-final.tex`, proof of Theorem 8 (line 505).
- **Discrepancy**: For the four matrices `M₁, M₂, M₃, M₄ ∈ M₄(R)` defined on lines 479–503, line 505 writes
  `tr(M₁⁷ + M₂⁷ - M₃⁷ - M₄⁷) = 4(C(b, c, d, d, d, e, f) + C(a, b, c, d, e, f, g))`.
  Evaluating at `(a, b, c, d, e, f, g) = (0, 0, 1, 1, 1, 0, 0)` over `ℤ` yields `tr(M₁⁷ + M₂⁷ - M₃⁷ - M₄⁷) = 56 ≠ 0`, whereas the right-hand side is `0` (`erratum_t74_sign_counterexample`). The sign pattern matching the right-hand side is `tr(-M₁⁷ + M₂⁷ + M₃⁷ - M₄⁷)`.
- **Repair**: Proved as `t74_M1234_identity`, `thm_t74`, and `thm_t74_of_le` (`4 ≤ n`) in [`SeventhPowers.lean`](Papers/arxiv_2609_14064/SeventhPowers.lean).

---

### 5. Proof Omission and Order Bounds in Lemma 7 and Remark 2

- **Source location**: `waring-noncomm-final.tex`, Lemma 7 (lines 399–437) and Remark 2 (lines 530–532).
- **Discrepancies**:
  1. Line 402 asserts that all three cycles `C(b, g, e, e, e, f, c)`, `C(b, c, b, g, e, f, c)`, and `C(a, d, e, a, d, f, g)` lie in `T_{7, 3}`, while the proof on lines 405–437 isolates only the first cycle `C(b, g, e, e, e, f, c)`. In addition, line 434 writes `M_4(R)` where `M_3(R)` is meant, and line 436 states `3 ≤ n ≤ 5` (the inclusion `T_{7, 3} ⊆ T_{7, n}` holds for all `n ≥ 3`).
  2. Over any unital ring `R`, specializing the first cycle yields `C(y, 1, 1, 1, 1, x, 1) - C(x, 1, 1, 1, 1, y, 1) = 3 • (x y - y x) ∈ T_{7, 3}`; combining this with `lem_l7` (`7 • r ∈ T_{7, 3}`) and `cor_coprimecor_nat` shows every ring commutator and therefore every seven-cycle belongs to `T_{7, 3}`. This establishes all three cycles in `lem_lcalc73` and resolves the `n = 3, p = 7` case mentioned as open in Remark 2 (`thm_tcalc74_of_three_le`, `thm_seventh_powers_final_three` in [`SeventhPowers.lean`](Papers/arxiv_2609_14064/SeventhPowers.lean)).

---

### 6. Minor Typographical and Indexing Notes

The remaining discrepancies are typographical/notational slips that leave the mathematical statements intact once variables and index bounds are read consistently:

- **Theorem 1** (lines 71, 77): Line 71 sets `l ≥ p` in the preamble while part (ii) sums over `l ≥ 1`; part (v) includes an unused `l ≥ 1` quantifier condition (`thm_t1_v` uses `1 ≤ q`).
- **Theorem 3** (lines 94, 119, 123): Line 94 writes `1 ≤ k₁, k₂, …, k_p ≤ n` in the second sum instead of `k_{p-1}`; line 119 writes `k_{m-1}` for `k_{r-1}`; line 123 writes `a_{3t}^{(r)}` for `a_{st}^{(r)}`.
- **Lemma 1 proof** (lines 179, 181): Line 179 writes `B_i^m` and `(-B_i)^m` for `p`-th powers; line 181 writes `∑_{i=k}^s tr(A_k^p)` for `∑_{k=1}^s tr(A_k^p)`.
- **Lemma 2 proof** (line 252): Writes `b = ∑_{i=1}^5 a_i` instead of `∑_{i=1}^k a_i`.
- **Lemma 3** (line 263): Prints "ring, not necessarily commutative; with units", meaning unital ring ("with unity", matching line 40 and Lemma 6).
- **Lemma 4 proof** (lines 280, 288–289): Line 280 writes `tr(A⁵ + (-C⁵))` for `tr(A⁵) - tr(C⁵)`; lines 288–289 write traces inside a single matrix expression and refer to `M` on line 288 and `N` on line 289 (with intermediate signs adjusted in `lcalc52_typeA_diff`).
- **Theorems 4 and 5** (lines 299–300, 323–325): Lines 299–300 write `1 ≤ i ≤ p` for `1 ≤ i ≤ 5` and retain `1 ≤ j ≤ l` in (iii); line 323 writes `a` for `α`; line 325 writes `s + 1` where `t + 1` matches `∑_{i=1}^t tr(N_i⁵)` on line 322.
- **Theorem 6** (lines 368, 370, 375): Line 368 writes `a_p` for `a_5`; line 370 retains an unused `l ≥ 1`; line 375 writes `diag(a, 0, 0, 0, 0)` (size `5`) for `n × n` matrices (`n = 3, 4`).
- **Theorems 9 and 10** (lines 472, 513–516, 527): Line 472 prints `4 ≤ n ≤ 7` while lines 506, 510, 524 specify `4 ≤ n ≤ 6` (the formalized statements `thm_t74_of_le`, `thm_tcalc74`, and `thm_seventh_powers_final` hold for all `4 ≤ n`, and `thm_tcalc74_of_three_le` / `thm_seventh_powers_final_of_three_le` hold for all `n ≥ 3`); line 516 retains an unused `l ≥ 1`; line 527 (in the proof of Theorem 10) contains a hardcoded reference to `"Lemma 5"` (which in the compiled numbering is the fifth-power Lemma 5 for `3 × 3` matrices) where the trace-of-seventh-power decomposition (Theorem 3 / Lemma 8) is intended.
