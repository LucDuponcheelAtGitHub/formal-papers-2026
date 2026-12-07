# Formalization of *The extensible no-$(k(n)+1)$-in-line problem* (`arXiv:2606.02843v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tamás Gábriel, Máté Jánosik, Dávid Melján, and Benedek Nádor, *"The extensible no-$(k(n)+1)$-in-line problem"*, `arXiv:2606.02843v1` (`toarxiv.tex`).

## Source & Attribution

- **Title**: *The extensible no-$(k(n)+1)$-in-line problem*
- **Author(s)**: Tamás Gábriel, Máté Jánosik, Dávid Melján, Benedek Nádor
- **Copyright**: Copyright © 2026 Tamás Gábriel, Máté Jánosik, Dávid Melján, Benedek Nádor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02843v1 (`arXiv:2606.02843v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable definition, claim, lemma, theorem, and corollary in the compiled source `toarxiv.tex` is formalized in Lean 4 inside `namespace Papers.arxiv_2606_02843` with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Four minor statement/proof-step adjustments in the compiled source (the strict vs. non-strict monotone envelope index in Remark 1.3 of Problem 1.2, the unbound $n/m$ typo in Claim 2.5, the missing $n$ factor in Eq. (2.1) of Claim 2.6, and raw base-10 truncations at zero digits in the proof of Claim 2.6) are documented with verified repairs—and, where applicable, compiling counterexamples in `ErrataCounterexamples.lean`—in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2606_02843/Defs.lean` | Grid subsquares $[1, n]^2$, `IsPlaneLine`, `IsNoKPlusOneInLine`, `NoThreeInLine`, `EReal`-valued `pointSetDensity`, `monotoneEnvelope`, `IsSublinearLimiter` |
| `Papers/arxiv_2606_02843/RationalPattern.lean` | Modular pattern `rationalPattern`, `unitFracSet`, `rationalLinearSet`, periodicity, and row/column/rectangle lower bounds |
| `Papers/arxiv_2606_02843/UnitFracBound.lean` | Four-case slope bound `ncard_unitFracCore_inter_line_le` on $(m^2, h]^2$ |
| `Papers/arxiv_2606_02843/RationalLinear.lean` | Buffered-box bound `ncard_rationalPattern_box_le`, Claim 2.1 ($1/m$), and Claim 2.5 ($p/q$) |
| `Papers/arxiv_2606_02843/MultiscaleLinear.lean` | Recursive multiscale L-shell construction, Lemma 2.7, and Lemma 2.9 |
| `Papers/arxiv_2606_02843/PowerLimiter.lean` | Bertrand modular-parabola squares and Section 2.2 tower-of-squares density & five-case slope bounds for $c n^\alpha$ ($0 < \alpha < 1$) |
| `Papers/arxiv_2606_02843/IrrationalLinear.lean` | General multiscale construction (`exists_multiscale_linear_set`, Claim 2.6), Theorem 1.4, full Theorem 1.5, and Lemma 2.10 |
| `Papers/arxiv_2606_02843/GrowthCriteria.lean` | Diagonal-tiling bound (Eq. (3.1)), Theorems 1.6 / 3.1 / 3.2, `< 0.897` constant-limiter bound, Lemma 3.3, and Lemma 3.4 |
| `Papers/arxiv_2606_02843/PrescribedDensity.lean` | Theorem 3.5: optimal density $c$ for every $c \in [0, 1]$ |
| `Papers/arxiv_2606_02843/SublinearLimiter.lean` | Remark 4.2 properties, shell-sum upper bound, and Theorem 4.3: universal $H^2 / 4$ lower bound |
| `Papers/arxiv_2606_02843/SublinearWitnesses.lean` | `IsSublinearLimiter` witnesses ($n^\alpha$, $c n^\alpha$, $\log n$, $c \log n$), Corollary 4.4 ($H^2/4$ and $H/4$), and jump-function failure |
| `Papers/arxiv_2606_02843/ErrataCounterexamples.lean` | Compiling counterexamples for Remark 1.3 (in Problem 1.2), Claim 2.5 ($p = 0$), Eq. (2.1) in Claim 2.6, and raw base-10 truncations |

## Source Correspondence

| Source Location (`toarxiv.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition 1.1 | `pointSetDensity`, `pointSetDensity_def` (`Defs.lean`) |
| Problem 1.2 & Remark 1.3 | `IsNoKPlusOneInLine`, `monotoneEnvelope`, `isNoKPlusOneInLine_monotoneEnvelope_iff` (`Defs.lean`) |
| Theorem 1.4 | `exists_linear_set` (`IrrationalLinear.lean`) |
| Theorem 1.5 | `exists_power_limiter_pos_density` (`IrrationalLinear.lean`), `exists_power_limiter_pos_density_lt_one` (`PowerLimiter.lean`) |
| Theorem 1.6 / Theorem 3.1 & Eq. (3.1) | `diagonal_tiling_sum_bound`, `exists_omega_pow_of_density_ge_897`, `omega_pow_of_density_ge_897`, `pointSetDensity_lt_897_of_const`, `NoThreeInLine.pointSetDensity_lt_897` (`GrowthCriteria.lean`) |
| Claim 2.1, Definition 2.2, & Notes 2.3–2.4 | `unitFracSet`, `isNoKPlusOneInLine_unitFracSet`, `pointSetDensity_unitFracSet`, `exists_unitFrac_linear_set` (`RationalPattern.lean`, `UnitFracBound.lean`, `RationalLinear.lean`) |
| Claim 2.5 | `rationalLinearSet`, `isNoKPlusOneInLine_rationalLinearSet`, `pointSetDensity_rationalLinearSet`, `exists_rational_linear_set` (`RationalPattern.lean`, `RationalLinear.lean`) |
| Claim 2.6 (Eq. (2.1)), Lemma 2.7, & Lemma 2.9 | `multiscaleSet`, `exists_multiscale_params`, `ncard_multiscaleSet_inter_line_le`, `exists_multiscale_linear_set` (`MultiscaleLinear.lean`, `IrrationalLinear.lean`) |
| Lemma 2.10 | `exists_noKPlusOneInLine_density_ge_liminf_div` (`IrrationalLinear.lean`) |
| Theorem 3.2 | `omega_pow_of_density_eq_one` (`GrowthCriteria.lean`) |
| Lemma 3.3 & Lemma 3.4 | `pointSetDensity_le_liminf_ratio`, `pointSetDensity_le_liminf_step`, `pointSetDensity_le_liminf_step_of_isLittleO`, `pointSetDensity_le_liminf_mul_floor` (`GrowthCriteria.lean`) |
| Theorem 3.5 | `exists_optimal_limiter_density_eq` (`PrescribedDensity.lean`) |
| Definition 4.1 & Remark 4.2 | `IsSublinearLimiter`, `exists_eventually_const_of_monotone_bddAbove`, `pointSetDensity_diff_gridSquareSet`, `pointSetDensity_le_liminf_sum_two_mul`, `not_isSublinearLimiter_jumpLimiter` (`Defs.lean`, `SublinearLimiter.lean`, `SublinearWitnesses.lean`) |
| Theorem 4.3 | `exists_noKPlusOneInLine_of_noThreeInLine`, `exists_noKPlusOneInLine_of_noThreeInLine_of_le`, `exists_noKPlusOneInLine_of_noThreeInLine_of_liminf_ge` (`SublinearLimiter.lean`) |
| Corollary 4.4 | `isSublinearLimiter_rpow`, `isSublinearLimiter_log`, `exists_noKPlusOneInLine_rpow_density_ge`, `exists_noKPlusOneInLine_const_mul_rpow_density_ge`, `liminf_div_four_mul_log_floor_ge`, `exists_noKPlusOneInLine_log_density_ge_div_four`, `exists_noKPlusOneInLine_const_mul_log_density_ge_div_four` (`SublinearWitnesses.lean`) |

## Formalization Notes

Statement discrepancies and proof-step notes observed when formalizing `toarxiv.tex` (`arXiv:2606.02843v1`), together with compiling counterexamples in `Papers/arxiv_2606_02843/ErrataCounterexamples.lean` and sharp verified repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Remark 1.3 (in Problem 1.2): Strict Index in the Monotone Envelope

- **Source location**: `toarxiv.tex`, lines 219–222 (Remark 1.3 inside Problem 1.2, `arXiv:2606.02843v1`).
- **Discrepancy**: The remark states that any non-monotonic $k(n)$ can be replaced by $k'(n) = \inf_{m > n} k(m)$ (with strict inequality $m > n$) without changing the set of valid configurations.
- **Counterexample (`ErrataCounterexamples.lean`)**: Take the non-monotone limiter $k(2) = 1$ and $k(n) = 2$ for $n \ne 2$ (`strictEnvelopeCounterexampleLimiter`, failing monotonicity on $\mathbb{N}^+$ since $k(1) = 2 > 1 = k(2)$ via `not_monotoneOnPosNat_strictEnvelopeCounterexampleLimiter`), and $S = \{(1, 1), (2, 2)\}$ (`strictEnvelopeCounterexampleSet`). Then $k'(n) = \inf_{m > n} k(m) = 2$ for all $n \ge 2$ and $k'(1) = 1$, so $S$ is valid under $k'$, whereas at $n = 2$ the line $y = x$ contains $2 > 1 = k(2)$ points of $S \cap [1, 2]^2$ (`problem1_2_strictMonotoneEnvelope_counterexample`).
- **Repair**: Taking the infimum over $m \ge n$ (`monotoneEnvelope`, as stated in Remark 4.2 of `toarxiv.tex`) preserves the exact set of valid configurations (`isNoKPlusOneInLine_monotoneEnvelope_iff` in `Defs.lean`).

### 2. Claim 2.5: Unbound $n/m$ Typo and Domain Conditions

- **Source location**: `toarxiv.tex`, lines 346–351 (Claim 2.5, `arXiv:2606.02843v1`).
- **Discrepancy**: The statement of Claim 2.5 prints the collinearity bound as "at most $\frac{n}{m}$ points in $S \cap [1, n]^2$" (with $m$ unbound, carried over from Claim 2.1), whereas the density denominator and proof use the rational ratio $p/q$. In addition, the source states $p, q \in \mathbb{N}$ with $p/q < 1$ and $(p, q) = 1$; at $p = 0$ the density denominator vanishes (`claim2_5_zero_numerator_counterexample` in `ErrataCounterexamples.lean`).
- **Repair**: Formalized in `exists_rational_linear_set`, `isNoKPlusOneInLine_rationalLinearSet`, and `pointSetDensity_rationalLinearSet` (`RationalLinear.lean`) with the intended collinearity bound $(p \cdot n) / q$, requiring $1 \le p$ (excluding the degenerate $p = 0$ case where the density denominator vanishes), omitting the redundant coprimality hypothesis $\gcd(p, q) = 1$, and generalizing $p/q < 1$ to $p \le q$.

### 3. Claim 2.6: Missing $n$ Factor in Eq. (2.1)

- **Source location**: `toarxiv.tex`, line 362 (Claim 2.6, Eq. (2.1), `arXiv:2606.02843v1`).
- **Discrepancy**: Eq. (2.1) prints $\liminf_{n\to\infty} \frac{|S \cap [1, n]^2|}{c \cdot n} = 1$, omitting a factor of $n$ in the denominator relative to $k(n) \cdot n = c n^2$ (Definition 1.1 and Theorem 1.4).
- **Counterexample (`ErrataCounterexamples.lean`)**: For any $c > 0$ and any set $S$ attaining the intended density $1$ for $k(n) = c n$, the literal ratio $|S \cap [1, n]^2| / (c \cdot n)$ diverges to $+\infty$ (`tendsto_literalRatio_atTop_of_pointSetDensity_eq_one`, `liminf_literalRatio_ne_one_of_pointSetDensity_eq_one`).
- **Repair**: Formalized in `exists_multiscale_linear_set` and `exists_linear_set` (`IrrationalLinear.lean`) with the intended denominator $k(n) \cdot n = c n^2$ (`pointSetDensity S (fun n ↦ c * n) = 1`).

### 4. Proof of Claim 2.6: Raw Base-10 Digit Truncations at Zero Digits

- **Source location**: `toarxiv.tex`, lines 368 and 438–448 (proof of Claim 2.6, `arXiv:2606.02843v1`).
- **Discrepancy**: The proof defines $c_k$ as the truncation of $c$ after $k$ base-$10$ fractional digits (`base10Truncation`) and invokes $c_k > 0$ and $c_k > c_{k-1}$ to obtain strictly improving rational densities across stages. Whenever the $k$th decimal digit of $c$ is $0$, $c_k = c_{k-1}$ (and $c_1 = 0$ when the first decimal digit is $0$).
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - For $c = \frac{3}{10} + \frac{\sqrt{2}}{10^5} \in (0, 1)$, $c$ is irrational and $c_1 = c_2 = \frac{3}{10}$, refuting $c_1 < c_2$ (`base10Truncation_stagnation_counterexample`).
  - For $c = \frac{\sqrt{2}}{100} \in (0, 1)$, $c$ is irrational and $c_1 = 0$, refuting $c_1 > 0$ (`base10Truncation_zero_counterexample`).
- **Repair**: Using any strictly increasing sequence of positive rational approximations $(c_k)_{k \ge 1}$ with $0 < c_k < c$ and $c_k \to c$ restores Lemma 2.7, Lemma 2.9, and Claim 2.6 for every $c \in (0, 1)$ (`exists_multiscale_linear_set` in `IrrationalLinear.lean`).
