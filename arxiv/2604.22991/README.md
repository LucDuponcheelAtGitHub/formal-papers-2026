# Optimal Strategies in the All-Heads Coin Game (`arXiv:2604.22991`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Peter Pfaffelhuber, *"Optimal strategies in the all-heads coin game"*, `arXiv:2604.22991` (`manuscript.tex`).

## Formalization Notes

None; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *Optimal strategies in the all-heads coin game*
- **Author(s)**: Peter Pfaffelhuber
- **Copyright**: Copyright © 2026 Peter Pfaffelhuber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.22991 (`arXiv:2604.22991v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, theorem, proposition, lemma, corollary, example, and remark in Sections 1–5 of `manuscript.tex` is proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero external axioms:

- **Markov Decision Process, Bellman Equation, and Fair Coin (`Game.lean`)**: Formalizes Markov policies (`Policy`), policy winning probabilities (`policyWinProb`), the Bellman recursion (`optWinProb`), strategies **One** and **All** (`Policy.one`, `Policy.all`, `strategyOneWinProb`, `strategyAllWinProb`), Bellman upper bound and attainment (`policyWinProb_le_optWinProb`, `exists_optimal_policy`), fair-coin ($p = 1/2$) optimality for all immediate-win-accepting policies (`optWinProb_half`, `policyWinProb_half`), and strict suboptimality when refusing the immediate win (`policyWinProb_half_lt_of_refuse`).
- **Above the Fair Coin $p > 1/2$ (`AboveHalf.lean`)**: Proves by joint induction on $n \ge 2$ that $n \mapsto w_{n,p}$ is strictly increasing for $n \ge 1$, satisfies $w_{n-1,p} < p^n / (p^n + q^n)$, and is attained by strategy **One** (`above_half_joint`), establishes the linear recursion (`optWinProb_linear_rec_above`), and proves existence, bounds $p \le W(p) < 1$, geometric convergence rate, and the explicit infinite-product/series formula for $W(p) = \lim_{n \to \infty} w_{n,p}$ (`tendsto_optWinProb_above`, `le_aboveLimit_above`, `aboveLimit_lt_one_above`, `aboveLimit_geometric_rate`) via Tannery's theorem.
- **Deficit & First-Order Perturbation Near $p = 1/2$ (`Deficit.lean`)**: Defines the deficit $\Delta_{n,p} = 1/2 - w_{n,p}$ (`deficit`), derives its Bellman recursion and strict signs for $p < 1/2$ and $p > 1/2$ (`deficit_rec`, `deficit_pos_of_lt_half`, `deficit_neg_of_gt_half`), defines the exact rational/real first-order perturbation coefficients $c_n$ (`firstOrderCoeffRat`, `firstOrderCoeff`), proves $\Delta_{n, 1/2 - \delta} = c_n \delta + O(\delta^2)$ as $\delta \to 0^+$ (`deficit_first_order_bound`, `deficit_first_order`), and verifies the exact values $c_1, \dots, c_6$.
- **Suffix-Minimum Collapse and Linear Recurrence (`PerturbationRecurrence.lean`)**: Establishes the algebraic identity $A_n - \frac{27}{16} B_n = -\frac{3(n^2 - 15n + 36)}{32 \cdot 2^n}$ (`linearRecA_sub_mul_linearRecB`), the exact tail sums for $n \ge 13$ (`B_tail_bound`, `sum_sq_div_two_pow_tail`, `delta_tail_bound`), the cumulative residual inequality (`cum_eps_bound`), the $n = 12$ rational buffer (`firstOrderCoeff_twelve_buffer`), and the four coupled inductive claims: suffix-minimum collapse (`firstOrderCoeff_collapse`), lower bound $c_n \ge 27/16$ for $n \ge 4$ (`firstOrderCoeff_ge`), strict decrease from $n = 5$ (`firstOrderCoeff_strictAnti`), and linear recursion $c_n = A_n + (1 - B_n) c_{n-1}$ for $n \ge 7$ (`firstOrderCoeff_linear_rec`).
- **Perturbation Limit, First-Order Shape, and Non-Perturbative Extrema (`PerturbationLimit.lean`)**: Proves existence and bounds $27/16 \le L \le 3555/2048$ for $L = \lim_{n \to \infty} c_n$ (`tendsto_firstOrderCoeff`, `belowLimit_bounds`), derives the explicit series/product representation for every $n_0 \ge 7$ (`belowLimit_eq_formula`), $O(n^3 / 2^n)$ decay, and geometric convergence rate (`belowLimit_prod_geometric_rate`, `belowLimit_series_geometric_rate`), certifies all 20 decimal places $1.70347176087173673645 < L < 1.70347176087173673646$ (`belowLimit_approx`), establishes the first-order shape near $p = 1/2$ with unique first-order local minimum at $n = 5$ (`optWinProb_gap_first_order`, `optWinProb_local_min_at_five`, `optWinProb_unique_min_on_Icc`, `optWinProb_eventually_increasing_first_order`, `optWinProb_no_first_order_local_max`), and verifies the non-perturbative local extrema at $p = 0.42$ ($n = 9$), $p = 0.45$ ($n = 15$), and $p = 0.49$ ($n = 5$) via exact rational arithmetic.
- **Expository scope note**: Section 6 is an informal discussion of numerical observations and open questions with no formal theorems.

## Section-to-Module Mapping

| Source section (`manuscript.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Section 1: Introduction | `Game.lean` | `Policy`, `Policy.one`, `Policy.all`, `policyWinProb`, `optWinProb`, `strategyOneWinProb`, `strategyAllWinProb`, `policyWinProb_one`, `policyWinProb_all`, `policyWinProb_le_optWinProb`, `exists_optimal_policy` |
| Section 2: Fair coin | `Game.lean` | `sum_choose_half_pow`, `optWinProb_half`, `policyWinProb_half`, `strategyOneWinProb_half`, `strategyAllWinProb_half`, `policyWinProb_half_le`, `policyWinProb_half_lt_of_refuse`, `Policy.refuseAt` |
| Section 3: Above the fair coin | `AboveHalf.lean` | `optWinProb_lt_succ_above`, `optWinProb_strictMono_above`, `optWinProb_lt_ratio_above`, `optWinProb_eq_strategyOne_above`, `above_half_joint`, `optWinProb_linear_rec_above`, `aboveLimit`, `tendsto_optWinProb_above`, `le_aboveLimit_above`, `aboveLimit_lt_one_above`, `aboveLimit_geometric_rate` |
| Section 4.1–4.2: Deficit & first-order expansion | `Deficit.lean` | `deficit`, `deficit_zero`, `deficit_one`, `deficit_half`, `deficit_rec`, `deficit_pos_of_lt_half`, `deficit_neg_of_gt_half`, `firstOrderCoeffRat`, `firstOrderCoeff`, `deficit_first_order_bound`, `deficit_first_order`, `firstOrderCoeff_two`–`firstOrderCoeff_six`, `firstOrderCoeff_small_chain` |
| Section 4.3: Collapse & linear recursion | `PerturbationRecurrence.lean` | `linearRecA`, `linearRecB`, `linearRecA_sub_mul_linearRecB`, `B_tail_bound`, `sum_sq_div_two_pow_tail`, `delta_tail_bound`, `cum_eps_bound`, `firstOrderCoeff_twelve_buffer`, `firstOrderCoeff_collapse`, `firstOrderCoeff_ge`, `firstOrderCoeff_strictAnti`, `firstOrderCoeff_linear_rec` |
| Section 4.4–4.5 & Section 5: Limit, shape & local extrema | `PerturbationLimit.lean` | `belowLimit`, `tendsto_firstOrderCoeff`, `belowLimit_bounds`, `belowLimit_eq_formula`, `belowLimit_prod_geometric_rate`, `belowLimit_series_geometric_rate`, `belowLimit_approx`, `optWinProb_gap_first_order`, `optWinProb_local_min_at_five`, `optWinProb_eventually_increasing_first_order`, `optWinProb_local_max_at_nine_p42`, `optWinProb_local_max_at_fifteen_p45`, `optWinProb_local_min_at_five_p49` |
