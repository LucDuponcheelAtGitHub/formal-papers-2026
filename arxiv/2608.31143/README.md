# On the problem of assigning multiple interceptors over multiple aerial threats

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Liang Hong**, *"On the problem of assigning multiple interceptors over multiple aerial threats"*, `arXiv:2608.31143v1`.

## Formalization Notes

All theorem and lemma statements in the compiled preprint **Liang Hong**, *"On the problem of assigning multiple interceptors over multiple aerial threats"*, `arXiv:2608.31143v1` (`DefenseMultipleTargets_v1.0.tex`), hold unconditionally under their stated hypotheses. We record below one typographical omission of scaling constants in an intermediate proof display in Section 2.2.

---

### 1. Proof of Theorem 2.5 (`thm:optimal2`): Omitted Scaling Factor $m$ and Root Exponent $1/m$ in the Displayed AM–GM Step

- **Source location**: `DefenseMultipleTargets_v1.0.tex`, Section 2.2, Proof of Theorem 2.5 (`thm:optimal2`), lines 335–340 (`arXiv:2608.31143v1`).
- **Source passage**: After ordering the threats so that $X_{m+1} = \dots = X_n = 1$ (since at least $n - m$ threats receive zero interceptors when $m < n$), the proof invokes the arithmetic–geometric mean inequality on the first $m$ threats in the form
  $$\mathsf{E}[X_S] = \mathsf{E}[X_1] + \dots + \mathsf{E}[X_m] + (n - m) \ge \mathsf{E}[X_1] \times \dots \times \mathsf{E}[X_m] + (n - m),$$
  and states that the displayed inequality is an equality if and only if $\mathsf{E}[X_1] = \mathsf{E}[X_2] = \dots = \mathsf{E}[X_m]$, i.e. $(1 - p)^{m_1} = \dots = (1 - p)^{m_m}$ (equivalently, $m_1 = \dots = m_m = 1$).
- **Note**: In the standard $m$-variable arithmetic–geometric mean inequality $\frac{1}{m}\sum_{i=1}^m a_i \ge (\prod_{i=1}^m a_i)^{1/m}$, multiplying through by $m$ requires both the prefactor $m$ and the $1/m$-th root on the product:
  $$\sum_{i=1}^m \mathsf{E}[X_i] \ge m \left(\prod_{i=1}^m \mathsf{E}[X_i]\right)^{1/m}.$$
  Without the prefactor $m$ and exponent $1/m$, the unscaled inequality $\sum_{i=1}^m (1 - p)^{m_i} \ge \prod_{i=1}^m (1 - p)^{m_i} = (1 - p)^m$ is numerically true (since even a single summand $(1 - p)^{m_1}$ satisfies $(1 - p)^{m_1} \ge (1 - p)^m$ for $m_1 \le m$), so it does not pin down the sharp minimum $m(1 - p)$, and equality never holds for any engagement satisfying the standing assumptions $2 \le m < n$ and $0 < p < 1$. In particular, at $m_1 = \dots = m_m = 1$ the left-hand side equals $m(1 - p) + (n - m) = n - mp$ whereas the unscaled right-hand side equals $(1 - p)^m + (n - m)$.
- **Standing-assumption-compliant Lean counterexample & universal strictness**: In `Papers.arxiv_2608_31143.DeficitRegime`:
  - `Papers.arxiv_2608_31143.unscaled_product_equality_counterexample` instantiates the concrete salvo engagement $m = 2$, $n = 3$, $p = 1/2$ (satisfying $2 \le m < n$ and $0 < p < 1$) on the canonical balanced assignment `evenAssignment 2 3`, where threats $0$ and $1$ each receive $1$ interceptor ($\mathsf{E}[X_0] = \mathsf{E}[X_1] = 1/2$) and threat $2$ receives $0$ interceptors ($\mathsf{E}[X_2] = 1$), giving $\mathsf{E}[X_A] = 2$ while the unscaled display evaluates to $(1/2)(1/2) + (3 - 2) = 5/4 \ne 2$.
  - `Papers.arxiv_2608_31143.unscaled_product_lt_sum_of_ge_two` proves that for every $m \ge 2$, $0 < p < 1$, and nonnegative integer tuple $(c_1, \dots, c_m)$ with $\sum_{i=1}^m c_i = m$, the strict inequality $\prod_{i=1}^m (1 - p)^{c_i} < \sum_{i=1}^m (1 - p)^{c_i}$ holds.
- **Amended proof step and theorem verification**:
  - `Papers.arxiv_2608_31143.repaired_amgm_deficit_bound` restores the factor $m$ and root exponent $1/m$, proving that $m\bigl(\prod_{i=1}^m (1 - p)^{c_i}\bigr)^{1/m} + (n - m) = n - mp \le \sum_{i=1}^m (1 - p)^{c_i} + (n - m)$, with equality if and only if $c_i = 1$ for every $i$.
  - Theorem 2.5 (`thm:optimal2`) itself is proved in full generality over all randomized and deterministic salvo strategies in `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_of_lt`, `Papers.arxiv_2608_31143.isLeast_expectedMissed_of_lt`, and `Papers.arxiv_2608_31143.expectedMissed_eq_expectedMissedA_iff_of_lt`.

## Source & Attribution

- **Title**: On the problem of assigning multiple interceptors over multiple aerial threats
- **Author**: Liang Hong
- **Copyright**: Copyright © 2026 Liang Hong (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2608.31143v1 (formalized version: `arXiv:2608.31143v1`, submitted 2026-08-31, `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source preprint is provided on an "as-is" and "as-available" basis without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2608.31143.lean` and `Papers/arxiv-2608.31143/*.lean`, together with `Papers/arxiv-2608.31143/README.md`, are an AI-generated formalization adapted from the source preprint `arXiv:2608.31143v1`, translating and formalizing the mathematical definitions, equations, theorems, worked numerical examples, and proofs in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

This formalization covers all definitions, equations, lemmas, theorems, and worked numerical examples in the compiled preprint `arXiv:2608.31143v1` (`DefenseMultipleTargets_v1.0.tex`). Every declaration is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no external megatheorem axioms or open-conjecture hypotheses are used.

The paper studies a single-salvo defense engagement without shoot-look-shoot feedback in which $m \ge 2$ identical interceptors, each neutralizing its targeted threat independently with probability $0 < p < 1$, are assigned across $n \ge 2$ identical aerial threats:

1. **Probabilistic Salvo Model**: Deterministic assignments $\alpha : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$, randomized salvo strategies $\sigma : \mathrm{PMF}(\mathrm{Fin}\,m \to \mathrm{Fin}\,n)$, independent $m$-shot Bernoulli hit vectors, single-threat penetration indicators $X_i \sim \mathsf{Ber}((1 - p)^{m_i})$, total missed threats $X_S = \sum_{i=1}^n X_i$, and Bochner expectations $\mathsf{E}[X_S]$ over discrete probability spaces, together with a pushforward identification of the shot-count vector under uniform random assignment (Strategy B) with the symmetric multinomial distribution.
2. **Closed-Form Mean Formulas**: Rigorous probabilistic derivation of $\mathsf{E}[X_A] = (n - r)(1 - p)^k + r(1 - p)^{k+1}$ (for $m = nk + r$ with $k \ge 1$ and $0 \le r < n$), $\mathsf{E}[X_A] = n - mp$ (for $m \le n$), and $\mathsf{E}[X_B] = n(1 - p/n)^m$ across all salvo sizes.
3. **Efficiency Comparison ($\mathsf{E}[X_A] \le \mathsf{E}[X_B]$) and Worked Benchmarks**: Non-strict and strict superiority of even spreading (Strategy A) over uniform random assignment (Strategy B) in both the interceptor-surplus regime ($m \ge n \ge 2$) and the interceptor-deficit regime ($2 \le m < n$), unit-interval bounds on the per-threat gain $D = \mathsf{E}[X_B]/n - \mathsf{E}[X_A]/n$, and certified rational bounds for Example 1 ($p = 0.8, n = 10, k = 2, r = 1$) and Example 2 ($p = 0.9, m = 18, n = 20$).
4. **Global Optimality and Equality Rigidity of Strategy A**: Proof via separable discrete convexity of $c \mapsto (1 - p)^c$ and Robin-Hood balancing moves that Strategy A minimizes $\mathsf{E}[X_\sigma]$ over all deterministic and randomized salvo strategies in both $m \ge n$ and $m < n$, with equality if and only if every assignment in the support of $\sigma$ has balanced per-threat shot counts (equivalently, is injective when $m < n$).

## Section-to-Module Mapping

| Paper Section (`arXiv:2608.31143v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Reusable fixed-sum discrete convexity foundations | `PaperLib.Order.Monotone.DiscreteConvex` | `IsBalancedFin.sum_map`, `IsStrictBalancingMonotone`, `IsDiscreteConvex`, `IsStrictDiscreteConvex`, `IsDiscreteConvex.sum_le_of_isBalancedFin`, `IsStrictDiscreteConvex.sum_eq_iff_isBalancedFin`, `isStrictDiscreteConvex_pow` |
| §1 Introduction & Eq. `(1)` (`eq:mean`) | `Papers.arxiv_2608_31143.Model` | `bernoulliHitPMF`, `salvoHitsPMF`, `shotCounts`, `evenAssignment`, `evenSalvoPMF`, `randomSalvoPMF`, `map_shotCounts_randomSalvoPMF_eq_multinomialMeasure`, `threatMissedInd`, `missedThreatsCount`, `salvoOutcomePMF`, `expectedMissed`, `expectedMissedA`, `expectedMissedB`, `expectedMissedA_eq_of_div_mod`, `expectedMissedB_eq`, `efficiencyGain` |
| §2 Lemma 1 (Bernoulli's inequality) | `Papers.arxiv_2608_31143.SurplusRegime` | `bernoulli_inequality`, `strict_bernoulli_inequality` |
| §2.1 When $m \ge n$ (Theorem 2.1 `thm:comparison`, Example 1 `ex1`, Theorem 2.2 `thm:optimal`) | `Papers.arxiv_2608_31143.SurplusRegime` | `expectedMissedA_le_expectedMissedB_of_ge`, `expectedMissedA_lt_expectedMissedB_of_ge`, `efficiencyGain_mem_Icc_of_ge`, `example1_numerical_bounds`, `zero_shot_transfer_diff_neg`, `gap_two_transfer_diff_neg`, `expectedMissedA_le_expectedMissed_of_ge`, `isLeast_expectedMissed_of_ge`, `expectedMissed_eq_expectedMissedA_iff_of_ge` |
| §2.2 When $m < n$ (Theorem 2.3 `thm:mean2`, Eq. `(2)` `eq:mean2`, Theorem 2.4, Example 2, Theorem 2.5 `thm:optimal2`) | `Papers.arxiv_2608_31143.DeficitRegime` | `expectedMissedA_and_expectedMissedB_eq_of_lt`, `expectedMissedA_le_expectedMissedB_of_lt`, `expectedMissedA_lt_expectedMissedB_of_lt`, `efficiencyGain_mem_Icc_of_lt`, `example2_numerical_bounds`, `expectedMissedA_le_expectedMissed_of_lt`, `isLeast_expectedMissed_of_lt`, `expectedMissed_eq_expectedMissedA_iff_of_lt`, `repaired_amgm_deficit_bound` |
| Top-level umbrella & unified full-range theorems ($m \ge 2, n \ge 2$) | `Papers.arxiv_2608_31143` | `expectedMissedA_le_expectedMissedB`, `expectedMissedA_lt_expectedMissedB`, `expectedMissedA_le_expectedMissed`, `isLeast_expectedMissed`, `expectedMissed_eq_expectedMissedA_iff` |
