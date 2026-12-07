# An Extension of the Collatz Conjecture modulo $2^p+2^q$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Abderrahman Bouhamidi, *"An Extension of the Collatz Conjecture modulo $2^p+2^q$"* (`arXiv:2601.06208v1`), verified under standard Lean axioms.

## Formalization Notes

All references below are to the compiled source `Bouhamidi_ArXiv.tex` (`arXiv:2601.06208v1`). Each discrepancy is accompanied by a compiling formal witness in [`VerificationAndGraphs.lean`](Papers/arxiv_2601_06208/VerificationAndGraphs.lean).

1. **Positivity condition for $\kappa_0 = -1$ (Section 1, Eq. (5), lines 177–180)**:
   - *Statement in source*: The paper states that $\alpha + \kappa_0 \beta > (\kappa_0 - 1)/2$ and $d \mid (\alpha + \kappa_0 \beta)$ is both necessary and sufficient for $T$ to map $\{1, 2, \ldots\}$ into $\{1, 2, \ldots\}$ under the standing assumptions $\alpha > d \ge 2$, $\beta \in \mathbb{Z}$, $\kappa_0 \in \{+1, -1\}$, $d \nmid \alpha$, and $d \nmid \beta$.
   - *Discrepancy & repair*: While the condition is necessary and sufficient for $d \mid (\alpha n + \beta [\kappa_0 n]_d)$ and suffices for $T(n) \ge 1$ when $\kappa_0 = +1$, for $\kappa_0 = -1$ and $\beta < 0$ the numerator at $n = 1$ (where $[-1]_d = d - 1$) is $\alpha + (d - 1)\beta$, which can be non-positive. For example, $(d, \alpha, \beta)_{\kappa_0} = (3, 4, -2)_{-1}$ satisfies all standing conditions ($d = 3 \ge 2$, $\alpha = 4 > 3$, $3 \nmid 4$, $3 \nmid (-2)$, $\alpha + \kappa_0 \beta = 6 > -1$, and $3 \mid 6$), yet $T(1) = (4 \cdot 1 + (-2)[-1]_3)/3 = 0 \notin \{1, 2, 3, \ldots\}$ (`erratum1_counterexample`), and $(3, 4, -5)_{-1}$ likewise violates Theorem 3.1 Eq. (18) (`theorem3_1_without_mapsPosToPos_counterexample`). The exact necessary and sufficient condition is $\kappa_0 = +1$ or $\alpha + (d - 1)\beta > 0$ (`CollatzTriplet.mapsPosToPos_iff`), satisfied non-vacuously for $\kappa_0 = -1$ e.g. by $(3, 4, 1)_{-1}$ (`mapsPosToPos_neg_one_witness`). Meanwhile, Algorithm 2 (`CollatzTriplet.mem_backwardStep_iff` and `CollatzTriplet.backwardEdge_iff_mem_backwardStep`) holds unconditionally for every `CollatzTriplet` ($m, n \ge 1$) without requiring `MapsPosToPos`.

2. **Truncated cycle display in Example 2.1 (Section 2.1, line 268)**:
   - *Statement in source*: For $(d, \alpha, \beta)_+ = (12, 14, 10)_+$, Example 2.1 displays the second cycle of length $6$ as $\Omega(4) = 4 \to 8 \to 16 \to 22 \to 4$.
   - *Discrepancy & repair*: Under $(12, 14, 10)_+$, $T(22) = (14 \cdot 22 + 10 \cdot 10)/12 = 34 \neq 4$ (`erratum2_counterexample`), followed by $T(34) = 48$ and $T(48) = 4$. The complete $6$-cycle is $\Omega(4) = (4 \to 8 \to 16 \to 22 \to 34 \to 48 \to 4)$ (`triplet_12_14_10_isCycle_four`).

3. **Typographical parameter and label errors for $(p, q) = (5, 2)$ (Section 2.2, Conjecture 2.1(2)(b), lines 324–325)**:
   - *Statement in source*: For $(p, q) = (5, 2)$, line 324 writes the triplet as $(36, 40, 30)_+$ and labels both cycle minima as $\omega^{(1)}_{5,2} = 76200$ and $\omega^{(1)}_{5,2} = 87176$.
   - *Discrepancy & repair*: Evaluating $(2^p + 2^q, 2^p + 2^{q+1}, 2^p)_+$ at $(p, q) = (5, 2)$ gives $(36, 40, 32)_+$, whereas $(36, 40, 30)$ does not satisfy $36 \mid (40 + 30) = 70$ (`erratum3_counterexample`). The second cycle minimum is $\omega^{(2)}_{5,2} = 87176$ (`exceptionalCycle1_5_2_isCycle`, `exceptionalCycle2_5_2_isCycle`).

4. **Typographical triplet digits for $(p, q) = (25, 0)$ (Section 2.2, Example 2.2(4), line 421)**:
   - *Statement in source*: Line 421 writes the triplet for $(p, q) = (25, 0)$ as $(33445533, 33445534, 33445532)_+$, while Eq. (15) immediately below uses $d = 33554433$ and line 457 states $2^{25} = 33554432$.
   - *Discrepancy & repair*: Since $2^{25} = 33554432$, the triplet $(2^{25} + 1, 2^{25} + 2, 2^{25})_+$ is $(33554433, 33554434, 33554432)_+$ (`erratum4_counterexample`, `twoPowSumTriplet_25_zero_facts`).

5. **Early-cycle-hit guard in additive total stopping time identities (Section 3, Theorems 3.1, 3.2, and 3.3, Eqs. (20), (22), (26), and (27), lines 548, 589, 639, and 643)**:
   - *Statement in source*: Theorems 3.1–3.3 state unconditionally that $\sigma_\infty(m) = \sigma_\infty(T^{(k)}(m)) + k$, where $\sigma_\infty(x)$ is defined (line 522) as the *smallest* integer $j \ge 0$ such that $T^{(j)}(x) \in \{\omega_1, \ldots, \omega_{c_0}\}$.
   - *Discrepancy & repair*: When $T^{(j)}(m)$ enters $\{\omega_1, \ldots, \omega_{c_0}\}$ at an intermediate step $j < k$, $\sigma_\infty(m) = j < k \le \sigma_\infty(T^{(k)}(m)) + k$:
     - For Theorem 3.1 (Eq. (20)), taking $(3, 4, 2)_+$ with $a = 4, k = 1, n = 2$ gives $m = 4 \cdot 3^1 + 2 = 14 \in \{\omega_1, \omega_2\} = \{2, 14\}$, so $\sigma_\infty(14) = 0 \neq \sigma_\infty(20) + 1$ (`erratum5_theorem3_1_counterexample`).
     - For Theorem 3.2 (Eq. (22)), taking $(3, 5, 4)_+$ ($\alpha + \kappa_0 \beta = 9 = 3^2$, $\nu_0 = 2$) with $a = 5, k = 1, r = 1$ gives $m = 5 \cdot 3^1 + 1 = 16 \in \mathrm{cycleMinima}$, so $\sigma_\infty(16) = 0 \neq \sigma_\infty(28) + 1$ (`erratum5_theorem3_2_counterexample`).
     - For Theorem 3.3 (Eq. (26)), taking $(2, 3, -1)_+$ ($\alpha = d + 1$, $\beta = -\kappa_0$) with $a = 2, k = 1, r = 1$ gives $m = 2 \cdot 2^1 + 1 = 5 \in \mathrm{cycleMinima}$, so $\sigma_\infty(5) = 0 \neq \sigma_\infty(7) + 1$ (`erratum5_theorem3_3_counterexample`).
   - Adding the no-early-hit condition $\forall j < k,\; T^{(j)}(m) \notin \{\omega_1, \ldots, \omega_{c_0}\}$ makes all four stopping-time identities hold (`totalStoppingTime_mul_pow_add`, `totalStoppingTime_prime_power_sum`, `totalStoppingTime_d_add_one`, `totalStoppingTime_d_add_one_two_d_sub_one`), and when every cycle minimum satisfies $\omega \le d$ the condition holds automatically (`totalStoppingTime_mul_pow_add_of_cycleMinima_le_d`).

6. **Implicit domain guard $1 \le a d^k + \kappa_0 r$ at $k = 0$, $\kappa_0 = -1$ (Section 3, Theorem 3.3, Eqs. (24) and (26), lines 625–640)**:
   - *Statement in source*: Theorem 3.3 states Eqs. (24) and (26) for all $a \ge 1$, $1 \le r \le d - 1$, and $k \ge 0$, without repeating the positivity requirement $a d^k + \kappa_0 r \ge 1$ that appears in Theorem 3.2 (line 587).
   - *Discrepancy & repair*: When $k = 0$ and $\kappa_0 = -1$, $a d^0 + (-1) r = a - r \le 0$ whenever $a \le r$ (for instance, for $(3, 4, 1)_{-1}$ with $a = 1, r = 2$, $1 \cdot 3^0 + (-1) \cdot 2 = -1 < 1$, formalized in `theorem3_3_k0_domain_witness`), placing $a d^k + \kappa_0 r$ outside $\mathbb{N}_{\ge 1}$. The formalization guards `Int.toNat` in `CollatzTriplet.step_iterate_d_add_one` and `CollatzTriplet.totalStoppingTime_d_add_one` with `1 ≤ (a : ℤ) * (t.d : ℤ) ^ k + t.κ₀ * (r : ℤ)`, and proves `CollatzTriplet.step_iterate_d_add_one_of_pos` and `CollatzTriplet.totalStoppingTime_d_add_one_of_pos` showing that for $k \ge 1$ this domain guard holds automatically.

## Source & Attribution

- **Title**: *An Extension of the Collatz Conjecture modulo $2^p+2^q$*
- **Author(s)**: Abderrahman Bouhamidi
- **Copyright**: Copyright © 2026 Abderrahman Bouhamidi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06208 (`arXiv:2601.06208v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- The five open conjectures from the source paper—`ModTenCollatzConjecture` (Conjecture 1.1), `ClassicalCollatzTripletConjecture` (Conjecture 1.2), `ModTenTripletConjecture` (Conjecture 1.3), `MainConjecture2p2q` (Conjecture 2.1), and `MainConjecture2p` (Conjecture 2.2)—are defined as explicit `Prop` predicates in `Basic.lean` and `TwoPowExtension.lean`, never assumed globally or as axioms.
- Theorems relating these conjectures (`classicalCollatzTripletConjecture_of_mainConjecture2p2q`, `modTenTripletConjecture_of_mainConjecture2p2q`, `mainConjecture2p_of_mainConjecture2p2q`, and `modTenTripletConjecture_of_strict_descent`) take the relevant `Prop` hypothesis explicitly and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- All proved theorems, cycle verifications, equivalences, conditional implications between conjectures, and algorithm correctness proofs in this formalization are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical runtime measurements and large-range numerical tables reported in Section 4 (`n_max = 10^7`, `n <= 6.5 * 10^9`, and Table 1 values) are represented via the formal bounded verification functions (`verifyTwoPowSumBounded`, `verifyTwoPowSumRangeBounded`, `maxTotalStoppingTime`) and their soundness proofs rather than large-scale external computation.

## Module Overview

- [`Basic.lean`](Papers/arxiv_2601_06208/Basic.lean): General Collatz-like parameter triplets $(d, \alpha, \beta)_{\kappa_0}$ (`CollatzTriplet`), the generalized operator `CollatzTriplet.step`, trajectories, cycles, admissibility levels (`IsAdmissible`, `IsWeaklyAdmissible`, `IsStronglyAdmissible`, `HasOrder`), equivalence of $(2, 3, 1)_+$ with `Nat.CollatzConjecture`, and the modulo-$10$ triplet $(10, 12, 8)_+$ (Section 1).
- [`TwoPowExtension.lean`](Papers/arxiv_2601_06208/TwoPowExtension.lean): The multiplicative family $d = 2^q d'$ (`twoPowMulTriplet`, trivial cycle of length $d' + q$, Example 2.1), the additive two-power family $d = 2^p + 2^q$ (`twoPowSumTriplet`, trivial cycle $\Omega(2^{p-q})$ of length $2^{p-q} + q + 1$, unconditional cycle proofs for all nine non-trivial cycles in the exceptional set $\mathbb{E}$, Conjecture 2.1, Example 2.2), and the equal-exponent family $p = q$ (`equalPowTriplet`, Conjecture 2.2, Example 2.3) (Section 2).
- [`StoppingTimeFormulas.lean`](Papers/arxiv_2601_06208/StoppingTimeFormulas.lean): Cycle minima (`cycleMinima`), total stopping time $\sigma_\infty : \mathbb{N} \to \mathrm{WithTop}\ \mathbb{N}$ (`totalStoppingTime`), non-divisibility counters $s(n)$ and $s_k(n)$, positivity invariance `MapsPosToPos`, and the forward-iteration and stopping-time formulas (Theorems 3.1, 3.2, and 3.3) (Section 3).
- [`VerificationAndGraphs.lean`](Papers/arxiv_2601_06208/VerificationAndGraphs.lean): Bounded verification algorithm (`verifyTwoPowSumBounded`, `verifyTwoPowSumRangeBounded`, `verifyTwoPowSumBounded_sound`), maximum stopping time (`maxTotalStoppingTime`), well-founded strict-descent convergence sufficiency (`exists_mem_of_strict_descent`, `modTenTripletConjecture_of_strict_descent`), backward mapping $T^{-1}(n)$ (`backwardStep`, `mem_backwardStep_iff`), inverse-graph orbit characterization (`isStronglyAdmissible_iff_forall_mem_backwardOrbit`), and compiling discrepancy witnesses for `## Formalization Notes` (Section 4).
