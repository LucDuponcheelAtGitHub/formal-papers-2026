# On the Number of Finite Additive 2-Bases (`arXiv:2605.19449v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization (using standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` only, with no external axiom pillars or conditional conjecture hypotheses) of every definition, lemma, and theorem in Stefan Weltge and Konrad Zyhalko, *On the number of finite additive 2-bases* (`arXiv:2605.19449v2`).

## Formalization Notes

All main theorem and lemma statements in Stefan Weltge and Konrad Zyhalko, *On the number of finite additive 2-bases* (`arXiv:2605.19449v2`, `main.tex`) — Theorem 1.1 and Lemmas 2.1–2.4 — hold verbatim as stated for all integers $n \ge 0$.

We record one minor boundary discrepancy in an intermediate display inequality inside the proof of Lemma 2.3 at $n = 0$:

### 1. Boundary case $n = 0$ in intermediate Equation (2)

- **Source location**: Section 2, proof of Lemma 2.3, Equation (2) (`\label{eqBoundGammaPrime2}`, `main.tex`, lines 114–118 of `arXiv:2605.19449v2`), under the standing Section 2 assumption that $n$ is a non-negative integer (`main.tex`, line 56).
- **Statement in source**: Defining $\Gamma'(n) := \{X \subseteq [n]_0 : |[n]_0 \setminus (X + X)| \le 20\}$ and mapping each $X \in \Gamma'(n)$ to $X \cup ([n]_0 \setminus (X + X)) \in \Gamma(n)$, the proof notes that a single set in $\Gamma(n)$ can be obtained in this way from at most $(n + 1)^{20}$ sets in $\Gamma'(n)$, concluding in Equation (2):
  $$|\Gamma'(n)| \le (n + 1)^{20} \cdot |\Gamma(n)|.$$
- **Discrepancy at $n = 0$**: For $n = 0$, $[0]_0 = \{0\}$. Every subset $X \subseteq \{0\}$ misses at most $1 \le 20$ elements of $\{0\}$ ($|\{0\} \setminus (\emptyset + \emptyset)| = 1$ and $|\{0\} \setminus (\{0\} + \{0\})| = 0$), so $\Gamma'(0) = \{\emptyset, \{0\}\}$ has cardinality $|\Gamma'(0)| = 2$. Meanwhile, $\Gamma(0) = \{\{0\}\}$ has cardinality $|\Gamma(0)| = 1$, and both $X = \emptyset$ (adjoining $1$ element) and $X = \{0\}$ (adjoining $0$ elements) complete to $\{0\}$. Because $(0 + 1)^{20} = 1$ counts the single $20$-tuple $(0, \dots, 0) \in [0]_0^{20}$ (which covers $\{0\}$ while leaving no distinct tuple for the empty adjoined set $\emptyset$), at $n = 0$ we have
  $$|\Gamma'(0)| = 2 > 1 = (0 + 1)^{20} \cdot |\Gamma(0)|.$$
  For every $n \ge 1$, $|[n]_0| = n + 1 \ge 2$, so non-injectivity of tuple-to-set projection on $2$-element subsets leaves room for the empty adjoined set $\emptyset$ and Equation (2) holds verbatim. Moreover, at $n = 0$ the statement of Lemma 2.3 itself holds directly since $|\Gamma(0)| = 1 \ge 1 = 2^0 / (0 + 1)^{20}$.
- **Lean counterexample & sharp formalization** (`Papers/arxiv_2605_19449/ExponentialBound.lean`):
  - Counterexample to Equation (2) at $n = 0$: `Finset.not_card_almostAddTwoBases_le_zero : ¬ #(Finset.almostAddTwoBases 0) ≤ (0 + 1) ^ 20 * #(Finset.addTwoBases 0)`.
  - Sharp Equation (2) for $n \ge 1$: `Finset.card_almostAddTwoBases_le {n : ℕ} (hn : 1 ≤ n) : #(Finset.almostAddTwoBases n) ≤ (n + 1) ^ 20 * #(Finset.addTwoBases n)`.
  - Unmodified Lemma 2.3 for all $n \ge 0$: `Finset.two_pow_div_add_one_pow_le_card_addTwoBases (n : ℕ) : (2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 20 ≤ (#(Finset.addTwoBases n) : ℝ)`.

## Source & Attribution

- **Title**: *On the number of finite additive 2-bases*
- **Authors**: Stefan Weltge, Konrad Zyhalko (Technical University of Munich, Germany)
- **Copyright**: Copyright © 2026 Stefan Weltge, Konrad Zyhalko (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2605.19449 (`arXiv:2605.19449v2`, submitted 2026-05-21, `math.CO`; compiled TeX in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is licensed without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2605_19449/` and `Papers/arxiv_2605_19449.lean`, together with this `README.md`, constitute an AI-generated formalization adapted from the source preprint by translating its mathematical definitions, theorem statements, and proofs into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For a non-negative integer $n$, write $[n]_0 := \{0, 1, \dots, n\}$ (`Finset.Iic n`). A subset $X \subseteq [n]_0$ is an *additive 2-base* for $n$ (`Finset.IsAddTwoBase n X`) if $[n]_0 \subseteq X + X$, where $X + X = \{x + y : x, y \in X\}$ is the pointwise sumset on `Finset ℕ`. Let $\Gamma(n)$ (`Finset.addTwoBases n`) denote the family of all additive 2-bases for $n$.

Marzuola and Miller (2010) proved via complex-analytic methods on numerical sets that $|\Gamma(n)|$ grows exponentially in $n$. Weltge and Zyhalko give a direct, self-contained proof via elementary probabilistic arguments on a uniformly random subset $X$ of $[n]_0$, modeled directly on arbitrary measurable spaces via `ProbabilityTheory.HasLaw X (ProbabilityTheory.uniformOn ↑(Finset.Iic n).powerset) μ`:

1. **Missing-sum probability (`Lemma 2.1`)**: For $k \in [n + 1]_0$, the events $\{i, k - i\} \not\subseteq X$ for $1 \le i \le \lceil k/2 \rceil - 1$ have probability $3/4$ and are mutually independent (`ProbabilityTheory.iIndepSet_uniformOn_powerset_not_subset`), yielding $\mathbb{P}[k \notin X + X] \le (3/4)^{k/2 - 1}$ (`ProbabilityTheory.measureReal_notMem_add_self_le`).
2. **Expected missing elements (`Lemma 2.2`)**: Summing over $k \in [n]_0$ bounds the Bochner expectation $\mathbb{E}[|[n]_0 \setminus (X + X)|] \le \frac{4}{3}(1 - \sqrt{3/4})^{-1} \le 10$ (`ProbabilityTheory.integral_card_sdiff_add_self_le`, paired with unconditional integrability `ProbabilityTheory.integrable_card_sdiff_add_self`).
3. **Polynomial-loss lower bound (`Lemma 2.3`)**: Markov's inequality implies that at least $2^n$ subsets $X \subseteq [n]_0$ miss at most $20$ sums in $[n]_0$ (`Finset.two_pow_le_card_almostAddTwoBases`). Adjoining the missing sums maps every such set into $\Gamma(n)$ with fiber size at most $(n + 1)^{20}$ for $n \ge 1$ (`Finset.card_almostAddTwoBases_le`), giving $|\Gamma(n)| \ge 2^n / (n + 1)^{20}$ for all $n \ge 0$ (`Finset.two_pow_div_add_one_pow_le_card_addTwoBases`).
4. **Exact recurrence (`Lemma 2.4`) and exponential bound (`Theorem 1.1`)**: Partitioning $\Gamma(n + 1)$ by whether $n + 1 \in X$ yields $|\Gamma(n + 1)| = |\Gamma(n)| + |\{X \in \Gamma(n) : n + 1 \in X + X\}|$ (`Finset.card_addTwoBases_succ`). Combining Lemma 2.1 at $k = n + 1$ with Lemma 2.3 controls $1 + \delta(n) := |\Gamma(n + 1)| / |\Gamma(n)| \ge 2 - t(n)$ for the geometrically decaying sequence $t(n) = \frac{4}{\sqrt{3}}(\frac{\sqrt{3}}{2})^n (n + 1)^{20}$, establishing the existence of $\alpha > 0$ with $|\Gamma(n)| \ge \alpha \cdot 2^{n + 1}$ for all $n \ge 0$ (`Finset.exists_pos_mul_two_pow_le_card_addTwoBases`).

Every compiled statement and proof step in `arXiv:2605.19449v2` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See `## Formalization Notes` for a minor boundary note on intermediate inequality `(2)` inside the proof of Lemma 2.3 at $n = 0$.

## Section-to-Module Mapping

| Paper section / item (`arXiv:2605.19449v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1 Definitions of additive 2-base, $\Gamma(n)$, OEIS A066062 values | `Papers/arxiv_2605_19449/Defs.lean` | `Finset.IsAddTwoBase`, `Finset.addTwoBases`, `Finset.isAddTwoBase_iff_isAddBasisOfOrder_two`, `Finset.card_addTwoBases_zero` … `Finset.card_addTwoBases_four` |
| §1 Theorem 1.1 | `Papers/arxiv_2605_19449/ExponentialBound.lean` | `Finset.exists_pos_mul_two_pow_le_card_addTwoBases` |
| §2 Lemma 2.1 | `Papers/arxiv_2605_19449/RandomSubset.lean` | `ProbabilityTheory.measureReal_notMem_add_self_le`, `ProbabilityTheory.uniformOn_powerset_Iic_notMem_add_self_le`, `ProbabilityTheory.iIndepSet_uniformOn_powerset_not_subset` |
| §2 Lemma 2.2 | `Papers/arxiv_2605_19449/RandomSubset.lean` | `ProbabilityTheory.integral_card_sdiff_add_self_le`, `ProbabilityTheory.integrable_card_sdiff_add_self` |
| §2 Lemma 2.3, Eqs. (1)–(2) | `Papers/arxiv_2605_19449/Defs.lean`, `Papers/arxiv_2605_19449/ExponentialBound.lean` | `Finset.almostAddTwoBases`, `Finset.addTwoBaseCompletion`, `Finset.two_pow_le_card_almostAddTwoBases`, `Finset.card_almostAddTwoBases_le`, `Finset.two_pow_div_add_one_pow_le_card_addTwoBases` |
| §2 Lemma 2.4 | `Papers/arxiv_2605_19449/Defs.lean` | `Finset.card_addTwoBases_succ`, `Finset.filter_mem_addTwoBases_succ`, `Finset.filter_notMem_addTwoBases_succ` |
| §2 Proof of Theorem 1.1, Eqs. (3)–(6) | `Papers/arxiv_2605_19449/Defs.lean`, `Papers/arxiv_2605_19449/ExponentialBound.lean` | `Finset.addTwoBasesDelta`, `Finset.card_addTwoBases_succ_real`, `Finset.addTwoBasesDecay`, `Finset.two_sub_addTwoBasesDecay_le_one_add_delta`, `Finset.exists_addTwoBasesDecay_le_and_geometric`, `Finset.card_addTwoBases_div_two_pow_succ_le` |
| Umbrella export | `Papers/arxiv_2605_19449.lean` | Re-exports `Defs`, `RandomSubset`, and `ExponentialBound` |
