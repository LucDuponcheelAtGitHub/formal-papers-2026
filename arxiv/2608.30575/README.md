# A Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue Points

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ushangi Goginava**, *"A Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue Points"* (`arXiv:2608.30575v1`).

## Source & Attribution

- **Title**: *A Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue Points*
- **Author**: Ushangi Goginava (Department of Mathematical Sciences, United Arab Emirates University)
- **Copyright**: Copyright © 2026 Ushangi Goginava (retained under the license below)
- **Source**: https://arxiv.org/abs/2608.30575 (`arXiv:2608.30575v1`, dated 2026-08-31)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" and "as-available" without warranties or representations of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2608_30575.lean` and `Papers/arxiv_2608_30575/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, theorem statements, and proofs in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Overview & Scope

In 1997, E. S. Belinsky conjectured that for a convex increasing sequence $(a_k)$ of positive integers, the Carleson–Trigub–Zagorodniĭ logarithmic growth condition

$$\sup_{n \ge 1} \frac{\log a_n}{\sqrt{n}} < \infty$$

is necessary and sufficient for the arithmetic means of subsequential Fourier partial sums

$$T_m^a f(x) := \frac{1}{m} \sum_{k=1}^m S_{a_k} f(x)$$

to converge to $f(x)$ as $m \to \infty$ at every Lebesgue point $x$ of every integrable function $f \in L^1(\mathbb{T})$.

Goginava (`arXiv:2608.30575v1`) disproves the sufficiency assertion of Belinsky's conjecture by constructing:
1. A strictly convex increasing sequence $(a_m)_{m \ge 1}$ of positive integers satisfying the polynomial growth bound $a_m \le 7 m^8$ for every $m \ge 1$ (and hence satisfying the Carleson–Trigub–Zagorodniĭ growth condition); and
2. An even integrable function $f \in L^1(\mathbb{T})$ on $\mathbb{T} = \mathrm{AddCircle}(2\pi)$ such that $0$ is a Lebesgue point of $f$, $f(0) = 0$, and

$$\sup_{m \ge 1} \left| \frac{1}{m} \sum_{k=1}^m S_{a_k} f(0) \right| = \infty.$$

**Scope & axioms**: Every definition, intermediate estimate, main theorem, and conjecture refutation in `arXiv:2608.30575v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems, conditional hypotheses, or unformalized sections are used. Periodic Fourier partial sums `AddCircle.circlePartialSum`, Dirichlet kernels `AddCircle.circleDirichletKernel`, normalized Haar measure `AddCircle.haarAddCircle`, and Euclidean open-ball Lebesgue points `Papers.arxiv_2608_30575.IsLebesguePoint` are used directly on canonical carriers.

## Section-to-Module Mapping

| Paper section / step | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1: Introduction, equations `(1.1)`–`(1.2)`, Conjecture 1 | `Papers/arxiv_2608_30575/Defs.lean` | `Papers.arxiv_2608_30575.IsConvexNatSeq`, `Papers.arxiv_2608_30575.IsStrictlyConvexNatSeq`, `Papers.arxiv_2608_30575.IsPosIncreasingNatSeq`, `Papers.arxiv_2608_30575.HasCTZGrowth`, `Papers.arxiv_2608_30575.subseqDirichletKernel`, `Papers.arxiv_2608_30575.subseqCesaroMean`, `Papers.arxiv_2608_30575.IsCircleLebesguePoint`, `Papers.arxiv_2608_30575.preciseRep`, `Papers.arxiv_2608_30575.IsLebesguePoint`, `Papers.arxiv_2608_30575.isLebesguePoint_lift_of_isCircleLebesguePoint`, `Papers.arxiv_2608_30575.BelinskySufficiencyConjecture`, `Papers.arxiv_2608_30575.BelinskyConjecture` |
| Section 2, Steps 1–3: Block-recursive sequence $(a_m)$, strict convexity, and $a_m \le 7m^8$ | `Papers/arxiv_2608_30575/Subsequence.lean` | `Papers.arxiv_2608_30575.blockEnd`, `Papers.arxiv_2608_30575.blockLastVal`, `Papers.arxiv_2608_30575.belinskySeq`, `Papers.arxiv_2608_30575.belinskySeq_block_rec`, `Papers.arxiv_2608_30575.belinskySeq_pos`, `Papers.arxiv_2608_30575.belinskySeq_strictMonoOn`, `Papers.arxiv_2608_30575.belinskySeq_diff_lt`, `Papers.arxiv_2608_30575.belinskySeq_strictlyConvex`, `Papers.arxiv_2608_30575.belinskySeq_blockEnd_le_pow_six`, `Papers.arxiv_2608_30575.belinskySeq_le_seven_mul_pow_eight` |
| Section 2, Step 4 & Step 6 sign selection: Block step functions $u_j$, greedy signs $\varepsilon_j$, $g$, and $f \in L^1(\mathbb{T})$ | `Papers/arxiv_2608_30575/Function.lean` | `Papers.arxiv_2608_30575.vSeq`, `Papers.arxiv_2608_30575.betaSeq`, `Papers.arxiv_2608_30575.rhoSeq`, `Papers.arxiv_2608_30575.centerPoint`, `Papers.arxiv_2608_30575.blockInterval`, `Papers.arxiv_2608_30575.blockFun`, `Papers.arxiv_2608_30575.integral_abs_blockFun_le`, `Papers.arxiv_2608_30575.signChoice`, `Papers.arxiv_2608_30575.partialG`, `Papers.arxiv_2608_30575.limitG`, `Papers.arxiv_2608_30575.belinskyFun`, `Papers.arxiv_2608_30575.belinskyComplexFun`, `Papers.arxiv_2608_30575.integrable_belinskyFun`, `Papers.arxiv_2608_30575.integrable_belinskyComplexFun` |
| Section 2, Step 5: Origin is a Lebesgue point of $f$ with $f(0) = 0$ | `Papers/arxiv_2608_30575/LebesguePoint.lean` | `Papers.arxiv_2608_30575.intervalIntegral_abs_limitG_le_split`, `Papers.arxiv_2608_30575.inv_mul_intervalIntegral_abs_blockFun_le`, `Papers.arxiv_2608_30575.inv_mul_tsum_intervalIntegral_abs_blockFun_le`, `Papers.arxiv_2608_30575.tendsto_inv_mul_intervalIntegral_abs_limitG`, `Papers.arxiv_2608_30575.isCircleLebesguePoint_belinskyComplexFun_zero`, `Papers.arxiv_2608_30575.isLebesguePoint_belinskyFun_zero` |
| Section 2, Step 6: Resonance lower bounds on $Q_{M_{v_j}}$ and divergence of $T_{M_{v_j}}^a f(0)$ | `Papers/arxiv_2608_30575/Divergence.lean` | `Papers.arxiv_2608_30575.subseqDirichletNum`, `Papers.arxiv_2608_30575.subseqCesaroMean_belinskyComplexFun_zero_split`, `Papers.arxiv_2608_30575.abs_intervalIntegral_tail_mul_kernel_le`, `Papers.arxiv_2608_30575.sum_sin_belinskySeq_block_centerPoint`, `Papers.arxiv_2608_30575.one_half_lt_signWeight_mul_subseqDirichletNum`, `Papers.arxiv_2608_30575.two_pow_div_sixteen_le_abs_intervalIntegral_partialG`, `Papers.arxiv_2608_30575.tendsto_norm_subseqCesaroMean_belinskyComplexFun_atTop`, `Papers.arxiv_2608_30575.iSup_enorm_subseqCesaroMean_belinskyComplexFun_eq_top` |
| Section 1, Theorem 1 & disproof of Conjecture 1 | `Papers/arxiv_2608_30575/Main.lean` | `Papers.arxiv_2608_30575.belinsky_counterexample_spec`, `Papers.arxiv_2608_30575.exists_strictlyConvex_subseq_unbounded_cesaroMean`, `Papers.arxiv_2608_30575.exists_strictlyConvex_subseq_unbounded_cesaroMean_real`, `Papers.arxiv_2608_30575.not_belinskySufficiencyConjecture`, `Papers.arxiv_2608_30575.not_belinskyConjecture` |
| Paper umbrella | `Papers/arxiv_2608_30575.lean` | Re-exports all modules above |
