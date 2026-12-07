# Exact Online Rank Recycling in Floyd's Uniform Subset Sampler (`arXiv:2607.14302v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, bijections, probabilistic
invariants, expected branch-loss bounds, counterexamples, finite-word bounds, entropy-accounting
identities, and finite-state validation traces from Yingqi Zhang, *"Exact Online Rank Recycling in
Floyd's Uniform Subset Sampler"* (`arXiv:2607.14302v1`).

## Formalization Notes

### Section 7 (`main.tex:603-604`, `arXiv:2607.14302v1`) — Residual modulus in the $n = 6, m = 3$ finite-state validation example

- **Compiled statement**: Immediately after specifying the finite-state validation setup with initial
  modulus $M_0 = n!$ for $n \le 8, 0 \le m \le n$ and proving that each of the $\binom{n}{m}$
  subsets occurs $m!(n - m)!$ times with final residual modulus $m!(n - m)!$
  (`main.tex:592-601`), lines `603-604` write: *"For $n=6$ and $m=3$, for example, each of the 20
  subsets is paired once with every residual value in $[6]$."*
- **Issue**: Under the standing $M_0 = n! = 6! = 720$ setup, the final residual modulus is
  $m!(n - m)! = 3! \cdot 3! = 36$, not $6$, so each of the $20$ subsets is paired once with every
  residual value in $[36]$ (giving $20 \times 36 = 720$ states). The residual range $[6]$ arises
  instead when the initial modulus is $M_0 = P(6, 3) = 120$ (as in Section 3 / Table 1, where
  $120 / \binom{6}{3} = 6$).
- **Formalized counterexample and adjusted formulations** (all in
  `Papers/arxiv-2607.14302/ValidationTrace.lean`, under standard Lean axioms):
  - Counterexample under $M_0 = 6! = 720$:
    `Papers.arxiv_2607_14302.erratum_six_three_factorial_residual_ne_six` proves that the final
    residual modulus is $36 \ne 6$, an explicit initial state $z < 720$ attains residual value $6$,
    and no $3$-subset of $[6]$ has multiplicity $6$.
  - Repair under $M_0 = 6! = 720$ (correct residual set $[36]$):
    `Papers.arxiv_2607_14302.divisibleFloydSample_six_three_multiplicity` and
    `Papers.arxiv_2607_14302.existsUnique_divisibleFloydSample_six_three_720`.
  - Repair for residual set $[6]$ (initial modulus $M_0 = P(6, 3) = 120$):
    `Papers.arxiv_2607_14302.card_divisibleFloydSample_six_three_120` and
    `Papers.arxiv_2607_14302.existsUnique_divisibleFloydSample_six_three_120`.
- **Impact**: Minor parenthetical arithmetic typo in an illustrative example; the general Section 7
  validation properties for $M_0 = n!$ (`main.tex:592-601`) and all theorems in the paper hold
  verbatim.

## Source & Attribution

- **Title**: Exact Online Rank Recycling in Floyd's Uniform Subset Sampler
- **Author**: Yingqi Zhang (Department of Computer Science and Technology, Tsinghua University, Beijing, China)
- **Copyright**: Copyright © 2026 Yingqi Zhang (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2607.14302 (formalized version: `arXiv:2607.14302v1`, submitted 2026-07-15, updated 2026-07-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is provided by the author on an "AS IS" basis without warranties or conditions of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2607.14302.lean` and `Papers/arxiv-2607.14302/*.lean`) and companion documentation (`Papers/arxiv-2607.14302/README.md`) constitute an AI-generated Lean 4 formalization adapted from `arXiv:2607.14302v1`, translating the paper's mathematical definitions, algorithms, theorems, and proofs into formal Lean 4 declarations. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2607_14302` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized megatheorems or
unproven conjecture hypotheses:

1. **Uniform random states, Algorithm 1, Proposition 2, and expected branch loss (Sections 1–2)**:
   - Subset Shannon entropy $H_{n,m} = \log_2 \binom{n}{m}$ (Equation 1), symmetry under
     complementation $H_{n, n-m} = H_{n,m}$ and $H_{30000, 20000} = H_{30000, 10000}$ (Equation 2),
     and the falling-factorial factorization $P(n, k) = \frac{n!}{(n-k)!} = \binom{n}{k} k!$
     (Equation 3).
   - Definition 1 of a uniform random state $(Z, M)$ satisfying $Z \mid M \sim \mathrm{Unif}([M])$
     and independence from an external variable $Y$, together with its equivalence with
     `ProbabilityTheory.uniformOn`.
   - The source-digit append bijection $[M] \times [A] \simeq [AM]$ (Equation 4) and recycled-digit
     merge bijection $[M] \times [r] \simeq [Mr]$ (Equation 5), together with their measure-theoretic
     invariance theorems.
   - Explicit formalization of Algorithm 1 (Bounded uniform draw with a residual uniform state)
     driven by an i.i.d. uniform radix-$A$ source-digit stream constructed via `Measure.infinitePi`,
     the accepted-branch split bijection $[qN] \simeq [N] \times [q]$ (Equation 6), the
     rejected-branch offset bijection $\{qN, \ldots, M-1\} \simeq [s]$, finiteness of the expansion
     loop, geometric decay $R^{-h}$ of active rejection probabilities, almost-sure termination, and
     Proposition 2 (the bounded-draw independence and residual-stream contract).
   - Branch-state entropy loss (Section 2.2, Equations 7–11): single-split expected loss
     $(1 - \varepsilon)\ell_{\mathrm{acc}} + \varepsilon \ell_{\mathrm{rej}} = H_2(\varepsilon)$,
     integrability of the random total branch-state loss of Algorithm 1, and the Bochner-integral
     bound $\mathbb{E}[\text{total branch loss}] \le \frac{H_2(1/R)}{1 - 1/R}$ for $R \ge 2$.
2. **Partial Fisher–Yates online rank-recycling counterexample (Section 3 & Appendix A)**:
   - Executable partial Fisher–Yates procedure that recycles the zero-based insertion rank $d_i$ of
     the newly selected element among the first $i + 1$ selected elements at each round $i$.
   - Complete enumeration for $n = 6, k = 3, M_0 = 120$ confirming exact divisibility of the three
     successive moduli $(120, 20, 8)$ by $(6, 5, 4)$ and proving the exact non-uniform output
     multiplicity distribution of Table 1 and Appendix A (four 3-subsets with multiplicity 4, twelve
     with multiplicity 6, and four with multiplicity 8).
3. **Floyd rank bijection, Algorithm 2, and Corollary 4 (Section 4)**:
   - Zero-based rank $\mathrm{rank}_A(x) = |\{y \in A : y < x\}|$ (Equation 12), its bijection
     $A \simeq [|A|]$ with inverse unranking, and collision-branch rank invariance when inserting an
     element $j$ strictly larger than all elements of $S$.
   - The single-round Floyd set transition $F(S, t)$ (Equation 13), its explicit local inverse
     (Equation 16), Theorem 3 proving that
     $\Phi_{j,r} : \binom{[j]}{r-1} \times [j+1] \to \binom{[j+1]}{r} \times [r]$ is a bijection
     (Equation 15), and the associated counting identity $\binom{j}{r-1}(j+1) = \binom{j+1}{r} r$
     (Equation 17).
   - Executable Algorithm 2 calling Algorithm 1 round-by-round for $r = 1, \ldots, k = \min(m, n-m)$
     and Corollary 4: round-by-round induction and complement invariance proving almost-sure
     termination, exact uniformity on $\binom{[n]}{m}$, independence from the final residual uniform
     state $(Z_k, M_k)$, and preservation of the remaining i.i.d. digit stream, plus the
     self-contained exact-split specialization when $P(n, k) \mid M_0$.
4. **Entropy accounting, finite-width non-overflow bounds, validation, and trace balance (Sections 5–7 & Appendix B)**:
   - Product of draw ranges $\prod_{r=1}^k (n - k + r) = P(n, k)$ (Equation 18), product of recycled
     radices $\prod_{r=1}^k r = k!$, net combinatorial state-space factor
     $P(n, k) / k! = \binom{n}{k} = \binom{n}{m}$ (Equation 19), and the logarithmic entropy sum
     $\sum_{r=1}^k \log_2 \frac{n - k + r}{r} = \log_2 \binom{n}{k}$ (Equation 20).
   - The exact divisible global product bijection
     $[M_0] \simeq \binom{[n]}{k} \times [k! M_0 / P(n, k)]$ and its two-coordinate factorization
     $[M_0] \simeq \binom{[n]}{k} \times [k!] \times [M_0 / P(n, k)]$ whenever $P(n, k) \mid M_0$
     (Equation 21), together with its step-by-step correspondence with the executable divisible Floyd
     sampler.
   - Finite-width $W$-bit modulus and state non-overflow bounds $r q \le M_{\mathrm{work}} < 2^W$ and
     $0 \le r Z + d < r q < 2^W$ for $r \le j + 1$ (Section 6, Item 2, Equation 23).
   - Exact finite-state validation for initial modulus $M_0 = n!$ across all $m \le n$ (and in
     particular $n \le 8, 0 \le m \le n$), verifying the full Cartesian product bijection
     $[n!] \simeq \binom{[n]}{m} \times [m!(n-m)!]$, exact subset multiplicity $m!(n-m)!$,
     uniqueness of output–residual-value pairs, and final residual modulus $m!(n-m)!$.
   - Disproof and adjusted formulations of a minor typo in the parenthetical $n = 6, m = 3$ illustration in
     Section 7 (`main.tex:603-604`; see `## Formalization Notes`).
   - Exact no-rejection trace accepted-branch loss balance
     $-\sum_{r=1}^k \log_2(1 - \varepsilon_r) = 8 B_{\mathrm{total}} - \log_2 \binom{n}{k} - \log_2 M_{\mathrm{final}}$
     (Appendix B, Equations 24–26), kernel-verified 10,000-round byte-refill trace recurrence for
     $(n, m) = (30000, 20000)$, and Table 2 efficiency identities.

Asymptotic word-RAM runtime and auxiliary-space complexity remarks for order-statistic tree data
structures in Section 6 (Equation 22) and the empirical floating-point decimal displays in Table 2
are represented through their underlying exact combinatorial operations, finite-width arithmetic
non-overflow inequalities (Equation 23), exact recurrence evaluation, and exact logarithmic balance
equations (Equations 24–26).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction, Eqs. 1–3) | `Papers/arxiv-2607.14302/UniformState.lean` | `subsetEntropy`, `subsetEntropy_symm`, `subsetEntropy_30000_20000_eq`, `descFactorial_eq_div_factorial`, `descFactorial_eq_choose_mul_factorial` |
| Section 2 (Uniform states & digit bijections, Definition 1, Eqs. 4–5) | `Papers/arxiv-2607.14302/UniformState.lean` | `IsUniformState`, `IsUniformStateIndep`, `isUniformState_const_iff_map_eq_uniformOn`, `appendDigitEquiv`, `IsUniformStateIndep.appendDigit`, `mergeDigitEquiv`, `IsUniformState.recycleDigit_indep` |
| Section 2.1 (Algorithm 1 & Proposition 2, Eq. 6) | `Papers/arxiv-2607.14302/BoundedDraw.lean` | `IsUniformDigitStream`, `streamMeasure`, `expandLoop`, `drawLoopState`, `boundedDrawX`, `boundedDrawZ`, `boundedDrawM`, `boundedDrawStream`, `measure_drawActive_le`, `ae_drawTerminates`, `boundedDraw_contract`, `boundedDraw_contract_paper` |
| Section 2.2 (Expected branch-state loss, Eqs. 7–11) | `Papers/arxiv-2607.14302/UniformState.lean`, `Papers/arxiv-2607.14302/BranchLoss.lean` | `splitRejRate`, `accBranchLoss`, `rejBranchLoss`, `binaryEntropy`, `expectedSplitLoss_eq_binaryEntropy`, `attemptBranchLoss`, `boundedDrawBranchLoss`, `integrable_boundedDrawBranchLoss`, `expected_boundedDrawBranchLoss_le`, `nonvacuity_boundedDraw_contract` |
| Section 3 & Appendix A (Fisher–Yates counterexample, Table 1) | `Papers/arxiv-2607.14302/FisherYatesCounterexample.lean` | `badFisherYatesStep`, `badFisherYatesRun`, `badFisherYatesSubset`, `badFisherYatesMultiplicity`, `badFisherYates_moduli_dvd`, `card_badFisherYates_multiplicity_four`, `card_badFisherYates_multiplicity_six`, `card_badFisherYates_multiplicity_eight`, `badFisherYates_not_uniform` |
| Section 4 & Section 4.1 (Floyd transition & Theorem 3, Eqs. 12–17) | `Papers/arxiv-2607.14302/FloydBijection.lean` | `kSubsets`, `complKSubsetsEquiv`, `setRank`, `setRankEquiv`, `unrankSet`, `setRank_insert_of_gt`, `floydTransition`, `floydInverseSet`, `floydRankEquiv`, `choose_pred_mul_succ_eq` |
| Section 4.1 (Algorithm 2 & Corollary 4) | `Papers/arxiv-2607.14302/OnlineSampling.lean` | `IsUniformKSubset`, `floydOutputEquiv`, `floydRoundSet`, `floydRoundRank`, `floydRound_uniformKSubset`, `floydRound_recycle_uniformStateIndep`, `floydOnlineState`, `floydOnlineOutputSet`, `floydOnline_loop_invariant`, `floydOnlineSampler_uniform_and_indep`, `floydOnlineSampler_paper`, `floydExact_uniform_and_indep`, `nonvacuity_floydOnlineSampler` |
| Section 5 (Entropy accounting & divisible bijection, Eqs. 18–21) | `Papers/arxiv-2607.14302/EntropyAccounting.lean` | `prod_Icc_floydRange_eq_descFactorial`, `prod_Icc_rankRadix_eq_factorial`, `netCombinationFactor_eq_choose`, `sum_logb_floydRatio_eq_subsetEntropy`, `divisibleFloydRoundEquiv`, `floydMultiRoundEquiv`, `exactGlobalProductEquiv`, `exactGlobalProductDecompEquiv`, `divisibleFloydRunEquiv`, `divisibleFloydSampleEquiv` |
| Section 6 (Finite-width non-overflow bounds, Eq. 23) | `Papers/arxiv-2607.14302/EntropyAccounting.lean` | `round_le_floydRange`, `recycledModulus_le_workingModulus`, `recycledModulus_lt_two_pow`, `recycledState_lt_recycledModulus`, `recycledState_lt_two_pow` |
| Section 7 & Appendix B (Exact validation, formalization note repair, & trace accounting, Table 2, Eqs. 24–26) | `Papers/arxiv-2607.14302/ValidationTrace.lean` | `descFactorial_min_dvd_factorial`, `residualModulus_factorial_eq`, `factorialValidationEquiv`, `finiteStateValidation_le_eight`, `erratum_six_three_factorial_residual_ne_six`, `existsUnique_divisibleFloydSample_six_three_720`, `existsUnique_divisibleFloydSample_six_three_120`, `sum_accBranchLoss_eq_trace_balance`, `noRejectionByteTrace`, `largeTrace_recurrence_eval`, `largeTrace_accBranchLoss_balance`, `largeTrace_outputPlusPoolEfficiency` |
