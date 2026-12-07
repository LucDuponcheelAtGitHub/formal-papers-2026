# Multiplication Tables for Integers with Restricted Prime Factors (`arXiv:2603.19212v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization of Jeremy Schlitt, *Multiplication tables for integers
with restricted prime factors* (`arXiv:2603.19212v2`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Multiplication Tables for Integers with Restricted Prime Factors*
- **Author(s)**: Jeremy Schlitt
- **Copyright**: Copyright © 2026 Jeremy Schlitt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.19212 (`arXiv:2603.19212v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Pinned to `arXiv:2603.19212v2` (`MTP_arxiv_v1.tex`).
- **Coverage**: Every compiled definition, equation, lemma, proposition, theorem, and corollary of
  the paper is formalized in `namespace Papers.arxiv_2603_19212` (exported by
  `Papers/arxiv_2603_19212.lean`), including Theorem 1.1, Theorem 1.2, Corollary 1.3, Equations
  (1.4)–(1.6), Proposition 1.4, Proposition 1.5, and all supporting results from Sections 2–6
  (Lemmas 2.1–2.4, 3.1–3.7, 4.1–4.5, 5.1, the two Section 5 claims, and Lemmas 6.1–6.2).
- **Formalization notes**: Four minor, repairable discrepancies in intermediate statements (Lemma
  2.2 constant dependence on $k$, the initial anchor $\lambda_0 = 1.9$ in Equation (3.4), Lemma 3.7
  constant dependence on $M$, and the $1/v$ vs. $u/v$ typo in Lemma 6.1(i)) are documented in
  [Formalization Notes](#formalization-notes) with counterexample proofs and sharp repairs. All main
  theorems and corollaries hold verbatim as stated.

## Module Map

All modules reside in `Papers/arxiv_2603_19212/` and are re-exported by
`Papers/arxiv_2603_19212.lean`:

| Module | Paper Sections / Results | Key Declarations (`Papers.arxiv_2603_19212.*`) |
| --- | --- | --- |
| `Defs.lean` | §1 definitions, eq. (1.1)–(1.3), $G(\delta)$, $E(y;\delta)$ | `HasPrimeDensity`, `restrictedInts`, `divisorCountIn`, `multTableCard`, `transitionExp`, `transitionFactor`, `poissonWeightedSum`, `smirnovProb` |
| `Propinquity.lean` | Lemmas 3.2 & 4.1 | `divisorPropinquity_le_min`, `divisorPropinquity_mul_le`, `divisorPropinquity_prod_primes_le`, `cauchy_schwarz_divisorPropinquity_mul`, `cauchy_schwarz_divisorPropinquity` |
| `PrimeDensity.lean` | Lemma 2.1, PNT instantiations | `abs_primeDensityConst_le`, `abs_primeRecipSumIn_sub_le`, `hasPrimeDensity_allPrimes`, `hasPrimeDensity_nthPrime_mul` |
| `MultiplicativeBounds.lean` | Lemmas 2.2 & 2.4, Note #1 | `sum_multiplicative_asymp_of_le_divisorPow`, `not_sum_multiplicative_lower_uniform_in_k`, `sum_smoothSquarefree_div_log_pow_le` |
| `SieveCount.lean` | Lemma 2.3 | `sieveRestrictedCount_asymp`, `restrictedIntsCount_asymp` |
| `PoissonSaddlepoint.lean` | Lemma 5.1 | `poisson_saddlepoint_isEquivalent` |
| `PoissonRegimes.lean` | §5 regimes & two Claims | `poissonWeightedSum_eq`, `halvingStep_bounds`, `halvingSeq_poisson_le`, `poissonWeightedSum_regime_i`–`poissonWeightedSum_regime_v` |
| `PoissonTransition.lean` | Proposition 1.5 | `poissonWeightedSum_asymp`, `poisson_supercritical_term_asymp`, `poissonWeightedSum_transition_asymp` |
| `SmirnovStats.lean` | Lemma 6.1(i)–(ii), Note #4 | `smirnovProb_eq_daniels`, `smirnovProb_one_eq`, `smirnovProb_counterexample_printed_daniels`, `exists_smirnovProb_le` |
| `StrongBarriers.lean` | Lemma 6.2 | `exists_strongBarrierEvent_asymp`, `exists_strongBarrierRegion_volume_asymp` |
| `LowerBoundBlocks.lean` | Eq. (3.4), Lemma 3.3, Note #2 | `printed_lambda_one_empty`, `exists_log_lambdaSeq_bounds` |
| `LowerBoundBlockSums.lean` | Lemmas 3.4 & 3.5 | `exists_blockSquarefree_tau_lower`, `exists_blockSquarefree_closeDivisorPairs_upper`, `exists_blockSquarefree_divisorPropinquity_lower` |
| `LowerBoundBarrier.lean` | Lemma 3.6 | `exists_restricted_propinquity_ge_volume_lowerBarrierRegion` |
| `LowerBarrierVolume.lean` | Lemma 3.7, Note #3 | `exists_volume_lowerBarrierRegion_ge_vTilde`, `exists_volume_lowerBarrierRegion_ge_of_M`, `not_volume_lowerBarrierRegion_ge_uniform_in_M` |
| `LowerBoundReduction.lean` | Lemma 3.1 | `exists_divisorCountIn_lower_propinquity` |
| `LowerBound.lean` | Prop. 1.4 lower bound | `exists_divisorCountIn_lower_poisson` |
| `UpperBoundHelpers.lean` | §4 squarefull decomposition helpers | `nat_split_squarefree_squarefullPart`, `sum_inv_squarefull_tail_le`, `exists_sum_card_divisors_div_squarefull_le` |
| `UpperBoundReduction.lean` | Lemmas 4.2, 4.3, eq. (4.1) | `exists_divisorCountIn_upper_weighted`, `exists_weighted_propinquity_sum_le`, `exists_divisorCountIn_upper_propinquity` |
| `UpperSimplexBound.lean` | §4 upper barrier volume helpers | `upperSimplexIntegral_le_tsum_volume_upperBarrierRegion` |
| `UpperSimplex.lean` | Lemma 4.5 | `exists_upperSimplexIntegral_le`, `exists_volume_upperBarrierRegion_le` |
| `UpperBoundSimplex.lean` | Lemma 4.4, §4 upper bound assembly | `exists_restrictedPropinquitySum_le`, `exists_sum_smoothSquarefree_divisorPropinquity_le` |
| `Main.lean` | Prop. 1.4, Thm. 1.2, Cor. 1.3, eqs. (1.4)–(1.6), Thm. 1.1, non-vacuity | `divisorCountIn_poisson_asymp`, `divisorCountIn_asymp`, `multTableCard_asymp`, `multTableCard_subcritical_asymp`, `multTableCard_critical_or_supercritical_isLittleO`, `ford_divisorCountAll_asymp`, `ford_multTableCard_asymp`, `nonvacuity_allPrimes`, `nonvacuity_evenIndexPrimes`, `nonvacuity_tenthIndexPrimes` |

## Formalization Notes

This section records minor discrepancies between the printed statements in Jeremy Schlitt,
*Multiplication tables for integers with restricted prime factors* (`arXiv:2603.19212v2`,
`MTP_arxiv_v1.tex`) and the exact mathematical statements proved in
`Papers/arxiv_2603_19212/`. Every item below is a minor, repairable discrepancy in an intermediate
lemma or auxiliary construction; all main results of the paper (Theorem 1.1, Theorem 1.2, Corollary
1.3, Equation (1.6), Proposition 1.4, and Proposition 1.5) hold verbatim as stated.

1. **Lemma 2.2 (`MTP_arxiv_v1.tex:307–312`) — implicit constant depends on $k$ as well as $c$.**
   - **Printed statement**: For a multiplicative function $0 \le f \le \tau_k$ satisfying
     $\sum_{p \le y} f(p) \ge c y / \log y$ ($\sqrt{x} \le y \le x$), the conclusion is printed as
     $$\sum_{n \le x} f(n) \asymp_c x \cdot \exp\Bigl\{\sum_{p \le x} \frac{f(p)-1}{p}\Bigr\},$$
     omitting the dependence of the implied constant on $k$.
   - **Counterexample**: Taking $f = \tau_k$ (which satisfies the hypotheses with $c = 1/2$ for
     large $x$), the ratio $\sum_{n \le x} \tau_k(n) / \bigl(x \exp(\sum_{p \le x} (k - 1)/p)\bigr)$
     decays as $O(1 / \Gamma(k)) \to 0$ as $k \to \infty$, so no $k$-independent lower constant
     exists. Formalized in
     `Papers.arxiv_2603_19212.not_sum_multiplicative_lower_uniform_in_k`
     (`Papers/arxiv_2603_19212/MultiplicativeBounds.lean`).
   - **Repair**: Replace $\asymp_c$ by $\asymp_{c, k}$ (which is what the paper's own proof on lines
     313–321 establishes, and which suffices for the paper's sole application at $k = 1$ in Lemma
     2.3). Formalized in
     `Papers.arxiv_2603_19212.sum_multiplicative_asymp_of_le_divisorPow`.

2. **Definition of $\lambda_j$ (Equation (3.4), `MTP_arxiv_v1.tex:450–453`) and Lemma 3.3 (`MTP_arxiv_v1.tex:459–462`) — initial anchor $\lambda_0 = 1.9$ can leave $\lambda_1$ undefined.**
   - **Printed definition**: Setting $\lambda_0 = 1.9$ and defining $\lambda_j$ to be the largest
     prime $p \in Q$ satisfying $\sum_{\lambda_{j-1} < q \le p,\, q \in Q} 1/q \le \delta \log 2$
     assumes the set of admissible primes is nonempty for $j = 1$.
   - **Counterexample**: When $Q = \{p_{10m} : m \ge 0\}$ (every tenth prime, satisfying Equation (1.2)
     with $\delta = 1/10 = c$ and containing $2$), the smallest prime $p \in Q$ with $p > 1.9$ is
     $p = 2$, whose reciprocal $1/2$ already exceeds $\delta \log 2 = (\log 2)/10 \approx 0.0693$,
     leaving the admissible set for $\lambda_1$ empty. Formalized in
     `Papers.arxiv_2603_19212.printed_lambda_one_empty`
     (`Papers/arxiv_2603_19212/LowerBoundBlocks.lean`).
   - **Repair**: Anchor the sequence at $\lambda_0 = \max\bigl(1.9,\, \lceil 2 / (c \log 2) \rceil\bigr)$
     (placing primes $p \le \lambda_0$ in $D_0$, which are already excluded from the active blocks
     $j \ge M$ in Lemmas 3.4–3.6). Then every step $j \ge 1$ has a well-defined largest prime
     $\lambda_j \in Q$, and Lemma 3.3 holds verbatim as
     $2^{j - R} \le \log \lambda_j \le 2^{j + R}$ uniformly for $j \ge 1$. Formalized in
     `Papers.arxiv_2603_19212.exists_log_lambdaSeq_bounds`.

3. **Lemma 3.7 (`MTP_arxiv_v1.tex:520–522`) — implicit constant depends on $M = M(c, \kappa)$ when replacing $\tilde{v} = v - 2M$ by $v$.**
   - **Printed statement**: With $\tilde{v} = v - 2M$ and $k \le \tilde{v}$, Lemma 3.7 writes
     $$\mathrm{Vol}(\mathcal{Y}_k(\tilde{v}, C)) \gg \frac{v - k + 1}{v \cdot k!}$$
     with an apparently absolute implied constant (no subscript $c, \kappa$ or $M$).
   - **Counterexample**: Because $\mathrm{Vol}(\mathcal{Y}_k(\tilde{v}, C)) \le \mathrm{Vol}(S_k(1, \tilde{v})) = Q_k(1, \tilde{v}) / k!$, at $v = 4M$ and $k = \tilde{v} = 2M$ one has
     $$\mathrm{Vol}(\mathcal{Y}_k(\tilde{v}, C)) \le \frac{e}{k \cdot k!}, \qquad \frac{v - k + 1}{v \cdot k!} = \frac{2M + 1}{4M \cdot k!} \ge \frac{1}{2 \cdot k!},$$
     so the ratio decays as $O(1/M)$ as $M \to \infty$ (even if $y_0$ is allowed to depend
     arbitrarily on $M$). Formalized in
     `Papers.arxiv_2603_19212.not_volume_lowerBarrierRegion_ge_uniform_in_M` and
     `Papers.arxiv_2603_19212.not_volume_lowerBarrierRegion_ge_uniform_in_M_thresholdIdx`
     (`Papers/arxiv_2603_19212/LowerBarrierVolume.lean`).
   - **Repair**: Both of the following sharp bounds hold:
     - With an absolute constant (independent of $M, c, \kappa$),
       $\mathrm{Vol}(\mathcal{Y}_k(\tilde{v}, C)) \gg \frac{\tilde{v} - k + 1}{\tilde{v} \cdot k!}$
       (`Papers.arxiv_2603_19212.exists_volume_lowerBarrierRegion_ge_vTilde`);
     - With $v$ in place of $\tilde{v}$ (and implied constant depending on $M$, hence on $c, \kappa$),
       $\mathrm{Vol}(\mathcal{Y}_k(\tilde{v}, C)) \gg_M \frac{v - k + 1}{v \cdot k!}$
       (`Papers.arxiv_2603_19212.exists_volume_lowerBarrierRegion_ge_of_M` and
       `Papers.arxiv_2603_19212.exists_volume_lowerBarrierRegion_ge_thresholdIdx`).
     Since $M = M(c, \kappa)$ is already absorbed into the $\gg_{c, \kappa}$ constant in the
     assembly of Proposition 1.4 (`MTP_arxiv_v1.tex:525, 535`), all downstream results are
     unaffected.

4. **Lemma 6.1(i) (`MTP_arxiv_v1.tex:906–909`) — typo $1/v$ for $u/v$ in Daniels's formula.**
   - **Printed statement**: For $k - v < u \le 1$ and $w = u + v - k$, part (i) prints
     $$Q_k(u, v) = \frac{w}{v} \Bigl(1 + \frac{1}{v}\Bigr)^{k - 1}.$$
   - **Counterexample**: At $k = 2$, $u = 1/2$, $v = 2$ (where $w = 1/2$), direct computation gives
     $Q_2(1/2, 2) = 5/16$, whereas the printed formula gives $(1/4)(3/2) = 3/8 \ne 5/16$. Formalized
     in `Papers.arxiv_2603_19212.smirnovProb_two_half_two` and
     `Papers.arxiv_2603_19212.smirnovProb_counterexample_printed_daniels`
     (`Papers/arxiv_2603_19212/SmirnovStats.lean`).
   - **Repair**: Daniels's identity is
     $$Q_k(u, v) = \frac{w}{v} \Bigl(1 + \frac{u}{v}\Bigr)^{k - 1},$$
     which agrees with the printed formula at $u = 1$ (the only value used in the rest of the
     paper). Formalized in `Papers.arxiv_2603_19212.smirnovProb_eq_daniels` and
     `Papers.arxiv_2603_19212.smirnovProb_one_eq`.
