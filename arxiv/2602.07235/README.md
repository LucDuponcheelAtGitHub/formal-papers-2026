# Formalization of *ArcMark: Distortion-Free Multi-Byte LLM Watermark via Optimal Transport*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *ArcMark: Distortion-Free Multi-Byte LLM Watermark via Optimal Transport*
- **Author(s)**: Atefeh Gilani, Sajani Vithana, Carol Xuan Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon
- **Copyright**: Copyright © 2026 Atefeh Gilani, Sajani Vithana, Carol Xuan Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07235 (`arXiv:2602.07235v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in `Papers.arxiv_2602_07235` are formally verified with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — including the single-letterization achievability and converse arguments of Theorem 4.1 and the random linear coding theorem (Theorem 18.13 of Polyanskiy–Wu) used in Theorem 4.3.

Scope boundaries and source notes:

- **Exact optimal transport vs. Sinkhorn approximation**: Section 3 (Eq. (5)) defines the ArcMark watermarked token distribution as an optimal transport coupling minimizing expected circular distance. This formalization models the exact optimal transport problem directly; the entropically regularized Sinkhorn algorithm mentioned for practical GPU computation and the empirical LLM perplexity/accuracy experiments in Section 5 (`Llama3-8B`, `Qwen3-8B`, `Mistral-7B`, Figures 1 and 3–4, Table 1) are non-theorem empirical evaluations outside the mathematical formalization.
- **Statement discrepancies resolved**: Three statement/proof discrepancies in `arXiv:2602.07235v2` — the missing leading minus sign in Claim D.1, the missing additive binary-entropy (`1` bit) constant in the Appendix C Fano step, and the implicit even-`N` parity assumption for `p = r = N` in Theorem 4.3 (repaired for all `N ≥ 2` by `r = 2 * N`) — are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [Sampler.lean](Papers/arxiv_2602_07235/Sampler.lean) | Inverse-CDF sampler `samplePMF` from `unitInterval` to any finite nonempty type, with joint measurability and pushforward law. |
| [Defs.lean](Papers/arxiv_2602_07235/Defs.lean) | Problem formulation (`WatermarkScheme`, `IsDistortionFree`, `seqTokenPMF`, `seqTokenSampler`, `schemeErrProb`), achievable rates, operational capacity `watermarkOperationalCapacity`, and single-letter capacity `singleLetterCapacity`. |
| [CapacityAchievability.lean](Papers/arxiv_2602_07235/CapacityAchievability.lean) | Proof of `singleLetterCapacity P_Q Q ≤ watermarkOperationalCapacity P_Q Q` (Theorem 4.1 achievability via grid discretization and shift-channel construction). |
| [CapacityConverse.lean](Papers/arxiv_2602_07235/CapacityConverse.lean) | Proof of `watermarkOperationalCapacity P_Q Q ≤ singleLetterCapacity P_Q Q` (Theorem 4.1 converse via Fano's inequality and mutual-information chain rules). |
| [Capacity.lean](Papers/arxiv_2602_07235/Capacity.lean) | Assembly of Theorem 4.1 (`watermarking_capacity_eq`) and general-message-count rate equivalence. |
| [ArcMarkScheme.lean](Papers/arxiv_2602_07235/ArcMarkScheme.lean) | Section 3 ArcMark encoder (`arcMarkCodeword`), circle angles on `AddCircle (2 * π)`, optimal transport coupling (`arcMarkOptimalPlan`, `couplingCondPMF`), minimum-score decoder (`arcMarkDecode`, `arcMarkLogPenalty`), and unconditional `isDistortionFree_arcMarkWatermarkScheme`. |
| [RandomLinearCoding.lean](Papers/arxiv_2602_07235/RandomLinearCoding.lean) | Uniform generator matrices over `ZMod p` for `k`-bit messages, pairwise independence of nonzero codewords, ML decoder optimality, and random linear coding capacity achievability. |
| [UniformPairs.lean](Papers/arxiv_2602_07235/UniformPairs.lean) | Uniform distribution `uniformPairMeasure` on unordered token pairs `OrderedPair N`, Corollary 4.2 (`watermarkOperationalCapacity_uniformPairMeasure`), Table 2 (`N = 3`, capacity `2 / 3`), majorization/Schur-concavity proof of repaired Claim D.1, and the Section 4 asymptotic limit `log₂ (2 / exp(1 / 2))`. |
| [ArcMarkChannel.lean](Papers/arxiv_2602_07235/ArcMarkChannel.lean) | Appendix E distance spectrum (`angleRank`), antipodal shift symmetry (`IsCapOptimalShift N r`), unique deterministic optimal coupling (`arcMarkOptimalPlan_pairTokenPMF_eq`), and exact channel mutual information (`channelMutualInfo_arcMarkPairChannel`). |
| [ArcMarkCapacity.lean](Papers/arxiv_2602_07235/ArcMarkCapacity.lean) | ML decoding optimality (`arcMarkDecode_isMLDecoder`), exact error identity (`schemeErrProb_arcMarkWatermarkScheme_eq_avgBlockError`), Theorem 4.3 for even `N` (`arcMark_achieves_capacity_even`), and repaired Theorem 4.3 with `r = 2 * N` for all `N ≥ 2` (`arcMark_achieves_capacity_double_r`). |
| [ErrataCounterexamples.lean](Papers/arxiv_2602_07235/ErrataCounterexamples.lean) | Compiling counterexamples for the three source discrepancies documented in [Formalization Notes](#formalization-notes). |

## Source Correspondence

| Source Location (`arXiv:2602.07235v2`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2 (Problem Statement, Eq. (1)) | `WatermarkScheme`, `IsDistortionFree`, `seqTokenPMF`, `seqTokenSampler`, `schemeErrProb`, `watermarkOperationalCapacity` |
| Section 4, Theorem 4.1 (Eq. (12)) & Appendix C | `watermarking_capacity_eq`, `isAchievableWatermarkRate_of_lt_singleLetterCapacity`, `sSup_isAchievableGeneralWatermarkRate_eq` |
| Section 4, Corollary 4.2 (Eq. (14)) & Appendix D | `singleLetterCapacity_uniformPairMeasure`, `watermarkOperationalCapacity_uniformPairMeasure` |
| Appendix D, Table 2 (`N = 3`) & Claim D.1 | `watermarkOperationalCapacity_uniformPairMeasure_three`, `majorizedBy_rowCounts`, `rowEntropy_ge_pairTargetEntropy`, `exists_validChannelRule_pairCapacityFormula` |
| Section 4, Asymptotic Capacity Limit (`N → ∞`) | `tendsto_pairCapacityFormula`, `tendsto_watermarkOperationalCapacity_uniformPair`, `logb_two_div_sqrt_e_bounds` |
| Section 3 (ArcMark Method, Eqs. (2)–(11)) | `arcMarkCodeword`, `targetAngle`, `arcMarkOptimalPlan`, `couplingCondPMF`, `arcMarkDecode`, `arcMarkWatermarkScheme`, `isDistortionFree_arcMarkWatermarkScheme` |
| Section 4, Theorem 4.3 (Eq. (15)) & Appendix E | `arcMarkDecode_isMLDecoder`, `channelMutualInfo_arcMarkPairChannel`, `arcMark_achieves_capacity_even`, `isAchievableWatermarkRateFor_arcMark_even`, `arcMark_achieves_capacity_double_r`, `isAchievableWatermarkRateFor_arcMark_double_r` |

## Formalization Notes

All formalizations target `arXiv:2602.07235v2` (*ArcMark: Distortion-Free Multi-Byte LLM Watermark via Optimal Transport*, `mydraft.tex`). Below are the three statement/proof discrepancies identified during formalization, each paired with a compiling counterexample in [ErrataCounterexamples.lean](Papers/arxiv_2602_07235/ErrataCounterexamples.lean) (proved under standard Lean axioms) and a sharp repair.

### 1. Sign omission in Claim D.1 (Appendix D, `mydraft.tex`)

- **Compiled statement (`arXiv:2602.07235v2`, Appendix D, Claim D.1)**: Claim D.1 writes
  $$\min_{P_W, x(q,w)} H(X \mid W) = \sum_{t=1}^{N-1} \frac{t}{\binom{N}{2}} \log \frac{t}{\binom{N}{2}}.$$
- **Discrepancy**: For every $N \ge 3$ and $1 \le t \le N - 1$, $0 < \frac{t}{\binom{N}{2}} < 1$, so every summand $\frac{t}{\binom{N}{2}} \log_2 \frac{t}{\binom{N}{2}}$ is strictly negative, making the right-hand side strictly negative whereas conditional Shannon entropy $H(X \mid W)$ is always nonnegative. Note that the proof in Appendix D and Corollary 4.2 already include the negated expression $-\sum_{t=1}^{N-1} \frac{t}{\binom{N}{2}} \log_2 \frac{t}{\binom{N}{2}}$.
- **Lean counterexample**: `claimCl1LiteralRHS_neg_of_three_le` and `erratum_claim_cl1_counterexample_three` prove that `claimCl1LiteralRHS 3 = 2 / 3 - Real.logb 2 3 < 0`, while every `IsValidChannelRule` over an arbitrary measurable space `W` satisfies `0 < pairTargetEntropy 3 ≤ H(X | W)` (integral conditional entropy in bits) with an explicit attaining witness; `erratum_claim_cl1_finite_table_three` proves the matching finite-`[Fintype W]` `condEntropyRVReal X_rv Prod.fst P / Real.log 2` bound for pair-restricted rules with an explicit `Fin 2` witness attaining equality (Table 2).
- **Repair**: [UniformPairs.lean](Papers/arxiv_2602_07235/UniformPairs.lean) defines `pairTargetEntropy N` with the leading minus sign and establishes it as the exact minimum conditional entropy (`rowEntropy_ge_pairTargetEntropy` and `exists_validChannelRule_pairCapacityFormula`).

### 2. Missing additive binary-entropy constant in Appendix C Fano step (`mydraft.tex`)

- **Compiled statement (`arXiv:2602.07235v2`, Appendix C, Proof of Theorem 4.1)**: The converse proof writes Fano's inequality as
  $$H(M \mid X^n, S^n) \le P_e^{(n)} n R = n \epsilon_n.$$
- **Discrepancy**: Fano's inequality includes an additive binary-entropy (or $1$-bit / $\log 2$-nat) term: $H(M \mid X^n, S^n) \le 1 + P_e^{(n)} \log_2 |\mathcal{M}|$ (in bits). Without this additive constant, the inequality fails even for a distortion-free $1$-bit scheme at $n = 1$. (Theorem 4.1 itself remains completely true, as the extra $1/n$ term vanishes as $n \to \infty$.)
- **Lean counterexample**: `erratum_fano_appendixA_counterexample` exhibits `erratumFanoScheme` ($n = 1$, $k = 1$, $R = 1$, uniform binary tokens `Fin 2`, trivial secret `Unit`), which is proved distortion-free (`IsDistortionFree`) and measurable (`IsMeasurableScheme`) with error probability $P_e^{(1)} = 1/2$, so $P_e^{(1)} \cdot n R = 1/2$ bit strictly below $H(M \mid X^1, S^1) = 1$ bit.
- **Repair**: [CapacityConverse.lean](Papers/arxiv_2602_07235/CapacityConverse.lean) (`le_singleLetterCapacity_of_scheme_family`) uses the full Fano inequality `condEntropyRVReal_sub_log_two_le_mul_error` carrying the additive `Real.log 2` term, obtaining the asymptotically vanishing `1 / n` remainder and proving Theorem 4.1 unconditionally.

### 3. Implicit even-`N` parity assumption in Theorem 4.3 for `p = r = N` (`mydraft.tex`)

- **Compiled statement (`arXiv:2602.07235v2`, Section 4, Theorem 4.3 & Appendix E)**: Theorem 4.3 asserts that for token distributions uniform on $\mathcal{P}_2(\mathcal{X})$ ($|\mathcal{X}| = N$), ArcMark achieves capacity with $p = r = N$, $\phi = \pi / (2N)$, and $f(d) = -\log(1 - d / d_{\max})$. Appendix E claims that for each pair $q_{i,j}$, the optimal transport coupling in Eq. (5) is deterministic ($P(X_t = x \mid z_t, q_{i,j}) = \mathbf{1}_{\{d(z_t, A_x) < d(z_t, A_{x'})\}}$).
- **Discrepancy**: For odd $N \ge 3$ and $r = N$:
  1. Any deterministic conditional choice $v \mapsto x(v) \in \{i, j\}$ averaged uniformly over $r = N$ shifts $v \in \mathbb{Z}_N$ takes values in $\frac{1}{N}\mathbb{Z}$, so it can never match the $1/2$ marginal of $q_{i,j}$ when $N$ is odd.
  2. Furthermore, at $N = p = r = 3, \phi = \pi / 6$, **every** optimal transport coupling family (including randomized couplings) yields averaged conditional token entropy at least $1$ bit per token, strictly bounding the induced channel capacity below $R_{\text{cap}} = 2/3$:
     $$C \le \log_2 3 - 1 \approx 0.5850 < \frac{2}{3}.$$
- **Lean counterexamples**:
  - `not_exists_deterministic_coupling_odd` and `arcMarkDetRule_not_distortionFree_odd` prove for every odd $N \ge 3$ that no deterministic rule over $\mathbb{Z}_N$ has marginal $1/2$ and the Appendix E rule fails marginal distortion-freeness.
  - `erratum_arcMark_odd_three_entropy_gap`, `erratum_arcMark_odd_three_channelMutualInfo_lt`, and `erratum_arcMark_odd_three_full_channelMutualInfo_lt` prove for $N = p = r = 3, \phi = \pi / 6$ that every optimal coupling family has averaged conditional entropy $\ge 1$ bit and both fixed-permutation and full-side-information induced channels satisfy `infoCapacity ≤ Real.logb 2 3 - 1 < 2 / 3 = pairCapacityFormula 3`.
  - `erratum_arcMark_odd_three_not_achieves_capacity` and `erratum_arcMark_odd_three_not_achieves_capacity_general` directly disprove Theorem 4.3's literal `p = r = N` operational claim at `N = 3`: for any rate `R > Real.logb 2 3 - 1` (in particular `R = 3 / 5 < 2 / 3 = watermarkOperationalCapacity (uniformPairMeasure 3) pairTokenPMF`), any bit-count schedule `k n` with `R ≤ k n / n`, and any penalty `f`, no generator matrix sequence `G n` makes `schemeErrProb` of `arcMarkWatermarkScheme` converge to `0`.
- **Sharp repair**:
  - When $N \ge 2$ is **even**, the paper's parameters $p = r = N$, $\phi = \pi / (2N)$, and $f(d) = -\log(1 - d / d_{\max})$ hold verbatim (`arcMark_achieves_capacity_even`, `isAchievableWatermarkRateFor_arcMark_even` in [ArcMarkCapacity.lean](Papers/arxiv_2602_07235/ArcMarkCapacity.lean)).
  - Replacing $r = N$ by $r = 2N$ (preserving $p = N$, $\phi = \pi / (2N)$, and $f(d) = -\log(1 - d / d_{\max})$) restores exact antipodal shift symmetry $v \mapsto v + N \pmod{2N}$, unique deterministic optimal couplings, the distance spectrum $\frac{\pi(2a-1)}{2N}$, and full capacity achievability for **every** $N \ge 2$, both even and odd (`arcMark_achieves_capacity_double_r`, `isAchievableWatermarkRateFor_arcMark_double_r` in [ArcMarkCapacity.lean](Papers/arxiv_2602_07235/ArcMarkCapacity.lean)).
