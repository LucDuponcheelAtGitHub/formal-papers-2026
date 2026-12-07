# Efficient DPF-Based Error-Detecting Information-Theoretic Private Information Retrieval Over Rings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file documents mathematical statement discrepancies in Pengzhen Ke, Liang Feng Zhang, Huaxiong
Wang, and Li-Ping Wang, *Efficient DPF-based Error-Detecting Information-Theoretic Private
Information Retrieval Over Rings* (`arXiv:2604.00411v1`, `arxiv_ver.tex`),
together with the corresponding formal repairs and compiling counterexamples in `Papers/arxiv_2604_00411/`.

### 1. Statistical-Privacy Slack in Theorem 3 (lines 725–731) and Theorem 7 (lines 965–971)

- **Compiled statement**: Theorem 3 (`arxiv_ver.tex:725–727`) asserts that the single-key ring-based
  itED-PIR scheme $\Gamma$ is $\bigl(t, \frac{1}{|\mathbb{R}^*|}\bigr)$-verifiable
  whenever the underlying itDPF scheme $\Pi$ is $t$-private (and Corollary 1 at lines 746–753
  applies this exact bound to statistically $1$-private itDPFs). Analogously, Theorem 7
  (`arxiv_ver.tex:965–967`) asserts $\bigl(t, \frac{2^m - 1}{|\mathbb{R}^*|}\bigr)$-verifiability for
  $m$-bit entries whenever $\Pi$ is $t$-private.
- **Note**: In Section 2.1 (Remark 1, lines 360–365),
  "$t$-private" encompasses both perfect $t$-privacy and statistical $t$-privacy (statistical
  distance $\delta(\lambda)$ negligible in $\lambda$). When $\Pi$ is only statistically $t$-private,
  a coalition $V$ of at most $t$ malicious servers observes keys distributed within statistical
  distance $\delta(\lambda)$ of a $\beta$-independent marginal, so its distinguishing advantage on
  $\beta \in \mathbb{R}^*$ can increase the false-acceptance probability by up to $\delta(\lambda)$
  beyond the uniform-unit bound of Lemma 1.
- **Counterexamples**: `Papers.arxiv_2604_00411.statisticalPrivacy_verifiability_slack_counterexample`
  and `Papers.arxiv_2604_00411.statisticalPrivacy_verifiability_slack_negligible_counterexample`
  (`Examples.lean`) construct an explicit $2$-server, $1$-bit itDPF `biasedTwoServerDPF` over
  $\mathbb{Z}_3$ (`|\mathbb{R}^*|^{-1} = 1/2`) that is correct (`biasedTwoServerDPF_isCorrect`) and
  statistically $1$-private (`biasedTwoServerDPF_isStatisticallyPrivate`, with negligible schedule
  $\varepsilon(\lambda) = \frac{1}{3} \cdot 2^{-\lambda}$), yet fails $(1, 1/2)$-verifiability
  (an adversary controlling $V = \{0\}$ achieves false-acceptance probability
  $\frac{1}{2} + \frac{\varepsilon(\lambda)}{2} > \frac{1}{2}$ for every $\lambda$, in particular
  $\frac{1}{2} + \frac{\varepsilon(1)}{2} = \frac{7}{12} > \frac{1}{2}$ at $\lambda = 1$).
- **Formalization**: `BinaryScheme.lean` and `MBitScheme.lean` prove both the exact constant bound under
  perfect $t$-privacy (`ringEDPIR_isVerifiable_of_perfectPrivate`,
  `mBitRingEDPIR_isVerifiable_of_perfectPrivate`) and the quantitative bound with additive slack
  $+\,\delta(\lambda)$ under statistical $t$-privacy
  (`ringEDPIR_isVerifiable_of_statisticallyPrivateWith`,
  `mBitRingEDPIR_isVerifiable_of_statisticallyPrivateWith`, and `corollary1_boyle2022` /
  `corollary1_li2025` in `Corollaries.lean`).

### 2. Embedding Capacity Condition $2^m \le p^\tau$ and Verification Set in Appendix A (lines 848–935)

- **Compiled statement**: Appendix A states that the generalized construction $\Gamma'$
  (Fig. 4, lines 848–897) targets databases with $m$-bit entries for
  "arbitrary positive integer $m$" (line 902), and Theorem 5 (lines 906–908) states that
  $\Gamma'$ is correct whenever $\Pi$ is correct, without restricting $m$
  relative to the ring size $p^\tau$. In addition, step 2 of $\mathsf{Rec}$ in Fig. 4 (line 892)
  and the display of Lemma 2 (line 925) write $\{0,1\}$ where
  $\{0,1\}^m$ is written in the proof body (lines 940–953).
- **Note**: Each server answer $a_j \in \mathbb{Z}_{p^\tau}$ and reconstructed value
  $\beta^{-1} \cdot R_{\mathrm{agg}} \in \mathbb{Z}_{p^\tau}$ can take at most $p^\tau$ distinct
  values. When $2^m > p^\tau$, by the pigeonhole principle no encoding and deterministic
  reconstruction over $\mathbb{Z}_{p^\tau}$ can recover arbitrary $m$-bit entries $x_\alpha \in \{0,1\}^m$.
- **Counterexample**: `Papers.arxiv_2604_00411.mBitRingEDPIR_not_isCorrect_of_gt` (`Examples.lean`)
  instantiates `mBitRingEDPIR` at $m = 2$, $p = 2$, $\tau = 1$ ($2^m = 4 > 2 = p^\tau$) with the
  correct $2$-server additive-sharing itDPF `additiveSharingDPF` and proves
  `¬ (mBitRingEDPIR 2 dpf).IsCorrect`.
- **Formalization**: `MBitScheme.lean` decodes $m$-bit strings via `zmodToBits m` (checking membership in
  the $m$-bit verification set $\{0, \dots, 2^m - 1\}$) and adds the sharp capacity hypothesis
  `hm : 2 ^ m ≤ p ^ τ` to `mBitRingEDPIR_isCorrect`.

### 3. Zero-Divisor Multiplicity in the Proof of Lemma 2 (lines 957–962)

- **Compiled proof step**: In the proof of Lemma 2 (`arxiv_ver.tex:957–960`), after bounding the
  false-acceptance probability by $\sum_{\hat{x}_\alpha \in \{0,1\}^m \setminus \{x_\alpha\}} \Pr[\Delta = \beta \cdot (\hat{x}_\alpha - x_\alpha)]$,
  the text states: *"For the multiplicative group $\mathbb{R}^*$, the non-zero linear constraint has
  at most one solution ... Given that the number of solutions is at most 1 for each term, it follows
  that $v \le \frac{2^m - 1}{|\mathbb{R}^*|}$."*
- **Note**: In $\mathbb{R} = \mathbb{Z}_{p^\tau}$ with $\tau \ge 2$, the difference
  $\hat{x}_\alpha - x_\alpha \neq 0$ can be a non-unit zero divisor divisible by $p^k$ ($1 \le k < \tau$).
  When $\Delta \neq 0$ is also divisible by $p^k$ with the same $p$-adic valuation, the equation
  $\Delta = \beta \cdot (\hat{x}_\alpha - x_\alpha)$ has $p^k > 1$ solutions $\beta \in \mathbb{R}^*$
  for that single $\hat{x}_\alpha$.
- **Counterexample**: `Papers.arxiv_2604_00411.zmod4_unit_linear_two_solutions` (`Examples.lean`)
  exhibits $p = 2, \tau = 2, m = 2$, $x_0 = (0,0)$, $y = (0,1)$ (encoding $2 \in \mathbb{Z}_4$), and
  $\Delta = 2 \neq 0$, for which $\Delta = \beta \cdot (y - x_0)$ holds for both units
  $\beta = 1$ and $\beta = 3$ in $\mathbb{Z}_4^\times$ ($2 > 1$ solutions).
- **Formalization**: While individual terms in the sum can exceed $1 / |\mathbb{R}^*|$, Lemma 2's overall
  conclusion $\Pr[\text{false acceptance}] \le \frac{2^m - 1}{p^\tau - p^{\tau - 1}}$ remains true.
  In `MBitScheme.lean` (`card_stabilizer_zmod_prime_pow_le`, `card_fiber_unit_mul_zmod_prime_pow_le`,
  `card_filter_dvd_sub_le`, and `card_bad_units_mbit_le`), we prove that if $v_p(\Delta) = k < \tau$,
  each achievable target difference $\hat{x}_\alpha - x_\alpha$ must be divisible by $p^k$ (at most
  $\lfloor (2^m - 1) / p^k \rfloor$ such $\hat{x}_\alpha \neq x_\alpha$ exist in $\{0, \dots, 2^m - 1\}$),
  and each fiber of $\beta \mapsto \beta^{-1} \Delta$ has size at most $p^k$, so the total number of
  bad units $\beta \in (\mathbb{Z}_{p^\tau})^\times$ is at most
  $p^k \cdot \lfloor (2^m - 1) / p^k \rfloor \le 2^m - 1$.

### 4. Parameter Regime Guards $t \le 2d + 1$ and $(d, t) \neq (1, 1)$ in Corollary 4 (lines 329, 769–774)

- **Compiled statement**: Table 1 (`arxiv_ver.tex:329`, citing Li–Ke–Zhang 2025, Theorem 7) lists a
  $d(t + 1)$-server perfectly $t$-private itDPF over $\mathbb{Z}_p$ with key size
  $O(\log p \cdot n^{1/\lfloor (2d+1)/t \rfloor})$ for $d \ge 1$ and $t \ge 1$, and Corollary 4
  (`arxiv_ver.tex:769–774`) states the resulting itED-PIR communication complexity for positive
  integers $d, t \ge 1$ without further restriction.
- **Note**: Two distinct regime obstructions arise:
  1. If $t > 2d + 1$, integer division gives $\lfloor (2d + 1)/t \rfloor = 0$, making the
     exponent denominator zero (totalized to $0$ in Lean) and collapsing $n^{1 / 0}$ to $1$.
  2. At $d = 1, t = 1$ ($2$ servers, $1$-private), $\lfloor (2d + 1)/t \rfloor = 3$, so Table 1 and
     Corollary 4 assert an underlying $2$-server perfectly $1$-private itDPF over $\mathbb{Z}_p$
     with key bit-length $O(\log_2 p \cdot n^{1/3})$. However, any $(t + 1)$-server correct,
     perfectly $t$-private itDPF over a finite abelian group $G$ ($|G| \ge 2$) with deterministic
     evaluation and injective bit-string key encoding forces the last server's evaluation support
     to cover all of $G^n$, yielding a strict lower bound
     `keyBitLen lam > n * log_2 |G| - 1` (`= Ω(n log |G|)`). Thus no $2$-server $1$-private itDPF
     over $\mathbb{Z}_p$ can achieve sublinear key bit-length $O(n^r)$ for any $r < 1$ (and in
     particular $O(\log_2 p \cdot n^{1/3})$).
- **Refutation and unconditional boundary witnesses**: `itDPF_t_plus_one_card_le` and
  `itDPF_t_plus_one_keyBitLen_ge` (`Corollaries.lean`) prove the general
  $(t + 1)$-server lower bound; `not_exists_twoServer_itDPF_sublinear` and
  `corollary4_d1_t1_itDPF_impossible` refute the $(d = 1, t = 1)$ itDPF hypothesis tuple; and
  `corollary4_d1_unconditional` (`Examples.lean`) unconditionally inhabits `corollary4` at
  $d = 1, t \in \{2, 3\}$ (where $\lfloor 3/t \rfloor = 1$ and $O(\log_2 p \cdot n)$ is realized
  by `additiveSharingDPF`).
- **Formalization**: `corollary4` in `Corollaries.lean` includes the explicit domain guards
  `t ≤ 2 * d + 1` (so `1 ≤ (2 * d + 1) / t`) and `2 ≤ d ∨ 2 ≤ t` (excluding the impossible
  $(d, t) = (1, 1)$ itDPF regime).

## Source & Attribution

- **Title**: *Efficient DPF-based Error-Detecting Information-Theoretic Private Information Retrieval Over Rings*
- **Author(s)**: Pengzhen Ke, Liang Feng Zhang, Huaxiong Wang, Li-Ping Wang
- **Copyright**: Copyright © 2026 Pengzhen Ke, Liang Feng Zhang, Huaxiong Wang, Li-Ping Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00411 (`arXiv:2604.00411v1`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Pengzhen Ke, Liang Feng Zhang, Huaxiong Wang, and Li-Ping Wang, *Efficient DPF-based Error-Detecting Information-Theoretic Private Information Retrieval Over Rings* (`arXiv:2604.00411v1`), **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

- **Concrete bit-string complexity (`Preliminaries`)**: `ItDPFScheme` and `ItEDPIRScheme` derive `keyBitLen`, `queryBitLen`, `ansBitLen`, `queryAnswerBits`, and `commComplexity` via `sSup` from concrete injective `List Bool` encodings (`encodeKey`, `encodeQuery`, `encodeAns`, instantiated with `zmodEncode` and `pairEncode`) rather than abstract `ℕ`-valued fields.
- **Main results (`BinaryScheme`, `MBitScheme`)**: All definitions, constructions, lemmas, and theorems in Sections 2–3 (`Fig. 1–3`, Theorems 1–4, Lemma 1) and Appendix A (`Fig. 4`, Theorems 5–7, Lemma 2) are formalized directly on `ZMod (p ^ τ)` using `PMF` distributions and `pmfStatDist` over arbitrary key/query types (agreeing with `Computability.statisticalDistance` on finite types).
- **Concrete instantiations and lower bounds (`Corollaries`)**: Corollaries 1–4 (`corollary1_boyle2022`, `corollary1_li2025`, `corollary2`, `corollary3`, `corollary4`) establish uniform multi-parameter `Asymptotics.IsBigO` communication bounds over product filters in `(n, p, λ)` (and `(n, p, τ, λ)`) using base-2 `subpolyExp`, parameterized over any `ItDPFScheme` family satisfying the cited key-size and privacy hypotheses from Boyle–Gilboa–Ishai–Kolobov (2022) and Li–Ke–Zhang (2025); `itDPF_t_plus_one_keyBitLen_ge` and `corollary4_d1_t1_itDPF_impossible` additionally prove the `n log₂ |G| - 1` lower bound for `(t + 1)`-server `t`-private itDPFs and refute the `(d = 1, t = 1)` regime. Unconditional $(\ell - 1)$-private additive-sharing itDPFs are constructed in `Examples` to inhabit `ringEDPIR` over genuine prime-power rings (`ZMod (2 ^ 3)` and `ZMod (3 ^ 2)`) and `corollary4` at `d = 1, t ∈ {2, 3}`.
- **Statement discrepancies (`## Formalization Notes`)**: Documented discrepancies cover statistical-privacy verifiability slack (`\frac{1}{|\mathbb{R}^*|}` vs. `\frac{1}{|\mathbb{R}^*|} + \delta(\lambda)`), the `m`-bit database capacity condition (`2^m \le p^\tau`) and reconstruction membership check in Appendix A, zero-divisor multiplicity in Lemma 2's proof, and the Corollary 4 parameter guards (`d, t \ge 1`, `t \le 2d + 1`, and `2 \le d \lor 2 \le t`); see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| [Preliminaries.lean](Papers/arxiv_2604_00411/Preliminaries.lean) | `zmodEncode`, `pairEncode`, `pointFunction`, `IsNegligible`, `ItDPFScheme`, `ItEDPIRScheme`, `verExperiment`, `commComplexity`, `apirScheme` | Sec. 2 (Fig. 1–2, Defs. 1–10) |
| [BinaryScheme.lean](Papers/arxiv_2604_00411/BinaryScheme.lean) | `ringEDPIR`, correctness, perfect/statistical `t`-privacy, `card_units_zmod_prime_pow`, verifiability, query/answer/communication complexity | Sec. 3 (Fig. 3, Thms. 1–4, Lem. 1) |
| [Corollaries.lean](Papers/arxiv_2604_00411/Corollaries.lean) | Uniform multi-parameter asymptotic complexity, verifiability instantiations (`c₁`, `c₂`, `subpolyExp`), and `(t + 1)`-server itDPF lower bound | Sec. 3.2 (Corollaries 1–4, Table 1–2) |
| [MBitScheme.lean](Papers/arxiv_2604_00411/MBitScheme.lean) | Bit-string encoding (`bitsToNat`, `bitsToZMod`, `zmodToBits`), `mBitRingEDPIR`, correctness, `t`-privacy, `(t, (2^m - 1) / |\mathbb{R}^*|)` verifiability | Appendix A (Fig. 4, Thms. 5–7, Lem. 2) |
| [Examples.lean](Papers/arxiv_2604_00411/Examples.lean) | Unconditional `additiveSharingDPF`, prime-power ring witnesses (`ZMod 8`, `ZMod 9`), `corollary4_d1_unconditional`, and discrepancy counterexamples | Non-vacuity & `## Formalization Notes` |
