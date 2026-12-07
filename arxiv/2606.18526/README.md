# From Bits to Mixed-Radix Keys: Horner Decomposition, Uniform Sampling, and the Information-Theoretic QKD Interface of the MR-OTP

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.18526v1` by Fabio F. G. Buono under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems.

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing Fabio F. G. Buono,
*"From Bits to Mixed-Radix Keys: Horner Decomposition, Uniform Sampling, and the
Information-Theoretic QKD Interface of the MR-OTP"* (`arXiv:2606.18526v1`, DOI:
`https://doi.org/10.5281/zenodo.20723997`), together with Lean 4 counterexamples on genuine
mixed-radix key-space carriers and the corresponding amended statements.

---

### 1. Ciphertext-Only Maximum Posterior Bound (`cor:co-insoluble`, `MR-OTPHorner.tex:1101-1128`)

- **Source statement (`arXiv:2606.18526v1`, Corollary 8.2 / `cor:co-insoluble`, lines 1101–1128)**:
  States that under a uniform prior on $B \in \{2,\dots,b_{\max}\}^L$, the maximum probability with
  which any algorithm identifies $B$ from $C$ alone is bounded above by the uniform probability
  $1 / |\mathcal{F}(C)|$ over $\mathcal{F}(C) = \{B' \in \{2,\dots,b_{\max}\}^L : b'_i > c_i\ \forall i\}$.
- **Note**:
  As computed in the source proof itself, the Bayes likelihood $\Pr[C = c \mid B = b] = \prod_i 1/b_i$
  varies across $\mathcal{F}(C)$ whenever two feasible base sequences have distinct products
  $\prod_i b_i$. Consequently, the posterior $\Pr[B = b \mid C = c] \propto \prod_i 1/b_i$ is
  strictly larger than the average $1 / |\mathcal{F}(C)|$ at the coordinatewise smallest feasible
  base $b^*_i = \max(2, c_i + 1)$. For $L = 1$, $b_{\max} = 3$, and observed ciphertext $c = (0)$,
  $\mathcal{F}(C) = \{(2), (3)\}$ has cardinality $2$, whereas the exact posterior on $B = (2)$ is
  $(1/2) / (1/2 + 1/3) = 3/5 > 1/2 = 1 / |\mathcal{F}(C)|$.
- **Lean counterexample**:
  `Papers.arxiv_2606_18526.cor_co_insoluble_erratum_counterexample` in
  `Papers/arxiv_2606_18526/BaseRecovery.lean`.
- **Formalized statement**:
  `Papers.arxiv_2606_18526.cor_co_insoluble_map_bound` and
  `Papers.arxiv_2606_18526.ciphertextPosterior_eq_of_radixProd_eq` in
  `Papers/arxiv_2606_18526/BaseRecovery.lean` prove that the optimal ciphertext-only identification
  probability is the MAP value $\Pr[B = b^*(C) \mid C = c]$ attained at
  `mapBaseCandidate c` ($b^*_i = \max(2, c_i + 1)$), and equals $1 / |\mathcal{F}(C)|$ when
  restricted to equal-product slices (where $\Pr[B = b \mid C = c] = \Pr[B = b' \mid C = c]$
  whenever $\prod_i b_i = \prod_i b'_i$).

---

### 2. Known-Plaintext Feasible Set Display (`prop:residual-uncertainty`, `MR-OTPHorner.tex:1183-1206`)

- **Source statement (`arXiv:2606.18526v1`, Proposition 8.7 / `prop:residual-uncertainty`, lines 1183–1206)**:
  Displays the feasible base set as
  $\mathcal{F}_T = \{B' \in \{2,\dots,b_{\max}\}^L : c_i^{(t)} \equiv m_i^{(t)} + k \pmod{b'_i}\text{ for some } k \in \{0,\dots,b'_i-1\},\ \forall i,t\}$
  while the proof on lines 1199–1202 uses the range condition $b'_i > \max(c_i^{(t)}, m_i^{(t)})$.
- **Note**:
  For every integer $b'_i \ge 1$ and arbitrary $m_i^{(t)}, c_i^{(t)} \in \mathbb{N}$,
  $\mathbb{Z}/b'_i\mathbb{Z}$ is a group, so there always exists $k \in \{0,\dots,b'_i - 1\}$ with
  $c_i^{(t)} \equiv m_i^{(t)} + k \pmod{b'_i}$ regardless of whether $m_i^{(t)}, c_i^{(t)} < b'_i$.
  Without the valid-digit bounds $m_i^{(t)} < b'_i$ and $c_i^{(t)} < b'_i$ from the MR-OTP
  encryption equation $c_i^{(t)} = (m_i^{(t)} + k_i^{(t)}) \bmod b'_i$, the displayed congruence
  alone eliminates zero bases from $\{2,\dots,b_{\max}\}^L$.
- **Lean counterexample**:
  `Papers.arxiv_2606_18526.congruenceOnlyBases_eq_baseSpace` in
  `Papers/arxiv_2606_18526/BaseRecovery.lean`.
- **Formalized statement**:
  `Papers.arxiv_2606_18526.IsConsistentBase`, `Papers.arxiv_2606_18526.isConsistentBase_iff_max_lt`,
  `Papers.arxiv_2606_18526.feasibleBases`, `Papers.arxiv_2606_18526.card_feasibleBases`, and
  `Papers.arxiv_2606_18526.card_feasibleBases_succ_le` in
  `Papers/arxiv_2606_18526/BaseRecovery.lean` include the valid-digit constraint
  $\max(m_i^{(t)}, c_i^{(t)}) < b'_i$ used in the proof and establish exact product cardinality and
  monotonicity $|\mathcal{F}_{T+1}| \le |\mathcal{F}_T|$.

---

### 3. Unconditional Exponential Query Lower Bound (`thm:query-lower-bound`, `MR-OTPHorner.tex:1276-1297`)

- **Source statement (`arXiv:2606.18526v1`, Theorem 8.10 / `thm:query-lower-bound`, lines 1276–1297)**:
  States that every deterministic query adversary requires at least $|\mathcal{F}_T| - 1$ queries in
  the worst case, and adds that in the regime where $T$ is small relative to $L$ and $b_{\max}$
  this lower bound is $\Omega((b_{\max}-1)^{L - \alpha T})$ for a constant $\alpha$ depending on
  $b_{\max}$.
- **Note**:
  Without an upper bound on observed digit magnitudes, even a single known-plaintext pair ($T = 1$,
  with true base $b_i = b_{\max}$, valid plaintext $m_i^{(1)} = b_{\max} - 1 < b_{\max}$, and valid
  ciphertext $c_i^{(1)} < b_{\max}$) forces $b'_i > b_{\max} - 1$ for every coordinate $i$, so
  $\mathcal{F}_1 = \{B\}$ collapses to a singleton ($|\mathcal{F}_1| - 1 = 0$ queries) regardless of
  how small $T = 1$ is relative to $L$.
- **Lean counterexample**:
  `Papers.arxiv_2606_18526.feasibleBases_eq_singleton_worst_case` in
  `Papers/arxiv_2606_18526/BaseRecovery.lean`.
- **Formalized statement**:
  `Papers.arxiv_2606_18526.thm_query_lower_bound`,
  `Papers.arxiv_2606_18526.query_upper_bound_exhaustive`, and
  `Papers.arxiv_2606_18526.query_lower_bound_exponential` in
  `Papers/arxiv_2606_18526/BaseRecovery.lean` prove the exact tight bound $|\mathcal{F}_T| - 1$
  unconditionally, and prove the exponential lower bound $(b_{\max}-1)^{L-k} - 1$ under the explicit
  sparse-large-digit hypothesis that at most $k$ coordinates observe digits $\ge 2$.

---

### 4. Unrestricted Polynomial-Sample Regime in BRP Hardness (`op:brp-hardness`, `prop:twolayer`, `MR-OTPHorner.tex:1335-1388`)

- **Source statement (`arXiv:2606.18526v1`, Open Problem 8.12 / `op:brp-hardness` and Proposition 8.13 / `prop:twolayer`, lines 1335–1388)**:
  Asks whether any probabilistic polynomial-time algorithm given $T = T(L)$ known-plaintext pairs
  for a polynomial $T(L)$ outputs a uniform secret base sequence $B \in \{2,\dots,b_{\max}\}^L$
  with probability exceeding $1 / |\mathcal{F}_T| + \delta$ for non-negligible $\delta$, and states
  conditional two-layer security (`prop:twolayer`) under a negative answer.
- **Note**:
  When $b_{\max} \ge 3$ is fixed and the sample count $T(L)$ is an unrestricted polynomial such as
  $T(L) = b_{\max} (L + 1)^2$, the deterministic $O(L \cdot T(L))$ coordinatewise maximum-digit
  estimator $b^*_i = \max\bigl(2,\, 1 + \max_t \max(m_i^{(t)}, c_i^{(t)})\bigr)$ outputs the exact
  base $B$ whenever every coordinate $i$ satisfies either $b_i = 2$ (where binary $m_i^{(t)} < 2$ and
  $c_i^{(t)} < 2$ force $b^*_i = 2$ with probability $1$) or $\max_t c_i^{(t)} = b_i - 1$ (which holds
  with probability $1 - (1 - 1/b_i)^T \ge 1 - e^{-(L+1)^2}$). By a union bound over $L$ coordinates,
  $b^*$ recovers $B$ with probability at least $1 - (L + 1)^{-1} \to 1$. Meanwhile, every coordinate
  with $b_i = 2$ leaves all $b_{\max} - 1 \ge 2$ choices $\{2,\dots,b_{\max}\}$ inside $\mathcal{F}_T$,
  so $\mathbb{E}[1 / |\mathcal{F}_T|] \le \bigl((b_{\max} - 2 + (b_{\max} - 1)^{-1}) / (b_{\max} - 1)\bigr)^L \to 0$.
  Hence for fixed $b_{\max} \ge 3$ and unrestricted polynomial $T(L)$, `op:brp-hardness` has an
  affirmative answer (`¬ BRPSampleHardness bMax`).
- **Lean counterexample**:
  `Papers.arxiv_2606_18526.not_brpSampleHardness_of_ge_three` in
  `Papers/arxiv_2606_18526/Invariance.lean` (with `maxDigitPolyAlg`).
- **Formalized statement**:
  `Papers.arxiv_2606_18526.BRPHardnessAtSchedule`,
  `Papers.arxiv_2606_18526.brpSuccessProb_le_const_schedule`,
  `Papers.arxiv_2606_18526.brpHardnessAtSchedule_const`, and
  `Papers.arxiv_2606_18526.prop_twolayer_const_schedule` in
  `Papers/arxiv_2606_18526/Invariance.lean` parameterize BRP hardness by the sample schedule $T(L)$ on
  base-independent binary plaintexts and prove **unconditionally** for every $b_{\max} \ge 2$ and
  every constant sample schedule $T(L) = T_0$ (including every $T_0 \ge 1$) that any randomized
  algorithm has BRP success probability at most
  $\bigl(1 - \frac{b_{\max}-2}{b_{\max}-1}(2/3)^{T_0}\bigr)^L \to 0$, yielding unconditional
  two-layer security in the constant-sample regime (while `brpSampleHardness_two` covers $b_{\max} = 2$).

---

### 5. Batched Bit-Budget Gap Characterization, Example, and Asymptotic Limit (`prop:batched-cost`, `MR-OTPHorner.tex:1738-1798`)

- **Source statement (`arXiv:2606.18526v1`, Proposition 9.3 / `prop:batched-cost`, Example, and Remark, lines 1738–1798)**:
  1. Claims that $\Delta_{\mathrm{batch}}(b, N) = N \lceil \log_2 b \rceil - \lceil N \log_2 b \rceil$
     equals $0$ when $b$ is a power of $2$ and is strictly positive otherwise (`> 0` for all
     non-power-of-two $b$ and $N \ge 2$);
  2. Computes for $b = 26, N = 10$ that $\lceil 10 \log_2 26 \rceil = 47$ and $\Delta_{\mathrm{batch}}(26, 10) = 3$;
  3. Writes in the remark on lines 1788–1790 that the saving per digit reaches a maximum of
     $\lfloor \log_2 b \rfloor - \log_2 b$ ("which equals the fractional part of $\log_2 b$").
- **Note**:
  1. For $b = 3$ (not a power of $2$) and $N = 2$, $b^N = 9$ has $\lceil \log_2 9 \rceil = 4 = 2 \lceil \log_2 3 \rceil$,
     so $\Delta_{\mathrm{batch}}(3, 2) = 0$; in general $\Delta_{\mathrm{batch}}(b, N) = 0$ iff
     $N (\lceil \log_2 b \rceil - \log_2 b) < 1$ (equivalently $2^{N \lceil \log_2 b \rceil - 1} < b^N$).
  2. Since $26^5 = 11{,}881{,}376 > 2^{23} = 8{,}388{,}608$, one has
     $26^{10} = 141{,}167{,}095{,}653{,}376 > 2^{47} = 140{,}737{,}488{,}355{,}328$, so
     $\lceil 10 \log_2 26 \rceil = 48$ and $\Delta_{\mathrm{batch}}(26, 10) = 50 - 48 = 2$ (whereas
     $N = 4$ gives $\lceil 4 \log_2 26 \rceil = 19$ and $\Delta_{\mathrm{batch}}(26, 4) = 1$).
  3. Because $\lfloor \log_2 b \rfloor \le \log_2 b$, the expression $\lfloor \log_2 b \rfloor - \log_2 b$
     equals $-\{\log_2 b\} \le 0$ rather than a positive saving; the positive per-digit limit of
     $\Delta_{\mathrm{batch}}(b, N) / N$ as $N \to \infty$ is
     $\lceil \log_2 b \rceil - \log_2 b = 1 - \{\log_2 b\}$ (when $b$ is not a power of $2$), while the
     per-symbol bit-width $\lceil \log_2(b^N) \rceil / N$ converges to $\log_2 b$.
- **Lean counterexamples**:
  `Papers.arxiv_2606_18526.erratum_deltaBatch_three_counterexample` and
  `Papers.arxiv_2606_18526.erratum_example_26_10_and_four` in
  `Papers/arxiv_2606_18526/Efficiency.lean`.
- **Amended statements**:
  `Papers.arxiv_2606_18526.clog_pow_eq_mul_clog_iff`,
  `Papers.arxiv_2606_18526.deltaBatch_eq_zero_iff`,
  `Papers.arxiv_2606_18526.deltaBatch_div_bounds`,
  `Papers.arxiv_2606_18526.tendsto_deltaBatch_div_atTop`,
  `Papers.arxiv_2606_18526.ceil_sub_logb_two_eq_one_sub_fract`, and
  `Papers.arxiv_2606_18526.tendsto_clog_pow_div_atTop` in
  `Papers/arxiv_2606_18526/Efficiency.lean`.

---

### 6. Multi-Session Non-Ideal QKD Composition under Correlated Blocks (`prop:epsilon-multisession`, `MR-OTPHorner.tex:1877-1897`)

- **Source statement (`arXiv:2606.18526v1`, Proposition 10.2 / `prop:epsilon-multisession`, lines 1877–1897)**:
  States that across $N$ sessions under the partition protocol, if the $N$-session QKD bit stream
  is $\varepsilon$-close in total variation to uniform, then the joint distribution of the $N$
  rejection-sampled session keys $(K_1,\dots,K_N)$ is at most $2 N \varepsilon$-close in total
  variation to uniform.
- **Note**:
  Rejection sampling conditions on the joint acceptance event $A_1 \times \dots \times A_N$, whose
  ideal probability $(P_1 / 2^{k_1}) \cdots (P_N / 2^{k_N})$ can be as small as $(1/2 + o(1))^N$.
  When a single joint perturbation of total variation $\varepsilon$ concentrates mass on an
  accepted tuple across correlated blocks, conditioning on $A_1 \times \dots \times A_N$ amplifies
  the deviation by $(2^k / P)^N$ rather than $2 N$. Explicitly, for $N = 20$ sessions with
  single-position base $b = (3)$ ($P = 3, k = 2$, joint acceptance probability $(3/4)^{20}$) and
  $\varepsilon = 1 / 1000$, the mixture $\mu = (1 - \varepsilon) U + \varepsilon \delta_{x_0}$ on
  $\mathrm{Fin}\,20 \to \mathrm{Fin}\,4$ satisfies $\mathrm{TV}(\mu, U) \le 1 / 1000$, while the
  extracted $20$-session key tuple has total variation distance $> 1/5 > 1/25 = 2 \cdot 20 \cdot (1/1000)$
  from uniform.
- **Lean counterexample**:
  `Papers.arxiv_2606_18526.erratum_epsilon_multisession_correlated` in
  `Papers/arxiv_2606_18526/NonIdealQKD.lean`.
- **Formalized statement**:
  `Papers.arxiv_2606_18526.prop_epsilon_multisession_repaired` and
  `Papers.arxiv_2606_18526.prop_epsilon_multisession_const_base` in
  `Papers/arxiv_2606_18526/NonIdealQKD.lean` prove that when the $N$ session bit blocks are
  independent and each block $t$ satisfies $\mathrm{TV}(\mu_t, U_{2^{k_t}}) \le \varepsilon$,
  product-measure TV subadditivity gives
  $\mathrm{TV}\bigl((K_1,\dots,K_N),\, U_{\mathcal{K}_1 \times \dots \times \mathcal{K}_N}\bigr) \le \sum_{t=1}^N \frac{2^{k_t}}{P_t}\,\varepsilon \le 2 N \varepsilon$.

---

### 7. Pointwise Posterior Bound in $\varepsilon$-Secure MR-OTP (`thm:epsilon-security`, `MR-OTPHorner.tex:1901-1923`)

- **Source statement (`arXiv:2606.18526v1`, Theorem 10.3 / `thm:epsilon-security`, lines 1901–1923)**:
  States that if the $N$-session key tuple has total variation distance $\delta \le 2 N \varepsilon$
  from uniform, then for every session $t$, every message $m$, and every ciphertext tuple
  $(c_1,\dots,c_t)$ of positive probability,
  $|\Pr[M_t = m \mid C_1 = c_1,\dots,C_t = c_t] - \Pr[M_t = m]| \le 2 N \varepsilon$.
- **Note**:
  Total variation closeness $\mathrm{TV}(K, U) \le \delta$ controls joint event probabilities up to
  additive error $\delta$, whereas Bayes' rule divides by the marginal ciphertext probability
  $\Pr[C_{\le t} = c]$. When the message prior $\Pr[M_t]$ is skewed and a rare message shifts key
  mass onto a ciphertext $c$, dividing by $\Pr[C_{\le t} = c]$ amplifies the posterior shift.
  Explicitly, for $N = 1$, $L = 1$, $B = (3)$ ($P = 3, k = 2$), source law $(1/2, 1/4, 0, 1/4)$ on
  $\mathrm{Fin}\,4$ ($\varepsilon = 1/4$), and message prior $(1/20, 19/20, 0)$, the ciphertext
  $c_0 = (0)$ has positive probability $1/30$ and shifts the posterior of $m_0 = (0)$ from $1/20$
  to $1$, giving $|\Pr[M_1 = m_0 \mid C_1 = c_0] - \Pr[M_1 = m_0]| = 19/20 > 1/2 = 2 N \varepsilon$.
- **Lean counterexample**:
  `Papers.arxiv_2606_18526.erratum_epsilon_security_pointwise` in
  `Papers/arxiv_2606_18526/NonIdealQKD.lean`.
- **Amended statements**:
  `Papers.arxiv_2606_18526.thm_epsilon_security_joint_tv`,
  `Papers.arxiv_2606_18526.thm_epsilon_security_weighted_posterior`,
  `Papers.arxiv_2606_18526.thm_epsilon_security_expected_posterior_tv`,
  `Papers.arxiv_2606_18526.thm_epsilon_security_ciphertext_given_msg`,
  `Papers.arxiv_2606_18526.thm_epsilon_security_posterior_div_prob`, and
  `Papers.arxiv_2606_18526.thm_epsilon_security_from_qkd` in
  `Papers/arxiv_2606_18526/NonIdealQKD.lean` establish the standard composable cryptographic
  security guarantees:
  1. Joint distinguishing TV bound $\mathrm{TV}\bigl((M_t, C_{\le t}),\, P_{M_t} \otimes U_{\mathcal{C}_{\le t}}\bigr) \le \delta$;
  2. Ciphertext-given-message TV bound $\mathrm{TV}\bigl(C_{\le t} \mid M_t = m,\, U_{\mathcal{C}_{\le t}}\bigr) \le \delta$;
  3. Weighted posterior bound $\Pr[C_{\le t} = c] \cdot |\Pr[M_t = m \mid C_{\le t} = c] - \Pr[M_t = m]| \le 2 \delta \Pr[M_t = m] \le 2 \delta$
     (hence pointwise bound $2 \delta / \Pr[C_{\le t} = c]$);
  4. Expected posterior TV bound $\sum_c \Pr[C_{\le t} = c] \cdot \mathrm{TV}(P_{M_t \mid C_{\le t} = c}, P_{M_t}) \le 2 \delta$
     (yielding $4 N \varepsilon$ end-to-end when $\delta = 2 N \varepsilon$).

## Source & Attribution

- **Title**: *From Bits to Mixed-Radix Keys: Horner Decomposition, Uniform Sampling, and the Information-Theoretic QKD Interface of the MR-OTP*
- **Author(s)**: Fabio F. G. Buono
- **Copyright**: Copyright © 2026 Fabio F. G. Buono (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18526 (`arXiv:2606.18526v1`); DOI: https://doi.org/10.5281/zenodo.20723997; arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Overview

All formalizable definitions, algorithms, lemmas, propositions, theorems, corollaries, worked
examples, and mathematical remarks in `MR-OTPHorner.tex` (`arXiv:2606.18526v1`, Sections 1–10) are
formalized inside `namespace Papers.arxiv_2606_18526` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), exported by `Papers/arxiv_2606_18526.lean`:

- **Mixed-radix key space and Horner bijection (`Horner.lean`)**: models the mixed-radix key/message
  space on the dependent product `KeySpace b := ∀ i : Fin L, Fin (b i)` equipped with coordinatewise
  modular encryption/decryption (`mrOtpEncrypt`, `mrOtpDecrypt`, `keySpaceZModEquiv`), proves the
  general ring Horner identity (`ringHorner_eq_sum_left`, `ringHorner_eq_sum`,
  `ringHorner_eq_polynomial_eval`), and establishes the exact bijection
  `hornerEquiv : KeySpace b ≃ Fin (radixProd b)` between forward nested Horner evaluation
  (`hornerNested`, `hornerForward`) and cascaded Euclidean extraction (`invHorner`), related to
  Mathlib's `finPiFinEquiv` via `hornerEquiv_eq_rev_finPiFinEquiv`.
- **Modulo-bias refutation and rejection-sampling uniformity (`RejectionSampling.lean`)**: proves
  the exact two-tier probability distribution of naive modulo-$P$ reduction (`prop_bias_prob`,
  `prop_bias_not_uniform`) and its refutation of perfect secrecy (`prop_bias_breaks_perfect_secrecy`),
  models the unbounded rejection-sampling loop over the infinite product measure `streamMeasure`
  (`Measure.infinitePi`), proves almost-sure termination (`ae_rejectionSampler_terminates`), exact
  output uniformity (`map_rejectionSampleKey_eq_uniform`, `thm_uniformity_pmf_eq`), mutual
  independence of extracted digits (`thm_uniformity_digits_iIndepFun`), perfect secrecy
  (`cor_correct_mrotp_secrecy`), exact expected rounds $2^k / P < 2$ and bit consumption $< 2k$ via
  `ProbabilityTheory.geometricMeasure` (`prop_cost_expected_rounds`, `prop_cost_bound`), and the
  exact Lemire and Draper–Saad acceptance/rejection counts (`lemire_accept_card_eq`,
  `rem_draper_saad_gap`).
- **QKD interface and multi-session key rolling (`QKDInterface.lean`)**: models the ideal QKD bit
  stream (`idealQkdStreamMeasure`), disjoint block extraction via `TauCeti.Probability.blockSigma`,
  end-to-end single-session and $N$-session perfect secrecy in Shannon mutual information,
  conditional entropy, and posterior forms (`thm_e2e_perfect_secrecy`,
  `thm_multisession_perfect_secrecy`), secret random base sequences under partition rolling
  (`thm_multisession_random_bases_perfect_secrecy`), the dynamic key-rolling Syntactic Invariance
  formulation (`HasDynamicRollingInvariant`, `hasDynamicRollingInvariant_of_fresh_qkd_pads`), and
  base-transmission key overhead (`sessionTotalKeyBits`, `baseOverheadFraction`).
- **Representational efficiency and batched sampling (`Efficiency.lean`)**: formalizes the binary
  encoding overhead $\Delta_{\mathrm{bin}}(B) = \sum_i \lceil \log_2 b_i \rceil - \log_2 \prod_i b_i$
  (`binaryOverhead`), its exact power-of-two vanishing criterion (`prop_overhead_eq_zero_iff`),
  strict upper bound `< L` (`prop_overhead_lt_len`), relative bit-saving formula
  (`prop_efficiency_formula`), concrete alphabet benchmarks (`table_overhead_and_efficiency_bounds`),
  uniformity and joint independence of batched constant-radix and heterogeneous-session sampling
  (`thm_batched_uniform`, `thm_batched_mixed_uniform`), and the repaired characterization and
  asymptotic limit of $\Delta_{\mathrm{batch}}(b, N)$ (`deltaBatch_eq_zero_iff`,
  `tendsto_deltaBatch_div_atTop`).
- **Ciphertext-only insolubility, known-plaintext feasible sets, and query lower bounds
  (`BaseRecovery.lean`)**: proves ciphertext independence from plaintext (`ciphertextPMF_apply_toReal`),
  computes the exact ciphertext-only Bayes posterior and optimal MAP bound
  (`cor_co_insoluble_map_bound`), characterizes the known-plaintext feasible base set $\mathcal{F}_T$
  with valid-digit bounds (`feasibleBases`, `card_feasibleBases`, `card_feasibleBases_succ_le`), and
  proves tight worst-case deterministic query complexity $|\mathcal{F}_T| - 1$ (`thm_query_lower_bound`,
  `query_upper_bound_exhaustive`, `query_lower_bound_exponential`).
- **BRP sample-schedule regimes, posterior invariance, and temporal security (`Invariance.lean`)**:
  analyzes `Open Problem 8.12` (`op:brp-hardness`, posed as an open question in the source paper)
  and two-layer security (`prop:twolayer`, Prop. 8.13) across sample-schedule regimes on
  base-independent binary plaintexts — proving via the explicit $O(L T)$-operation estimator
  `maxDigitEstimator` that unrestricted polynomial $T(L)$ resolves `op:brp-hardness` affirmatively
  for fixed $b_{\max} \ge 3$ (`not_brpSampleHardness_of_ge_three`), while proving **unconditionally**
  that every constant sample schedule $T(L) = T_0$ (including every $T_0 \ge 1$) satisfies
  `BRPHardnessAtSchedule bMax (fun _ ↦ T₀)` (`brpSuccessProb_le_const_schedule`,
  `brpHardnessAtSchedule_const`) and unconditional constant-schedule two-layer security
  (`prop_twolayer_const_schedule`, with `BRPSampleHardness` quantified over sample-bounded maps
  without a formalized TM/circuit cost model) — and proves the unconditional Invariance Theorem
  (`thm_invariance_pmf`, `thm_invariance_indep_pmf`, `thm_invariance_cond`), restricted-support
  Shannon entropy excess (`cor_restricted_support`), optimal product-support base selection
  (`rem_optimal_base`), and temporal security (`cor_temporal`).
- **Non-ideal QKD $\varepsilon$-security composition (`NonIdealQKD.lean`)**: proves total-variation
  data processing, product subadditivity, and conditioning inequalities on `probTvDist`, single-session
  amplification $\le (2^k / P)\varepsilon \le 2\varepsilon$ (`prop_epsilon_extraction`), repaired
  independent-block $N$-session composition $\le 2 N \varepsilon$
  (`prop_epsilon_multisession_repaired`), composable joint, ciphertext-given-message, weighted, and
  expected posterior MR-OTP $\varepsilon$-security bounds (`thm_epsilon_security_joint_tv`,
  `thm_epsilon_security_weighted_posterior`, `thm_epsilon_security_expected_posterior_tv`,
  `thm_epsilon_security_from_qkd`), and concrete parameter sizing (`rem_parameter_setting`).

Seven mathematical discrepancies in compiled source statements (together with compiling counterexamples
and sharp amended theorems) are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`MR-OTPHorner.tex`) | Module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (`sec:intro`, `sec:horner`): Ring Horner identity, MR-OTP, forward/inverse Horner bijection | `Papers/arxiv_2606_18526/Horner.lean` | `ringHorner`, `ringHorner_eq_sum_left`, `KeySpace`, `mrOtpEncrypt`, `mrOtpDecrypt`, `hornerForward`, `invHorner`, `hornerEquiv`, `ex_decomposition` |
| Sec. 3 (`sec:sampling`): Modulo bias, rejection sampler uniformity, digit independence, expected cost, Lemire & Draper–Saad bounds | `Papers/arxiv_2606_18526/RejectionSampling.lean` | `prop_bias_prob`, `prop_bias_breaks_perfect_secrecy`, `ae_rejectionSampler_terminates`, `thm_uniformity_pmf_eq`, `thm_uniformity_digits_iIndepFun`, `cor_correct_mrotp_secrecy`, `prop_cost_expected_rounds`, `prop_cost_bound`, `lemire_accept_card_eq`, `rem_draper_saad_gap` |
| Sec. 4 & Sec. 6 (`sec:qkd`, `sec:rolling`): QKD extraction, single/multi-session secrecy, partition & dynamic key rolling, base overhead | `Papers/arxiv_2606_18526/QKDInterface.lean` | `prop_stage2_uniformity`, `thm_e2e_perfect_secrecy`, `thm_multisession_key_indep`, `thm_multisession_perfect_secrecy`, `thm_multisession_random_bases_perfect_secrecy`, `HasDynamicRollingInvariant`, `hasDynamicRollingInvariant_of_fresh_qkd_pads`, `baseOverheadFraction` |
| Sec. 5 & Sec. 9 (`sec:efficiency`, `sec:batched`): Binary overhead, bit-saving efficiency, batched sampling uniformity & $\Delta_{\mathrm{batch}}$ | `Papers/arxiv_2606_18526/Efficiency.lean` | `binaryOverhead`, `prop_overhead_eq_zero_iff`, `prop_overhead_lt_len`, `prop_efficiency_formula`, `table_overhead_and_efficiency_bounds`, `thm_batched_uniform`, `thm_batched_mixed_uniform`, `deltaBatch_eq_zero_iff`, `tendsto_deltaBatch_div_atTop` |
| Sec. 8.1–8.6 (`sec:hardness`): Ciphertext-only posterior & MAP bound, KP feasible set $\mathcal{F}_T$, query complexity | `Papers/arxiv_2606_18526/BaseRecovery.lean` | `ciphertextPMF_apply_toReal`, `cor_co_insoluble_map_bound`, `feasibleBases`, `card_feasibleBases`, `card_feasibleBases_succ_le`, `QueryTree`, `thm_query_lower_bound`, `query_upper_bound_exhaustive`, `query_lower_bound_exponential` |
| Sec. 8.7 (`sec:hardness`): BRP sample regimes, `maxDigitEstimator`, Invariance Theorem, constant-schedule two-layer & temporal security | `Papers/arxiv_2606_18526/Invariance.lean` | `PolySampleBaseRecoveryAlg`, `BRPSampleHardness`, `BRPHardnessAtSchedule`, `maxDigitEstimator`, `not_brpSampleHardness_of_ge_three`, `brpSuccessProb_le_const_schedule`, `brpHardnessAtSchedule_const`, `thm_invariance_pmf`, `thm_invariance_indep_pmf`, `thm_invariance_cond`, `prop_twolayer_const_schedule`, `cor_restricted_support`, `rem_optimal_base`, `cor_temporal` |
| Sec. 10 (`sec:epsilon`): Non-ideal QKD TV extraction, independent multi-session composition, $\varepsilon$-secure MR-OTP | `Papers/arxiv_2606_18526/NonIdealQKD.lean` | `probTvDist_map_le`, `probTvDist_cond_le_div`, `prop_epsilon_extraction`, `prop_epsilon_multisession_repaired`, `thm_epsilon_security_joint_tv`, `thm_epsilon_security_weighted_posterior`, `thm_epsilon_security_expected_posterior_tv`, `thm_epsilon_security_from_qkd`, `rem_parameter_setting` |
