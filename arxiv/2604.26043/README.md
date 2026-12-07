# An Exponential Advantage for Adaptive Tomography of Structured States under Pauli Basis Measurements (`arXiv:2604.26043`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, lemmas, theorems, and corollaries of Goldar, Qin, Zhu, Gong, and Wakin (`arXiv:2604.26043`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live in `namespace Papers.arxiv_2604_26043` and are exported by [`Papers/arxiv_2604_26043.lean`](Papers/arxiv_2604_26043/).

## Source & Attribution

- **Title**: *An Exponential Advantage for Adaptive Tomography of Structured States under Pauli Basis Measurements*
- **Author(s)**: Alireza Goldar, Zhen Qin, Zhihui Zhu, Zhe-Xuan Gong, Michael B. Wakin
- **Copyright**: Copyright © 2026 Alireza Goldar, Zhen Qin, Zhihui Zhu, Zhe-Xuan Gong, Michael B. Wakin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26043 (`arXiv:2604.26043v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Results

The formalization covers Sections 2–5 of `arXiv:2604.26043v1` (all 2 Theorems, 2 Corollaries, and 8 Lemmas). Section 6 (*Numerical Illustration of the Scaling Gap*, `sec:numerical_illustration`) consists solely of Monte Carlo numerical simulations and figures illustrating the theoretical bounds, and Section 7 (*Discussion*, `sec:discussion`) provides concluding discussion; neither contains formal theorems.

### Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2604_26043.Defs` | Pauli axes, product-Pauli POVMs and Born-rule distributions (reusing `Cslib.Quantum.{pauliX, pauliY, pauliZ, IsDensityMatrix, traceDistance, POVM}`), prefix/tree states $\rho_{b^\star}$, $\mathrm{kl}(\alpha)$, and adaptive / non-adaptive protocol models |
| `Papers.arxiv_2604_26043.PrefixFamily` | Lemma 1 (`lem_prefix_family_physicality`), Lemma 2 (`lem_prefix_family_trace_geometry`), Lemma 3 (`lem_prefix_selective_expectation`), and auxiliary trace-distance bounds |
| `Papers.arxiv_2604_26043.AdaptiveUpper` | Stagewise adaptive protocol (`stagewiseProtocol`, `stagewiseTomographyProtocol`), Theorem 1 (`thm_adaptive_prefix`), and Corollary 2 (`cor_adaptive_prefix_tomography`) |
| `Papers.arxiv_2604_26043.NonAdaptiveKL` | Lemma 4 (`lem_rare_cylinder_partition`, `lem_rare_cylinder`), Lemma 5 (`lem_hard_pair_prefix`), Lemma 6 (`lem_outside_cylinder_coincide`), Lemma 8 (`lem_testing_KL_lower_dp`, `lem_testing_KL_lower`), exact transcript KL chain rule (`klDiv_nonAdaptive_transcript`), and repaired Lemma 7 (`lem_kl_contract_nonad`) |
| `Papers.arxiv_2604_26043.NonAdaptiveLower` | Bhattacharyya affinity contraction, repaired Theorem 2 (`thm_nonad_lb_full`), small-signal KL-route variant (`thm_nonad_lb_full_small_alpha`), and contrapositive form (`thm_nonad_lb_full_contrapositive`) |
| `Papers.arxiv_2604_26043.Separation` | Corollary 1 (`cor_adaptive_nonadaptive_separation`) with explicit universal constants $C = 1152$, $c = 1/16$ |
| `Papers.arxiv_2604_26043.FormalizationNotes` | Compiling counterexamples for the boundary-parameter refinements to Lemma 7 and Theorem 2, plus unconditional joint-hypothesis non-vacuity witnesses |

### Statement Mapping

| Paper Item | Lean Declaration (`Papers.arxiv_2604_26043.*`) | Notes |
| :--- | :--- | :--- |
| Lemma 1 (Section 3.1) | `lem_prefix_family_physicality` | Exact match |
| Lemma 2 (Section 3.1) | `lem_prefix_family_trace_geometry` | Exact match |
| Lemma 3 (Section 3.2) | `lem_prefix_selective_expectation` | Exact match |
| Theorem 1 (Section 2.4) | `thm_adaptive_prefix` | Exact match (universal constant $24$ holds for all $n \ge 1$) |
| Corollary 2 (Section 4) | `cor_adaptive_prefix_tomography` | Exact match |
| Lemma 4 (Section 5) | `lem_rare_cylinder_partition`, `lem_rare_cylinder` | Exact match |
| Lemma 5 (Section 5) | `lem_hard_pair_prefix` | Exact match |
| Lemma 6 (Section 5) | `lem_outside_cylinder_coincide` | Exact match |
| Lemma 7 (Section 5) | `lem_kl_contract_nonad` | Repaired with $|\alpha| \le \delta / 2$ and $C(\delta) = 2 / \delta$; see Formalization Notes |
| Lemma 8 (Section 5) | `lem_testing_KL_lower_dp`, `lem_testing_KL_lower` | Exact match |
| Theorem 2 (Section 2.4) | `thm_nonad_lb_full`, `thm_nonad_lb_full_small_alpha`, `thm_nonad_lb_full_contrapositive` | Repaired with explicit $\delta$-factor ($c_0 = 1/4, c_1 = 1/15$ unconditionally; $c_1 = 1/8$ for $|\alpha| \le \delta / 2$); see Formalization Notes |
| Corollary 1 (Section 2.4) | `cor_adaptive_nonadaptive_separation` | Exact match (fixed $\delta = 3/4$ and $|\alpha| = \varepsilon / 4 < \delta / 2$) |

## Formalization Notes

During formalization of `arXiv:2604.26043v1`, two boundary-regime parameter dependencies in the non-adaptive lower bound analysis required explicit hypotheses or factors that were left implicit in the preprint's statements (while Corollary 1 holds verbatim as stated because it fixes $\delta = 3/4$ and $|\alpha| = \varepsilon / 4 < \delta / 2$):

1. **Lemma 7 (Section 5) — small-signal condition and $\delta$-dependence of the constant:**
   The preprint states $D_{\mathrm{KL}}(P^{(0)}_{\mu, M} \| P^{(1)}_{\mu, M}) \le C M \mu(\mathcal{B}_{u^\star}) \mathrm{kl}(\alpha)$ for a constant $C$ under the baseline bound $p(o \mid b, \rho_{\mathrm{pref}}) \ge \delta \cdot 2^{-n}$, while internally invoking $|r(o)| \le 1/2$ in the proof (Section 5, proof of Lemma 7). Two boundary phenomena occur when $\delta$ and $|\alpha|$ are unconstrained:
   - *Infinite KL when $|\alpha| \ge \delta$:* At $n = 2$, $\delta = 1/2$, $\beta_1 = 1/2$, $\alpha = 1/2$, $M = 1$, measuring $b^{(1)} = (X, Y)$ yields $p(o_0 \mid b^{(1)}, \rho^{(0)}) = 1/8 > 0$ and $p(o_0 \mid b^{(1)}, \rho^{(1)}) = 0$ at $o_0 = (1, 0)$, so $D_{\mathrm{KL}}(P^{(0)}_{\mu, 1} \| P^{(1)}_{\mu, 1}) = +\infty$. This is machine-checked in `Papers.arxiv_2604_26043.lem_kl_contract_nonad_infinite_counterexample`.
   - *Necessary $\Omega(1/\delta)$ constant dependence even when $|\alpha| \le \delta / 2$:* For any candidate real constant $C$, taking $n = 2$, $\delta = \min(1/4, \frac{1}{100(|C| + 1)})$, $\beta_1 = 1 - \delta$, $\alpha = \delta / 2$, and $M = 3$ (measuring $(X, X)$, $(Y, X)$, $(Z, X)$ once each so $\mu(\mathcal{B}_u) = 1/3 = 3^{-(n-1)}$) satisfies $|\alpha| \le \delta / 2$ and all stated hypotheses of Lemma 7, yet $D_{\mathrm{KL}}(P^{(0)}_{\mu, 3} \| P^{(1)}_{\mu, 3}) > \delta / 40 > C \cdot 3 \cdot \mu(\mathcal{B}_u) \cdot \mathrm{kl}(\alpha)$. This is machine-checked in `Papers.arxiv_2604_26043.lem_kl_contract_nonad_no_delta_indep_const`.
   - *Sharp formalized statement:* `Papers.arxiv_2604_26043.lem_kl_contract_nonad` adds the hypothesis $|\alpha| \le \delta / 2$ and records the explicit factor $C(\delta) = 2 / \delta$.

2. **Theorem 2 (Section 2.4) — explicit $\delta$-dependence in the universal lower bound:**
   The preprint places the universal constant $c_1 > 0$ before the choice of $\delta \in (0, 1)$, stating $M_{\mathrm{nonad}} \ge c_1 \frac{3^{n-1}}{\mathrm{kl}(\alpha)} \log(1/\eta)$ without a $\delta$-dependent prefactor. However, for any candidate universal constants $c_0, c_1 > 0$, taking $n = 2$, $\eta = 1/4$, $\delta = \min(1/4, \frac{c_1 \log 4}{200})$, $\beta_1 = 1 - \delta$, and $\alpha = \delta$, the deterministic uniform 9-basis protocol that measures each basis $m = \lceil \frac{4}{\delta} \log 32 \rceil + 1$ times and identifies the unique basis that never observes the zero-probability outcome $o_0 = (1, 0)$ is $(c_0 |\alpha|, 1/4)$-accurate while using $M = 9m = O(1/\delta) < c_1 \frac{3^{2-1}}{\mathrm{kl}(\delta)} \log 4 = \Omega(c_1 / \delta^2)$ copies. This is machine-checked in `Papers.arxiv_2604_26043.thm_nonad_lb_full_no_delta_indep_const`.
   - *Sharp formalized statement:* `Papers.arxiv_2604_26043.thm_nonad_lb_full` includes the linear factor $\delta$, proving $M \ge c_1 \cdot \delta \cdot \frac{3^{n-1}}{\mathrm{kl}(\alpha)} \log(1/\eta)$ with universal constants $c_0 = 1/4$ and $c_1 = 1/15$ unconditionally for all physical $(\alpha, \beta)$ with $\alpha \neq 0$ and $\sum_{k=1}^{n-1} |\beta_k| \le 1 - \delta$ (via Bhattacharyya affinity contraction, requiring no small-$|\alpha|$ condition). For $|\alpha| \le \delta / 2$, `Papers.arxiv_2604_26043.thm_nonad_lb_full_small_alpha` also proves the KL-route bound with $c_0 = 1/4$ and $c_1 = 1/8$, which directly yields Corollary 1 (`cor_adaptive_nonadaptive_separation`) verbatim.

3. **Theorem 1 (Section 2.4) — exact integer rounding:**
   Because the learner knows the signs of $\alpha$ and $\beta_k$, using signed one-sided Hoeffding bounds gives per-stage copy count $m_k = \lceil \frac{8}{\mu_k^2}\log(3n/\eta) \rceil \le \frac{8}{\mu_k^2}\log(6n/\eta)$ (using $|\mu_k| \le 1$ from physicality and $8 \log 2 > 1$), so Theorem 1 holds literally as stated with exact universal constant $24$ for all $n \ge 1$.
