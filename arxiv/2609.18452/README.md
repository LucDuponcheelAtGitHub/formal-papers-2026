# Extreme Values of Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$

Lean 4 formalization of Ahammad Mostafa Hossain, *Extreme Values of Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$* (`arXiv:2609.18452v3`, `New_version.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This note records the mathematical discrepancies and version-alignment details identified while formalizing Ahammad Mostafa Hossain, *Extreme Values of Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$*, `arXiv:2609.18452v3` (`New_version.tex`), together with the compiling Lean 4 counterexamples in `Papers/arxiv_2609_18452/Errata.lean` and the sharp amended results proved in the formalization.

---

### 1. Lemma 2.4 (`New_version.tex`, Section 2)

- **Source statement**: For any $A \in \mathcal{M}$ (monic polynomials in $\mathbb{F}_q[t]$),
  $$\sum_{P \in \mathcal{P}_n} \chi_P(A^2) = \frac{q^n}{n} + O\!\left(\frac{q^{n/2}}{n}\right) + O(\log \log \mathbf{d}(A)).$$
- **Note**: Because $\chi_P(A^2) = 0$ whenever $P \mid A$ and $\chi_P(A^2) = 1$ otherwise,
  $$\sum_{P \in \mathcal{P}_n} \chi_P(A^2) = \pi_q(n) - |\{P \in \mathcal{P}_n : P \mid A\}|.$$
  Taking $A = \prod_{P \in \mathcal{P}_n} P \in \mathcal{M}$ gives $\sum_{P \in \mathcal{P}_n} \chi_P(A^2) = 0$ while $1 \le \mathbf{d}(A) = n \pi_q(n) \le q^n$, so the right-hand side is $q^n / n + O(q^{n/2}/n + \ln n)$, which grows exponentially in $n$ rather than vanishing.
- **Lean counterexample**: `Papers.arxiv_2609_18452.lemma_2_4_vanishing_witness` and `Papers.arxiv_2609_18452.lemma_2_4_counterexample` in `Papers/arxiv_2609_18452/Errata.lean`.
- **Formalization**: `Polynomial.sum_quadChar_sq_eq_card_sub_dvd` and `Polynomial.sum_quadChar_sq_bounds` in `PaperLib/NumberTheory/FunctionField/QuadraticCharSum.lean` prove the exact identity $\sum_{P \in \mathcal{P}_n} \chi_P(A^2) = \pi_q(n) - |\{P \in \mathcal{P}_n : P \mid A\}|$ and two-sided bounds $\pi_q(n) - \mathbf{d}(A)/n \le \sum_{P \in \mathcal{P}_n} \chi_P(A^2) \le \pi_q(n)$, yielding the sharp error bound $O(q^{n/2}/n + \mathbf{d}(A)/n)$ (used throughout Sections 4–5, where $\mathbf{d}(A)$ is polynomial or subexponential in $q^n$).

---

### 2. Proposition 3.1, Lemma 3.2, and Theorem 1.1 (`New_version.tex`, Sections 1, 3, and 4)

- **Source statement**: In `arXiv:2609.18452v3` (`New_version.tex`), Proposition 3.1 (lines 607–633) considers the generalized Gál sum
  $$S_\sigma(\mathfrak{M}) := \sum_{A, B \in \mathfrak{M}} \left(\frac{|(A,B)|}{|[A,B]|}\right)^\sigma, \qquad \sigma = \frac{1}{2} + \frac{\kappa}{\ln_2 \mathcal{N}} \quad (\kappa \ge 0),$$
  and asserts that for all sufficiently large $\mathcal{N}$ there exists a set $\mathfrak{R} \subset \mathcal{M}$ of monic squarefree polynomials with $|\mathfrak{R}| = \mathcal{N}$ such that
  $$S_\sigma(\mathfrak{R}) \ge \mathcal{N} \exp\!\left\{\left(e^{-\kappa}\sqrt{\frac{\sqrt{q}+1}{\sqrt{q}-1}\ln q} + o(1)\right)\sqrt{\frac{\ln \mathcal{N} \ln_3 \mathcal{N}}{\ln_2 \mathcal{N}}}\right\}.$$
  Section 4 substitutes this into the resonance method with $\mathcal{N} \asymp q^{g(\sigma - \varepsilon')}$ to deduce Theorem 1.1 (`New_version.tex`, lines 276–287) for all $\kappa \ge 0$ with constant $e^{-\kappa}\ln q \sqrt{\frac{\sqrt{q}+1}{\sqrt{q}-1}(1/2 - \varepsilon)}$.
- **Note on Proposition 3.1 for all $\kappa \ge 0$**: In the construction of $\mathfrak{R}$ (Section 3.1), the degree cutoffs $i_k = \lfloor k \log_q u + \log_q \ln \mathcal{N} + \log_q \ln_2 \mathcal{N} \rfloor$ are treated as real numbers without integer rounding while taking $u \to 1^+$. For any $u \le e < 3 \le q$, $\log_q u < 1$, so consecutive indices $i_{k+1} = i_k$ coincide frequently, leaving blocks $\mathcal{I}_k = \emptyset$, and substituting a non-integer step $\Delta = \log_q u \to 0$ into discrete geometric series exceeds the $\ell^2$ operator norm bound. In fact, for **every** finite field $\mathbb{F}_q$ (in particular every odd prime power $q \ge 3$) and **every** $\kappa \ge 0$ (uniformly for $\kappa \in [0, K]$), tensoring the $2 \times 2$ $\ell^p \to \ell^{p'}$ operator norm bound across irreducible polynomials proves that **every** finite set $\mathfrak{M}$ of monic squarefree polynomials satisfies the sharp universal upper bound at $\sigma = 1/2 + \kappa / \ln_2 |\mathfrak{M}|$:
  $$\frac{S_\sigma(\mathfrak{M})}{|\mathfrak{M}|} \le \exp\!\left((2 e^{-\kappa} + o_{q,K}(1))\sqrt{\frac{\ln |\mathfrak{M}| \ln_3 |\mathfrak{M}|}{\ln_2 |\mathfrak{M}|}}\right),$$
  whereas $2 e^{-\kappa} < e^{-\kappa}\sqrt{\frac{\sqrt{q}+1}{\sqrt{q}-1}\ln q}$ for every $q > 1$ and every $\kappa \ge 0$ (for instance at $q = 3$, $(\sqrt{3}+1)/(\sqrt{3}-1)\ln 3 \approx 4.101 > 4$).
- **Note on Lemma 3.2**: Lemma 3.2 of `New_version.tex` (lines 641–713) proves $|\mathfrak{R}| \le \mathcal{N}$ for the general interval resonator $\mathcal{I}_k = \{Q \in \mathcal{M} : i_k < \mathbf{d}(Q) \le i_{k+1}\}$ with $i_k = \lfloor k \log_q u + \log_q \ln \mathcal{N} + \log_q \ln_2 \mathcal{N} \rfloor$ under $c \gamma \ln u < 1$ (which is valid as a cardinality bound, unlike Proposition 3.1's lower bound). This is formalized **verbatim** for every $u > 1$ (in particular $u \in (1, e]$) as `Papers.arxiv_2609_18452.lemma_3_2` in `GalIntervalResonator.lean`, alongside the single-degree specialization $u = q$ (`card_galResonatorSet_le` in `GalSumLower.lean`).
- **Note on Repaired Proposition 3.1 and Unified Theorem 1.1 (all $\kappa \ge 0$)**:
  - Using the single-degree resonator `galResonatorSet F N c γ` (independent of $\kappa$), `GalSumSigmaLower.lean` (`galSumSigma_galResonatorSet_ratio_lower`, `prop31_repaired_sigma`, `gammaSupSqfSigma_ge_exp`) proves the sharp matching lower bound $S_\sigma(\mathfrak{M}) / \mathcal{N} \ge \exp((2 e^{-\kappa} - \varepsilon)\sqrt{\ln \mathcal{N} \ln_3 \mathcal{N} / \ln_2 \mathcal{N}})$ uniformly for $\kappa \in [0, K]$.
  - Substituting this directly into the Section 4 generalized resonance method (`centralS2Sigma`, `centralS2PartSigma`, `centralDiagSigma`), `Theorem11Sigma.lean` (`theorem_1_1_repaired_kappa`, `theorem_1_1_repaired_kappa_max`, `theorem_1_1_repaired_kappa_complex`) proves the unified sharp Repaired Theorem 1.1 for **all** $\kappa \ge 0$:
    $$\max_{P \in \mathcal{P}_{2g+1}} |L(1/2 + \kappa / \ln g, \chi_P)| \ge \exp\!\left(\left(2 e^{-\kappa}\sqrt{(1/2 - \varepsilon)\ln q} - \delta\right)\sqrt{\frac{g \ln_2 g}{\ln g}}\right)$$
    (strictly sharpening the auxiliary v2 rescaled-resonator bound $e^{-3\kappa}\sqrt{(1/2-\varepsilon)\ln q}$ retained in `NearCentralValues.lean` and achieving the exact optimal squarefree Gál-sum constant $2 e^{-\kappa}$ for every $\kappa \ge 0$).
- **Lean counterexamples**:
  - `Papers.arxiv_2609_18452.galSum_sqf_upper_bound`, `gammaSupSqf_le_exp`, `prop31_refutation`, `galSumSigma_sqf_upper_bound`, `gammaSupSqfSigma_le_exp`, `prop31_refutation_sigma`, and `gammaSupSqfSigma_lt_prop31_exp` (`GalSumUpper.lean`), showing that no subset $\mathfrak{R}$ of monic squarefree polynomials can achieve any constant $c > 2 e^{-\kappa}$ at $\sigma = 1/2 + \kappa / \ln_2 \mathcal{N}$ over any finite field.
  - `Papers.arxiv_2609_18452.two_lt_prop31_const` (`GalSumUpper.lean`), `prop_3_1_counterexample`, `prop_3_1_counterexample_zmod3`, `prop_3_1_counterexample_sigma`, and `prop_3_1_counterexample_sigma_zmod3` (`Errata.lean`).
- **Formalization**:
  - `Papers.arxiv_2609_18452.lemma_3_2` (`GalIntervalResonator.lean`) proves Lemma 3.2 verbatim for all $u > 1$ (including $u \in (1, e]$).
  - `Papers.arxiv_2609_18452.prop31_repaired`, `gammaSupSqf_ge_exp` (`GalSumLower.lean`), and `prop31_repaired_sigma`, `gammaSupSqfSigma_ge_exp` (`GalSumSigmaLower.lean`) prove Proposition 3.1 with the sharp extremal constant $2 e^{-\kappa}$ for all $\kappa \ge 0$ (uniformly on $[0, K]$).
  - `Papers.arxiv_2609_18452.theorem_1_1_repaired_kappa`, `theorem_1_1_repaired_kappa_max`, and `theorem_1_1_repaired_kappa_complex` (`Theorem11Sigma.lean`) prove the unified sharp Repaired Theorem 1.1 for all $\kappa \ge 0$ with constant $2 e^{-\kappa}\sqrt{(1/2 - \varepsilon)\ln q}$ (with the $\kappa = 0$ specialization also in `CentralValues.lean`).
  - `Papers.arxiv_2609_18452.theorem_1_2_sharp`, `theorem_1_2`, `theorem_1_2_max`, and `theorem_1_2_complex` (`NearCentralValues.lean`) retain the auxiliary v2 Section 5 rescaled-resonator bound with constant $e^{-3\kappa}\sqrt{(1/2 - \varepsilon)\ln q}$.

---

### 3. Removed Lemma 5.1 of `arXiv:2609.18452v2` (`version_2.tex`, lines 999–1027; removed in `arXiv:2609.18452v3`)

- **Source statement (`version_2.tex` only)**: In `arXiv:2609.18452v2` (before the paper was reorganized in `arXiv:2609.18452v3` / `New_version.tex`), Section 5.1 defined $\sigma = 1/2 + \kappa / \ln_2 \mathcal{N}$, $\Theta_k = \frac{a' (\ln \mathcal{N})^{2 - 2\sigma}}{k^2 (\ln_3 \mathcal{N})^{2 - 2\sigma}}$, and $1 < a' < 1/\gamma'$, and Lemma 5.1 asserted that the resonator support $\mathcal{R}$ (squarefree products having at most $\lfloor \Theta_k \rfloor$ prime factors in each block $\mathbb{P}_k$, $1 \le k \le \lfloor (\ln_2 \mathcal{N})^{\gamma'} \rfloor$) satisfies $|\mathcal{R}| \le \mathcal{N}$ for all sufficiently large $\mathcal{N}$. Section 5 and Lemma 5.1 were removed in `arXiv:2609.18452v3`.
- **Note**: Since $|\mathbb{P}_k| \asymp q^k \ln \mathcal{N}$ and $(\ln \mathcal{N})^{2 - 2\sigma} = e^{-2\kappa} \ln \mathcal{N}$, one has $\ln(|\mathbb{P}_k| / \Theta_k) = k \ln q + O(\ln_2 \mathcal{N})$, so $\ln |\mathcal{R}| \ge \sum_{k \le K} \lfloor \Theta_k \rfloor \ln(|\mathbb{P}_k| / \lfloor \Theta_k \rfloor) \sim (a' \gamma' e^{-2\kappa} \ln q)\ln \mathcal{N}$. Whenever $1 < a' < 1/\gamma'$ and $a' \gamma' e^{-2\kappa} \ln q > 1$ (for example $q = 5$, $\kappa = 1/10$, $\gamma' = 4/5$, $a' = 6/5$), $|\mathcal{R}| > \mathcal{N}$ for all sufficiently large $\mathcal{N}$. Note that `lemma_5_1_counterexample` refutes **Lemma 5.1 of v2**, not **Lemma 3.2 of v3**.
- **Lean counterexample**: `Papers.arxiv_2609_18452.lemma_5_1_counterexample` and `Papers.arxiv_2609_18452.lemma_5_1_counterexample_exists` in `Papers/arxiv_2609_18452/Errata.lean`.
- **Formalization**: Rescaling $\psi(P)$ and $\Theta_k$ by $(\ln q)^{-1}$ (`nearPsiPrime`, `nearPsi`, `nearTheta` in `NearCentralDefs.lean`) yields $|\mathcal{R}| \le \mathcal{N}$ uniformly across all finite fields (`card_nearResonatorSet_le_uniform`, `card_nearResonatorSet_le` in `NearCentralResonator.lean`) while preserving Lemmas 5.2–5.4 (`NearCentralLemmas.lean`), establishing the auxiliary v2 bound `theorem_1_2_sharp` (`NearCentralValues.lean`).

## Source & Attribution

- **Title**: *Extreme Values of Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$*
- **Author(s)**: Ahammad Mostafa Hossain
- **Copyright**: Copyright © 2026 Ahammad Mostafa Hossain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18452 (`arXiv:2609.18452v3`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical sections (Sections 1–5) of `arXiv:2609.18452v3` (`New_version.tex`), together with the auxiliary $(\ln q)^{-1}$-rescaled near-central resonator framework from `arXiv:2609.18452v2` (`version_2.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Main Results Proved Verbatim**:
  - **Lemma 3.2 (Section 3.1 of `New_version.tex`)**: General interval resonator cardinality bound $|\mathfrak{R}| \le \mathcal{N}$ for every $u > 1$ (including $u \in (1, e]$) under $c \gamma \ln u < 1$ (`lemma_3_2` in `GalIntervalResonator.lean`).
  - **Theorem 1.2 & Remark (Section 5 of `New_version.tex`; numbered Theorem 1.3 and Remark 1.6 in v2, hence the Lean names `theorem_1_3_part1`, `theorem_1_3_part2`)**: Extreme values of $\ln L(\sigma, \chi_P)$ (`theorem_1_3_part1`) and lower bounds on the large-value proportion $\Phi_{\mathbf{N}}(\sigma, \xi)$ (`theorem_1_3_part2`, writing $\xi$ in $\tau_{\xi, \mathbf{N}}$ as in Section 5 and $q^{\mathbf{N}}$ for the norm $|P|$ of $P \in \mathcal{P}_{\mathbf{N}}$ in $|P|^{-\frac{1}{2}(1 - \xi \alpha_q(b)) + o(1)}$) in the critical strip $1/2 < \sigma < 1$, together with the $b \to 1^-$ limit (`betaQSigma_tendsto_atTop_one`) and strict comparison against Lumley's 2021 constant (`lumleyBeta_lt_betaQSigma_limit`) in `CriticalStripValues.lean`.
- **Statements Repaired from Source Discrepancies** (documented in `## Formalization Notes` and `Papers/arxiv_2609_18452/Errata.lean`):
  - **Lemma 2.4**: Sharp square character sum $\pi_q(n) - \mathbf{d}(A)/n \le \sum_{P \in \mathcal{P}_n} \chi_P(A^2) \le \pi_q(n)$ (`sum_quadChar_sq_eq_card_sub_dvd`, `sum_quadChar_sq_bounds` in `QuadraticCharSum.lean`).
  - **Proposition 3.1 & Theorem 1.1 (all $\kappa \ge 0$)**: The literal Proposition 3.1 constant $e^{-\kappa}\sqrt{\frac{\sqrt{q}+1}{\sqrt{q}-1}\ln q}$ (strictly exceeding $2 e^{-\kappa}$ for all $q > 1$ and $\kappa \ge 0$) is refuted for generalized squarefree Gál sums $S_\sigma$ for **every** $\kappa \ge 0$ (`galSumSigma_sqf_upper_bound`, `prop31_refutation_sigma` in `GalSumUpper.lean`; `prop_3_1_counterexample`, `prop_3_1_counterexample_sigma`, `prop_3_1_counterexample_sigma_zmod3` in `Errata.lean`). The sharp repaired squarefree Gál-sum extremal constant at $\sigma = 1/2 + \kappa / \ln_2 \mathcal{N}$ is $2 e^{-\kappa}$ uniformly for $\kappa \in [0, K]$ (`prop31_repaired_sigma`, `gammaSupSqfSigma_ge_exp` in `GalSumSigmaLower.lean`; matching upper bound `gammaSupSqfSigma_le_exp` in `GalSumUpper.lean`), yielding the unified sharp Repaired Theorem 1.1 with constant $2 e^{-\kappa}\sqrt{(1/2 - \varepsilon)\ln q}$ for all $\kappa \ge 0$ (`theorem_1_1_repaired_kappa`, `theorem_1_1_repaired_kappa_max`, `theorem_1_1_repaired_kappa_complex` in `Theorem11Sigma.lean`; $\kappa = 0$ specialization in `CentralValues.lean`).
  - **Auxiliary v2 Section 5 ($\kappa > 0$)**: Retained in `NearCentralValues.lean` (`theorem_1_2_sharp`, `theorem_1_2`, `theorem_1_2_max`, `theorem_1_2_complex`) with exponent constant $e^{-3\kappa}\sqrt{(1/2 - \varepsilon)\ln q}$ via the $(\ln q)^{-1}$-rescaled resonator framework.

## Section-to-Module Mapping

| Paper Section (`New_version.tex`) | Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2 (Lemmas 2.3, 2.5) | `PaperLib/NumberTheory/FunctionField/PrimePolyAsymptotics.lean` | `monicIrreduciblesLeFinset`, `polyZeta`, `abs_monicIrreducibleCount_sub_div_le`, `sum_monicIrreduciblesLeFinset_inv_polyNorm_rpow_asymp` |
| Section 2 (Lemmas 2.2, 2.4) | `PaperLib/NumberTheory/FunctionField/QuadraticCharSum.lean` | `quadChar`, `abs_sum_quadChar_le_of_not_isSquare`, `sum_quadChar_sq_eq_card_sub_dvd` |
| Section 2 (Lemma 2.1, Eq. 5.1) | `PaperLib/NumberTheory/FunctionField/QuadraticLFunction.lean` | `quadLPoly`, `quadLFunction`, `quadLFunctionReal`, `quadLFunctionReal_approx_fe_of_odd`, `abs_log_quadLFunctionReal_sub_primeSum_le` |
| Section 3 (Gál's sum $S_\sigma$ & sharp upper bound, all $\kappa \ge 0$) | `Papers/arxiv_2609_18452/GalSumMatrix.lean`, `GalSumUpper.lean` | `galSum`, `galSumSigma`, `gammaSup`, `gammaSupSqf`, `gammaSupSqfSigma`, `galSumSigma_sqf_upper_bound`, `gammaSupSqfSigma_le_exp`, `prop31_refutation`, `prop31_refutation_sigma`, `two_lt_prop31_const` |
| Section 3.1 (Verbatim Lemma 3.2 for general $u > 1$) | `Papers/arxiv_2609_18452/GalIntervalResonator.lean` | `galIntervalCutoff`, `galIntervalPrimes`, `galIntervalBlockSet`, `galIntervalResonatorSet`, `card_galIntervalResonatorSet_eq_prod`, `lemma_3_2` |
| Section 3 (Repaired Prop. 3.1 for $\sigma = 1/2$ and all $\kappa \ge 0$) | `Papers/arxiv_2609_18452/GalSumLower.lean`, `GalSumSigmaLower.lean` | `galResonatorSet`, `card_galResonatorSet_le`, `prop31_repaired`, `gammaSupSqf_ge_exp`, `galSumSigma_galResonatorSet_ratio_lower`, `prop31_repaired_sigma`, `gammaSupSqfSigma_ge_exp` |
| Section 4 (Unified Repaired Theorem 1.1 for all $\kappa \ge 0$, and $\kappa = 0$) | `Papers/arxiv_2609_18452/CentralValues.lean`, `Theorem11Sigma.lean` | `centralResonator`, `centralS1`, `centralS2`, `centralS2Sigma`, `centralS2Sigma_eq_add`, `theorem_1_1_repaired`, `theorem_1_1_repaired_kappa`, `theorem_1_1_repaired_kappa_max`, `theorem_1_1_repaired_kappa_complex` |
| v2 Section 5.1 (Auxiliary rescaled near-central resonator) | `Papers/arxiv_2609_18452/NearCentralDefs.lean`, `NearCentralResonator.lean`, `NearCentralLemmas.lean` | `nearSigma`, `nearPsi`, `nearResonatorSet`, `nearAN`, `card_nearResonatorSet_le_uniform`, `nearAN_lower_uniform`, `sum_not_mem_nearResonatorSet_le_uniform`, `sum_small_divisor_le_uniform` |
| v2 Section 5.2 (Auxiliary near-central moments & $\kappa > 0$ bound) | `Papers/arxiv_2609_18452/NearCentralMoments.lean`, `NearCentralValues.lean` | `nearResonator`, `nearS1`, `nearS2`, `nearS2_eq_add`, `nearS2_div_nearS1_ge`, `theorem_1_2_sharp`, `theorem_1_2`, `theorem_1_2_max`, `theorem_1_2_complex` |
| Section 5 (Theorem 1.2 & Remark) | `Papers/arxiv_2609_18452/CriticalStripResonator.lean`, `CriticalStripValues.lean` | `alphaQ`, `betaQ`, `betaQSigma`, `critResonator`, `critS1`, `critS2`, `critTau`, `critProportion`, `lumleyBeta`, `theorem_1_3_part1`, `theorem_1_3_part2`, `betaQSigma_tendsto_atTop_one`, `lumleyBeta_lt_betaQSigma_limit` |
| Formalization Notes Counterexamples | `Papers/arxiv_2609_18452/Errata.lean` | `lemma_2_4_vanishing_witness`, `lemma_2_4_counterexample`, `prop_3_1_counterexample`, `prop_3_1_counterexample_zmod3`, `prop_3_1_counterexample_sigma`, `prop_3_1_counterexample_sigma_zmod3`, `lemma_5_1_counterexample`, `lemma_5_1_counterexample_exists` |
