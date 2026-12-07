# The Asymptotics of Language Model Alignment with Memory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Haricharan Balasundaram and V. Arvind Rameshwar,
*"The Asymptotics of Language Model Alignment with Memory"* (`arXiv:2610.01828v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All formalization notes below refer to the compiled source of
Haricharan Balasundaram and V. Arvind Rameshwar,
*"The Asymptotics of Language Model Alignment with Memory"* (`arXiv:2610.01828v1`).
Machine-checked counterexamples and sharp amended statements are formalized in
`Papers/arxiv_2610_01828/Errata.lean`.

### 1. Sign of the Log-Partition Term in Section 5, Eq. (`eq:temp`)

- **Location**: `main_content.tex`, Section 5, lines 375–377.
- **Note**: Expanding $d_{\mathrm{KL}}(q^{\mathrm{best}}_{n, m}, q_\beta)$ via
  $q_\beta(y^{m+1}) = Q(y^{m+1}) \exp(\beta r(y^{m+1})) / \bigl(\pi^\top (G_\beta)^m \mathbf{1}_{|\mathcal{Y}|}\bigr)$,
  the source writes a minus sign before $\log\bigl(\pi^\top (G_\beta)^m \mathbf{1}_{|\mathcal{Y}|}\bigr)$:
  $$d_{\mathrm{KL}}(q^{\mathrm{best}}_{n, m}, q_\beta) = d_{\mathrm{KL}}(q^{\mathrm{best}}_{n, m}, Q) - \beta\,\mathbb{E}_{q^{\mathrm{best}}}[r(Y^{m+1})] - \log\bigl(\pi^\top (G_\beta)^m \mathbf{1}_{|\mathcal{Y}|}\bigr).$$
  Because $-\log(\exp(\beta r)/Z) = -\beta r + \log Z$, the log-partition term carries a **plus**
  sign (which is used on line 411 of `main_content.tex` to obtain $\delta - \beta s_\delta + \log(\lambda_\beta) = 0$).
- **Counterexample (`erratum_eq_temp_counterexample`)**: On $\mathcal{Y} = \mathrm{Fin}\,2$ with
  uniform stationary primitive $\pi = (1/2, 1/2)$ and $P_{ij} = 1/2$, non-constant positive reward
  $r_{ij} = 2$ if $i = j$ else $1$, $m = 1$, $N = 1$ (Best-of-$2$), and $\beta = \log 2 > 0$,
  all standing assumptions hold with $d_{\mathrm{KL}}(q_\beta, Q) > 0$ and
  $d_{\mathrm{KL}}(p_\beta, P) > 0$, $\pi^\top G_\beta^1 \mathbf{1} = 3$, and the printed
  minus-sign formula strictly underestimates $d_{\mathrm{KL}}(q^{\mathrm{best}}_{2, 1}, q_\beta)$
  by $2 \log 3 > 0$.
- **Formalized statement**: `discreteKLDiv_bestOfNMarkovSeqDist_tiltedSeqDist_eq` in
  `Papers/arxiv_2610_01828/AsymptoticAlignment.lean`.

### 2. Sign Claim $b = \frac{1}{\beta}\log(n A_\beta) > 0$ in Appendix L

- **Location**: `appendices_content.tex`, Appendix L, line 362.
- **Note**: In the proof of Theorem 2.6 (`thm:continuous_KL_separation`), the shift parameter
  $b = \frac{1}{\beta}\log(n A_\beta)$ is asserted to satisfy $b > 0$. In general $b \in \mathbb{R}$
  may be zero or negative whenever $n A_\beta \le 1$.
- **Counterexample (`erratum_appendixL_b_nonpos_counterexample`)**: In Example 2.1 on $(0, 1]$ with
  $N = 2$ ($n = 1$ in $0$-indexed notation), $\beta = 1$, and $b = -1$, all hypotheses of
  Theorem 2.6 hold ($q^{\mathrm{best}}_{2, 1} = q_1$ $Q$-a.e.), while
  $\frac{1}{\beta}\log(2 A_1) = -1 < 0$.
- **Formalized statement**: `contBestOfNMeasure_eq_contTiltedMeasure_iff` in
  `Papers/arxiv_2610_01828/OneStepContinuous.lean`.

### 3. Sign of $(n - 1)/n$ in Appendix L

- **Location**: `appendices_content.tex`, Appendix L, line 390.
- **Note**: The source writes
  $$\log\Bigl(\frac{n - 1}{\beta}\cdot\frac{\beta n}{n - 1}\Bigr) + \frac{1}{n} - 1 = \log(n) + \frac{n - 1}{n},$$
  misprinting $\frac{1}{n} - 1 = -\frac{n - 1}{n}$ as $+\frac{n - 1}{n}$ (whereas Eq. `(12)` and
  Example 2.1 in `main_content.tex` state $\log(n) - \frac{n - 1}{n}$).
- **Counterexample (`erratum_appendixL_kl_sign_counterexample`)**: In Example 2.1 with $N = 2$,
  $d_{\mathrm{KL}}(q_\beta, Q) = \log 2 - \frac{1}{2} \ne \log 2 + \frac{1}{2}$.
- **Formalized statement**: `toReal_klDiv_contTiltedMeasure_of_eq_contBestOfNMeasure` in
  `Papers/arxiv_2610_01828/OneStepContinuous.lean`.

### 4. Denominator Power in Appendix M

- **Location**: `appendices_content.tex`, Appendix M, line 414.
- **Note**: The source writes $\mathbb{P}(f(X) = \frac{i}{d}) = \frac{i^n - (i - 1)^n}{d} = q^{\mathrm{best}}_{n, 1}(y_i)$,
  omitting the exponent $n$ in the denominator $d^n$ (cf. Eq. `(34)` on line 465 of `main_content.tex`).
- **Counterexample (`erratum_appendixM_denom_counterexample`)**: For $d = 2$, $n = 2$, and $i = 2$,
  $q^{\mathrm{best}}_{2, 1}(y_2) = \frac{2^2 - 1^2}{2^2} = \frac{3}{4}$, whereas
  $\frac{2^2 - 1^2}{2} = \frac{3}{2}$.
- **Formalized statement**: `bestOfNDist_uniformGridDist` in
  `Papers/arxiv_2610_01828/OneStepDiscrete.lean`.

## Source & Attribution

- **Title**: *The Asymptotics of Language Model Alignment with Memory*
- **Author(s)**: Haricharan Balasundaram, V. Arvind Rameshwar
- **Copyright**: Copyright © 2026 Haricharan Balasundaram, V. Arvind Rameshwar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.01828 (`arXiv:2610.01828v1`); arXiv cs.CL (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries in
`arXiv:2610.01828v1` (Sections 2–6 and Appendices A–N) are formalized and proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
In particular, the Markovian Sanov large deviation principle (`Theorem 4.1`, cited from
Dembo–Zeitouni §3.1.3), the contraction principle (`Theorem 2.4`), and the single-step
Best-of-$n$ KL-divergence bound (`Beirami et al. Theorem 3.1`) are proved unconditionally.
Figure 1 (`fig:KL_separation_vs_d`, `1.pdf`) is a numerical
illustration of `Theorem 2.7` at $n = 10$ (its axis/legend label reverses the KL argument order
and plots the reference curve $1/(8d^2)$ rather than Theorem 2.7's asymptotic constant
$\frac{n}{8(n-2)d^2} = \frac{5}{32d^2}$).

## Module Map

### Supporting Probability & Large-Deviation Infrastructure (`PaperLib/`)

- `PaperLib/Probability/LargeDeviations/MarkovSanov.lean`: finite-state empirical pair
  measures (`empiricalPairMeasure`, `seqEmpiricalPairMeasure`), shift invariance
  (`IsShiftInvariantPair`), Markov pair KL divergence (`markovKLDiv`), good rate function
  `markovSanovRate`, and exponentially tilted matrices (`tiltedMatrix`).
- `PaperLib/Probability/LargeDeviations/MarkovSanovLDP.lean`: tilted log-Perron root
  (`tiltedLogPerronRoot`), Donsker–Varadhan / Fenchel–Legendre variational duality
  (`markovSanovRateMatrix_eq_iSup`), pair-chain ergodic theorem, and the full Markovian Sanov
  LDP (`hasLDP_empiricalPairMeasure_markovChainLaw`).

### Paper Formalization (`Papers.arxiv_2610_01828`)

- `Papers/arxiv_2610_01828.lean`: top-level barrel module re-exporting all submodules.
- `Papers/arxiv_2610_01828/ProblemSetup.lean`: Markovian LM sequence distribution
  (`markovSeqDist`, `Assumption 2.1`), locally decomposed rewards (`decomposedReward`,
  `Assumption 2.2`), exponentially tilted matrices and distributions (`tiltedTransitionMatrix`,
  `expTiltedDist`, `tiltedSeqDist`), `(KL-RL)` optimality (`IsKLFeasible`, `IsKLRLOptimal`) via
  canonical `InformationTheory.discreteKLDiv`, and Best-of-$n$ sampling (`bestOfNIndex`,
  `bestOfNSample`, `bestOfNDist`, `discreteKLDiv_bestOfNDist_le_log`).
- `Papers/arxiv_2610_01828/KLConstrainedRL.lean`: Gibbs variational optimality of $q_\beta$
  (`Theorem 2.1`), non-stationary backward-potential Markov representation (`Theorems 2.2, 3.1`),
  and stationary flow `(KL-RL with Flow)` solution (`Theorem 3.2`).
- `Papers/arxiv_2610_01828/LongTermBehavior.lean`: cumulant log-Perron sensitivity
  $s_\delta = \Lambda'_\beta$ (`Theorem 3.3`), Perron–Frobenius power asymptotics
  $G_\beta^n = \lambda_\beta^n h g^\top + o(\lambda_\beta^n)$ (`Lemma 3.4`), and convergence of
  non-stationary tilted transition matrices $p^{(t)} \to p$ (`Theorems 3.5, 2.3`).
- `Papers/arxiv_2610_01828/AverageRewardLDP.lean`: Markovian Sanov LDP for empirical pair
  transitions (`Theorem 4.1`), contraction LDP and properties of the average-reward rate
  function (`Theorem 2.4`), and flow-rate duality $s_\delta = t_\delta$ (`Lemma 4.2`).
- `Papers/arxiv_2610_01828/AsymptoticAlignment.lean`: convergence in probability and expectation
  of Best-of-$\exp(m\delta)$ average rewards (`Lemma 5.1` and `Corollary 5.2`), log-Perron
  Legendre identity (`Lemma 5.3`), and asymptotic KL equivalence
  $\lim_{m \to \infty} \frac{1}{m} d_{\mathrm{KL}}(q^{\mathrm{best}}_{n, m}, q_\beta) = 0$
  (`Theorem 2.5`).
- `Papers/arxiv_2610_01828/OneStepContinuous.lean`: single-step ($m = 1$) continuous conditional
  invariance (`Lemma 6.1`, `Corollary 6.2`), Best-of-$n$ Radon–Nikodym derivative (`Lemma 6.3`),
  shifted-exponential characterization of zero KL separation (`Theorem 2.6`, `Remark 6.1`), and
  the uniform-logarithmic example (`Example 2.1`).
- `Papers/arxiv_2610_01828/OneStepDiscrete.lean`: single-step discrete uniform alignment on
  $\mathcal{Y}_d = \{1/d, \dots, d/d\}$, majorization and data-processing KL bound (`Lemma 6.4`),
  and asymptotic $\frac{n}{8(n-2)d^2} + O(1/d^3)$ KL separation (`Theorem 2.7`).
- `Papers/arxiv_2610_01828/Errata.lean`: machine-checked counterexamples and adjusted formulations for
  source typographical discrepancies in `arXiv:2610.01828v1` (documented in `## Formalization Notes`).
