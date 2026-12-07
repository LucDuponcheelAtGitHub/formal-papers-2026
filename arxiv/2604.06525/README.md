# Stochastic Auto-conditioned Fast Gradient Methods with Optimal Rates (`arXiv:2604.06525`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yao Ji and Guanghui Lan, *Stochastic Auto-conditioned Fast Gradient Methods with Optimal Rates* (`arXiv:2604.06525`, math.OC, 2026).

## Formalization Notes

All entries below refer to the compiled LaTeX source `main.tex` of Yao Ji and Guanghui Lan, *Stochastic Auto-conditioned Fast Gradient Methods with Optimal Rates* (`arXiv:2604.06525`, submitted 2026-04-14). Each item is accompanied by a compiling counterexample on genuine canonical carriers in `Papers/arxiv-2604.06525/ErrataCounterexamples.lean` and a proved amended statement.

### 1. One-step descent equality on `{ΔG = 0}` (Lemma 2, `main.tex` L912–924)

- **Source statement**: Claims that
  $$\langle \nabla f(x_{k-1}), z_{k-1}-z\rangle - \tau_{k-1}[f(x_{k-1})-f(x_{k-2})] - \langle \nabla f(x_{k-1}), x_{k-1}-z\rangle = \frac{\tau_{k-1}}{2}\|\Delta G(x_{k-1}, \bar{\xi}_{k-1})\|^2\,\mathbb{E}_{\hat{\xi}_{k-1}}[\bar{L}_{k-1}^{-1}\mid \mathcal{F}_{k-4/3}]$$
  holds almost surely everywhere.
- **Note**: On the event $\{\Delta G(x_{k-1}, \bar{\xi}_{k-1}) = 0\}$ when $f(x_{k-2}) - f(x_{k-1}) - \langle \nabla f(x_{k-1}), x_{k-2}-x_{k-1}\rangle > 0$, the right-hand side vanishes while the left-hand side equals $\tau_{k-1}[f(x_{k-2}) - f(x_{k-1}) - \langle \nabla f(x_{k-1}), x_{k-2}-x_{k-1}\rangle] > 0$, even when Assumptions 1 and 2 hold everywhere with $T(x_{k-1}, \hat{\xi}_{k-1}) > 0$.
- **Counterexample**: `Papers.arxiv_2604_06525.counterexample_descent_one_step_equality` (`ErrataCounterexamples.lean`) on $E = \mathbb{R}$, $f(x) = x^2/2$, unbiased $\Delta G \in \{0, 2\}$ under a fair coin, and $T = 1/2$.
- **Formalized statement**: `Papers.arxiv_2604_06525.descent_one_step_equality_and_ge` (`OneStepAnalysis.lean`) proves that equality holds almost surely on $\{\Delta G \neq 0\}$ and $\ge$ holds everywhere, which suffices for all downstream steps.

### 2. Omitted factor `1/2` in the one-step recursion (Lemma 4, `main.tex` L1082–1101)

- **Source statement**: The intermediate inequality in the proof of Lemma 4 (L1097–1098) writes $+\eta_k \tau_{k-1} (\tilde{L}_{k-1} - L_{k-1}) \|x_{k-1} - x_{k-2}\|^2$ on the right-hand side, omitting the factor $1/2$ that appears in L1160 and reappears in the corresponding intermediate step of Proposition 1 (L1291).
- **Note**: Whenever $\tilde{L}_{k-1} < L_{k-1}$, omitting the factor $1/2$ makes the right-hand side strictly smaller than the left-hand side.
- **Counterexample**: `Papers.arxiv_2604_06525.counterexample_prop_main_recursion` (`ErrataCounterexamples.lean`) on $E = \mathbb{R}$, $f(x) = x^2/2$, $h = 0$, $\beta = 1/2$, $\gamma = 0$, $\zeta = \tau = 1$, $\eta_{k-1} = 1$, $\eta_k = 1/80$, $T = 1/20$, $z = 1$.
- **Formalized statement**: `Papers.arxiv_2604_06525.one_step_recursion` (`OneStepAnalysis.lean`) restores the factor $1/2$ on $\frac{1}{2}\eta_k\tau_{k-1}(\tilde{L}_{k-1} - L_{k-1})\|x_{k-1} - x_{k-2}\|^2$.

### 3. Anytime stepsize lower bound and downstream rate factor (Lemma 6, `main.tex` L1353–1361; Theorems 3.2, 3.3, and 3.4)

- **Source statement**: Lemma 6 claims that under the anytime stepsize recurrence in Section 3.1.2, $\eta_N \ge \frac{15}{16}\cdot\frac{N}{32\hat{L}_{N-1}}$ for all $N \ge 2$, where $\hat{L}_{N-1} = \max\{\frac{1}{64(1-\beta)\eta_1}, \bar{L}_1, \dots, \bar{L}_{N-1}\}$. Theorem 3.2 (`main.tex` L689), Theorem 3.3 (`main.tex` L751), and Theorem 3.4 (`main.tex` L870) substitute this bound to obtain $O(\mathcal{L} D_0^2 / (\beta N^2))$ with constant $20$.
- **Note**: The multiplicative growth factor $\frac{(k-1)(k+2-\beta)}{k^2}$ in the anytime stepsize recurrence telescopes to $\Theta(\Gamma_N N) = \Theta(N^{1-\beta})$ rather than $\Theta(N)$. Consequently, the claimed inequality fails at $N = 2$ (when $\bar{L}_1 = 0$) and fails asymptotically by a factor of $N^\beta \to \infty$ even on the unit-smooth case $\bar{L}_k \equiv 1$ with $\eta_1 = 1$.
- **Counterexamples**: `Papers.arxiv_2604_06525.counterexample_stepsizeAnytime_lowerbound` (base-step failure at $N = 2$) and `Papers.arxiv_2604_06525.counterexample_stepsizeAnytime_lowerbound_asymptotic` (asymptotic failure for arbitrary $C > 0$ on $\bar{L}_k \equiv 1$, $\eta_1 = 1$) in `ErrataCounterexamples.lean`.
- **Amended statements**:
  - `stepsizeAnytime_lower_bound_sharp` and `stepsizeAnytime_lower_bound_paper_hatL` (`ElementaryBounds.lean`) establish the sharp telescoping lower bound $\eta_N \ge \frac{\Gamma_N(1+1/N)((N+2-\beta)/2)}{48\hat{L}_{N-1}^*}$.
  - `theorem_anytime_expectation` (`InExpectationAnytime.lean`), `theorem_variance_adaptive_expectation` (`InExpectationAnytime.lean`), and `theorem_highProb_convergence` (`HighProbability.lean`) establish the corresponding optimality-gap bounds carrying the factor $((N+2)/2)^\beta$ with constants $96$ (in terms of $\hat{L}^*_N$) and $576$ (in terms of $\hat{L}_N$).

### 4. Linear vs. squared `v_i` normalization in `a_k` and `v_k^{max}` (Lemma 7 and Corollary 1, `main.tex` L630, L847, L1383, L1426, L1806, L2003)

- **Source statement**: Assumption 3 (L440), Assumption 4 (L840), and the definition of $v_{k-1}^{\max}$ in Section 3.1.1 (L476) treat $v_k$ as a variance (so $v_{k-1}^{\max} = \max_{0 \le i \le k-1} v_i$), and the conditional-variance step in Lemma 7 (L1410) uses $a_{k-1} \ge \tilde{c} v_{k-1}/\beta$. However, the definition of $a_{k-1}$ in Lemma 7 (L1383, and Corollary 1 at L630, Theorem 3.4 at L847, and L1426, L1806, L2003) writes $a_{k-1} = \max_{0 \le i \le k-1}\{\tilde{c} v_i^2/\beta\}$ (squaring $v_i$).
- **Note**: For $0 < v_i < 1$, squaring $v_i$ makes $a_{k-1}$ smaller by a factor of $v_i$, causing the smoothness-variance normalization inequality in Lemma 7 to fail.
- **Counterexample**: `Papers.arxiv_2604_06525.counterexample_squared_v_normalization` (`ErrataCounterexamples.lean`) with $v_0 = v_1 = 1/4$, where the left-hand side of the normalization inequality is four times the right-hand side under the squared formula.
- **Formalized statement**: `vMax` and `aSeq` (`Defs.lean`) use the linear normalization $a_k = (\tilde{c}/\beta)\max_{0 \le i \le k} v_i$, under which `exp_smoothness_var_normalize` (`ConditionalMoments.lean`) proves Lemma 7.

### 5. Relaxed `η_{k-1}^2` weighting in the gradient-noise sum lemmas (Lemmas 8, 10, and 11, `main.tex` L1437, L1697, L1875)

- **Source statement**: Bounding the relaxed noise sum $\mathbb{E}[\sum_k \frac{8\eta_{k-1}^2\|\Delta_k\|}{a_{k-1}\beta\Gamma_{k-1}}]$ by $\frac{8\beta\tilde{D}^2}{c a_0}$ (Lemma 8, L1437), $\frac{8\beta(N+1)^\beta\tilde{D}^2}{2^\beta c a_0}$ (Lemma 10, L1697), or $\frac{32\beta(N+1)^\beta\tilde{D}^2}{2^\beta c a_0}$ (Lemma 11, L1875).
- **Note**: The first term of $\|\Delta_k\|$ involves the batch size $m_k$, which scales with $\eta_k^2$ rather than $\eta_{k-1}^2$. When $\bar{L}_{k-1}$ is large so that $\eta_k = \frac{k-1}{16\bar{L}_{k-1}} \ll \eta_{k-1}$, $m_k$ drops to $1$ while $\eta_{k-1}^2 \sigma_{k-1}^2 / m_k$ can exceed the claimed upper bound by an arbitrary factor. (Additionally, L1437 and L1697 omit a factor of $4$ relative to the four summands of $\|\Delta_k\|$, whereas L1512, L1772, and L1875 write $32\beta$.)
- **Counterexample**: `Papers.arxiv_2604_06525.counterexample_noise_sum_relaxed` (`ErrataCounterexamples.lean`) with $\bar{L}_1 = 10^4$, $\eta_1 = 1$, $\sigma_1 = 10$, where $m_2 = 1$ satisfies the batch-size rule yet $8\eta_1^2 \sigma_1^2 / (a_0 \beta) > 32\beta\tilde{D}^2 / (c a_0)$.
- **Amended statements**: `prop_main_trajectory_unrelaxed` (`TrajectoryBound.lean`), `fixedN_noise_sum_bound` (`FixedNPrep.lean`), and `anytime_noise_sum_bound_stopped` (`AnytimeStopped.lean`) retain the unrelaxed weight $16\beta\eta_k^2 \Delta_k / (a_{k-1}\zeta_k\Gamma_k(1+\gamma_k))$ directly from the one-step recursion, yielding sharper bounds that still satisfy all downstream master inequalities.

### 6. Missing `ℙ(A_N)^{-1}` factor in conditional expectations (Theorem 3.3, `main.tex` L744–759)

- **Source statement**: Theorem 3.3 states the conditional-expectation bounds $\mathbb{E}[\Psi(x_N) - \Psi(x^*) \mid A_N] \le \frac{20\mathcal{L}D_0^2}{\beta N^2}\max\{\frac{v_{\max}}{v_0}, 1\}$ and $\min_{x^*}\mathbb{E}[\|y_{N+1}-x^*\|^2 \mid A_N] \le D_0^2\max\{\frac{v_{\max}}{v_0}, 1\}$ without dividing by $\mathbb{P}(A_N)$ (and the adaptive batch-size rule for $n_{k+1}$ at L717 writes $\sigma_k^2$ in place of $\hat{\sigma}_k^2$).
- **Note**: Stopping an unconditioned expectation on a rare event $A_N$ bounds $\mathbb{E}[(\Psi(x_N)-\Psi(x^*))\mathbf{1}_{A_N}]$, whereas $\mathbb{E}[\cdot \mid A_N] = \mathbb{P}(A_N)^{-1}\mathbb{E}[\cdot\,\mathbf{1}_{A_N}]$. When $A_N$ has small probability $p$ and correlates with large stochastic-gradient realizations, $\mathbb{E}[\Psi(x_1) - \Psi(x^*) \mid A_1]$ scales as $\Theta(p^{-1})$ and strictly exceeds the unscaled bound.
- **Counterexample**: `Papers.arxiv_2604_06525.counterexample_conditional_expectation_AN` (`ErrataCounterexamples.lean`) with $N = 1$, $f(x) = x^2/2$, $x_0 = x^* = 0$, $\sigma_0^2 = 1/2000$, and $p = 10^{-10}$.
- **Formalized statement**: `Papers.arxiv_2604_06525.theorem_variance_adaptive_expectation` (`InExpectationAnytime.lean`) proves both the indicator-expectation bounds $\int_{A_N} \cdots\,d\mu$ and the conditional-expectation bounds carrying the exact factor $(\mu.\mathrm{real}\,A_N)^{-1}$ whenever $\mu.\mathrm{real}\,A_N > 0$.

### 7. Missing factor `β` in the high-probability martingale difference (Lemma 13, `main.tex` L1983, L1999–2013)

- **Source statement**: The martingale difference definition in Section 4.3 (L1983) writes $\nu_k = \frac{\eta_k}{a_{k-1}m_k\Gamma_k(1+\gamma_k)}\sum_{i=1}^{m_k}\langle G(x_{k-1},\xi_{k,i})-\nabla f(x_{k-1}), x^*-z_{k-1}\rangle$ without the factor $\beta$ that multiplies this term in Proposition 1 (L1222), and Lemma 13 (L1999–2013) claims $\mathbb{P}(E_K) \ge 1 - \exp(-\Lambda^2/3) - 3\exp(-\Lambda)$ using this unscaled $\nu_k$ (and applies deterministic-scale Lemma 12 to random predictable scales).
- **Note**: Without the factor $\beta$ in $\nu_k$, the sum of squared predictable scales grows as $\Omega(\log K)$ independent of $\beta$ rather than $O(\beta((K+2)/2)^{2\beta})$, so for small $\beta$ and large $K$ the threshold of $E_{1,K}$ falls strictly below $\sqrt{V/2}$ at $\Lambda = 5$ where $\exp(-\Lambda^2/3) + 3\exp(-\Lambda) < 1/24$.
- **Counterexample**: `Papers.arxiv_2604_06525.counterexample_highProb_martingale_diff` (`ErrataCounterexamples.lean`).
- **Amended statements**: `hpMartingaleDiff` and `highProb_lemma_martingale_diff` (`HighProbability.lean`) restore the factor $\beta$ matching Proposition 1 and prove the concentration bound rigorously for predictable random scales via `subgaussian_martingale_concentration_predictable` (`PredictableConcentration.lean`).

### 8. Dependence on initial stepsize `η₁` in the deterministic smoothness bound `ℒ` (Theorem 3.1, `main.tex` L496–553)

- **Source statement**: Theorem 3.1 permits an arbitrary $\eta_1 > 0$ (L497, L581) and states $\mathbb{E}[\Psi(x_N) - \Psi(x^*)] \le \frac{32\mathcal{L}D_0^2}{\beta N^2}\max\{\frac{v_{\max}}{v_0}, 1\}$, where $\mathcal{L}$ is a deterministic upper bound on $\bar{L}_k$ (L400), whereas the proof step at L1640 substitutes Lemma 5 using $\hat{L}_N = \max\{\frac{1}{32(1-\beta)\eta_1}, \bar{L}_1, \dots, \bar{L}_N\}$.
- **Note**: When $\eta_1$ is chosen much smaller than $\frac{1}{32(1-\beta)\mathcal{L}}$, the stepsize growth cap keeps $x_N$ close to $x_0$, so $\Psi(x_N) - \Psi(x^*)$ can exceed $\frac{32\mathcal{L}D_0^2}{\beta N^2}$ unless $\mathcal{L}$ is replaced by $\mathcal{L}_0 = \max\{\frac{1}{32(1-\beta)\eta_1}, \mathcal{L}\}$.
- **Counterexample**: `Papers.arxiv_2604_06525.counterexample_fixedN_missing_eta1_in_L` (`ErrataCounterexamples.lean`) on $E = \mathbb{R}$, $f(x) = x^2/2$, $h = 0$, $x_0 = 1$, $x^* = 0$, $\beta = 1/8$, $\mathcal{L} = 1$, $N = 200$, and $\eta_1 = 10^{-6}$.
- **Formalized statement**: `Papers.arxiv_2604_06525.theorem_fixedN_expectation` (`InExpectationFixedN.lean`) states the bound with $\mathcal{L}_0 = \max\{\frac{1}{32(1-\beta)\eta_1}, \mathcal{L}\}$ (which equals $\mathcal{L}$ whenever $\eta_1 \ge \frac{1}{32(1-\beta)\mathcal{L}}$).

## Source & Attribution

- **Title**: *Stochastic Auto-conditioned Fast Gradient Methods with Optimal Rates*
- **Author(s)**: Yao Ji, Guanghui Lan
- **Copyright**: Copyright © 2026 Yao Ji, Guanghui Lan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.06525 (`arXiv:2604.06525v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Carriers**: Formulated on a general real Hilbert space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`, specializing to `EuclideanSpace ℝ (Fin n)`), a closed convex nonempty domain `X ⊆ E`, composite objective `Ψ = f + h` with `TauCeti.subdifferential` and `TauCeti.proximalMap` (`PaperLib.Analysis.Variational.MoreauDecomposition`, `PaperLib.Optimization.FirstOrder.ProximalGradient`), and a general probability space `(Ω, mΩ, μ)` with a 3×-resolution filtration `ℱ : Filtration ℕ mΩ`.
- **Source repairs**: Several intermediate lemmas and final statements in `arXiv:2604.06525` require sharp mathematical repairs (for instance, the `Θ(Γ_N N / L̂_{N-1})` scaling of the anytime stepsize, the `(μ.real A_N)⁻¹` conditioning factor in Theorem 3.3, the factor `1 / 2` in the one-step recursion, linear `v_i` variance normalization, and the `β` factor in the high-probability martingale difference). Every discrepancy is documented in `## Formalization Notes` with a compiling Lean counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2604_06525/ErrataCounterexamples.lean) and a proved amended theorem.

## Module Structure

| Module | Paper sections / statements | Key declarations |
|:--- |:--- |:--- |
| [`MartingaleConcentration.lean`](Papers/arxiv_2604_06525/MartingaleConcentration.lean) | Sec. 4.3, Lemma 12 | `subgaussian_martingale_concentration`, `measureReal_sum_mul_gt_le_exp_neg`, `exists_nontrivial_subgaussian_martingale_witness` |
| [`PredictableConcentration.lean`](Papers/arxiv_2604_06525/PredictableConcentration.lean) | Sec. 4.3 (predictable-scale extension) | `condExp_exp_mul_sub_sq_le_one_predictable`, `subgaussian_martingale_concentration_predictable` |
| [`Defs.lean`](Papers/arxiv_2604_06525/Defs.lean) | Sec. 2, Alg. 1, Lemma 9 | `anchoredProxStep`, `reducedGradient`, `norm_reducedGradient_sub_le`, `empLocalSmooth`, `stepsizeFixedN`, `stepsizeAnytime`, `fFull`, `fStep1`, `fStep2` |
| [`ElementaryBounds.lean`](Papers/arxiv_2604_06525/ElementaryBounds.lean) | Sec. 4, Lemma 5, Lemma 6 | `stepsizeFixedN_admissible`, `stepsizeFixedN_lower_bound`, `stepsizeAnytime_admissible`, `stepsizeAnytime_lower_bound_sharp`, `stepsizeAnytime_lower_bound_paper_hatL` |
| [`OneStepAnalysis.lean`](Papers/arxiv_2604_06525/OneStepAnalysis.lean) | Sec. 3 & 4, Lemmas 1–4 | `empLocalSmooth_inv_sub_condExp`, `descent_one_step_equality_and_ge`, `optimality_condition_lemma`, `one_step_recursion` |
| [`TrajectoryBound.lean`](Papers/arxiv_2604_06525/TrajectoryBound.lean) | Sec. 4, Proposition 1 | `prop_main_trajectory_unrelaxed`, `prop_main_trajectory` |
| [`ConditionalMoments.lean`](Papers/arxiv_2604_06525/ConditionalMoments.lean) | Sec. 4.2, Lemma 7 | `condExp_batchAvg_eq_of_unbiased`, `condExp_batchAvg_sq_le`, `exp_martingale_inner_zero`, `exp_smoothness_var_normalize` |
| [`FixedNPrep.lean`](Papers/arxiv_2604_06525/FixedNPrep.lean) | Sec. 4.2.1, Lemma 8 | `fixedN_noise_sum_bound`, `fixedN_horizon_bound` |
| [`InExpectationFixedN.lean`](Papers/arxiv_2604_06525/InExpectationFixedN.lean) | Sec. 3.1.1 & 4.2.1, Theorem 3.1, Corollary 1 | `theorem_fixedN_master`, `theorem_fixedN_expectation`, `corollary_fixedN_weak_guarantee` |
| [`AnytimeStopped.lean`](Papers/arxiv_2604_06525/AnytimeStopped.lean) | Sec. 4.2.2–4.2.3, Lemma 10, Lemma 11 | `prop_main_trajectory_stopped`, `anytime_noise_sum_bound_stopped`, `initial_z1_U0_bound` |
| [`InExpectationAnytime.lean`](Papers/arxiv_2604_06525/InExpectationAnytime.lean) | Sec. 3.1.2–3.1.3 & 4.2.2–4.2.3, Theorem 3.2, Theorem 3.3 | `anytime_stopped_master`, `theorem_variance_adaptive_expectation`, `theorem_anytime_expectation` |
| [`HighProbability.lean`](Papers/arxiv_2604_06525/HighProbability.lean) | Sec. 3.2 & 4.3, Lemma 13, Theorem 3.4 | `highProb_lemma_martingale_diff`, `theorem_highProb_convergence` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2604_06525/ErrataCounterexamples.lean) | Formalization notes counterexamples for `## Formalization Notes` | `counterexample_descent_one_step_equality`, `counterexample_prop_main_recursion`, `counterexample_stepsizeAnytime_lowerbound`, `counterexample_stepsizeAnytime_lowerbound_asymptotic`, `counterexample_squared_v_normalization`, `counterexample_noise_sum_relaxed`, `counterexample_conditional_expectation_AN`, `counterexample_highProb_martingale_diff`, `counterexample_fixedN_missing_eta1_in_L` |
| [`NonVacuityWitnesses.lean`](Papers/arxiv_2604_06525/NonVacuityWitnesses.lean) | Joint intended-domain witnesses on `ℝ²` | `witness_fixedN_expectation_and_weak_guarantee`, `witness_anytime_variance_adaptive_and_highProb` |
| [`../arxiv-2604.06525.lean`](Papers/arxiv_2604_06525/) | Umbrella module | Re-exports all 14 modules |
