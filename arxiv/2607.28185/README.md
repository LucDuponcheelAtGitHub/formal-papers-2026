# Persistent Gaussian Perturbations Prevent Oversmoothing in Recurrent Graph Neural Networks (`arXiv:2607.28185v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and theoretical results from Sections 3–5 of *"Persistent Gaussian Perturbations Prevent Oversmoothing in Recurrent Graph Neural Networks"* (`arXiv:2607.28185v1`).

## Formalization Notes

The notes below record verified mathematical discrepancies found during formalization of *Persistent Gaussian Perturbations Prevent Oversmoothing in Recurrent Graph Neural Networks* (`arXiv:2607.28185v1`, `main.tex`).

### 1. Inequality Direction in Theorem 5.4 and Theorem 5.6

#### Source Location
- `main.tex` (`arXiv:2607.28185v1`):
  - **Section 5.3, Theorem 5.4** (Persistence of stationary variance) and its proof,
  - **Section 5.5, Theorem 5.6** (Escape from oversmoothing) and its proof.

#### Description of the Discrepancy
In the proof of Theorem 5.4, combining the exact stationary second-moment balance from Proposition 5.2,
$$\mathbb{E}_\mu\bigl[\|\bar H\|_F^2\bigr] = \mathbb{E}_\mu\bigl[\|\Delta(\bar H)\|_F^2\bigr] + \sigma^2 (N - 1) d,$$
with the upper estimate from Lemma 5.3,
$$\mathbb{E}_\mu\bigl[\|\Delta(\bar H)\|_F^2\bigr] \le \alpha^2 \mathbb{E}_\mu\bigl[\|\bar H\|_F^2\bigr],$$
gives
$$\mathbb{E}_\mu\bigl[\|\bar H\|_F^2\bigr] \le \alpha^2 \mathbb{E}_\mu\bigl[\|\bar H\|_F^2\bigr] + \sigma^2 (N - 1) d.$$
Subtracting $\alpha^2 \mathbb{E}_\mu\bigl[\|\bar H\|_F^2\bigr]$ from both sides yields
$$(1 - \alpha^2)\,\mathbb{E}_\mu\bigl[\|\bar H\|_F^2\bigr] \le \sigma^2 (N - 1) d \quad\Longrightarrow\quad \mathbb{E}_\mu\bigl[\|\bar H\|_F^2\bigr] \le \frac{\sigma^2 (N - 1) d}{1 - \alpha^2},$$
which is an **upper** bound rather than a lower bound. In the proof of Theorem 5.4 in `arXiv:2607.28185v1`, the inequality is rearranged with the reversed sign $(1 - \alpha^2)\,\mathbb{E}_\mu\bigl[\|\bar H\|_F^2\bigr] \ge \sigma^2 (N - 1) d$ and stated as the lower bound $\mathbb{E}_\mu\bigl[\|\bar H\|_F^2\bigr] \ge \frac{\sigma^2 (N - 1) d}{1 - \alpha^2}$ in Theorem 5.4, which is then substituted into the lower bound $\mathbb{E}_\mu\bigl[\mathcal{E}(\bar H)\bigr] \ge \frac{\lambda_2(L)}{m}\,\frac{\sigma^2 (N - 1) d}{1 - \alpha^2}$ in Theorem 5.6.

Crucially, every qualitative conclusion of the paper—strict positivity of stationary variance and Dirichlet energy, convergence $\lim_{t \to \infty} \mathbb{E}[\mathcal{E}(H^{(t)})] = \mathbb{E}_\mu[\mathcal{E}(\bar H)]$, escape from oversmoothing, and impossibility of asymptotic feature collapse—remains true without any additional assumptions.

#### Lean-Verified Counterexample on Canonical Carriers
Let $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`, connected, $N = |V| = 2$, $m = |E| = 1$, $\lambda_2(L) = 2 > 0$), $d = 1$, deterministic map $F(H) = 0$ with Lipschitz constant $\alpha = \frac{1}{2} \in (0, 1)$, and noise intensity $\sigma = 1 > 0$. This system satisfies every assumption of the paper (Assumptions 4.1–4.4: $G$ is finite, connected, and undirected; $P F(H) = 0 = P F(P H)$; $\|\Delta(H_1) - \Delta(H_2)\|_F = 0 \le \frac{1}{2}\|H_1 - H_2\|_F$ with $\Delta(0) = 0$; and $(\Xi^{(t)})_{t \ge 0}$ has i.i.d. $\mathcal{N}(0, 1)$ entries). Under $F = 0$, the stationary measure $\mu$ is the law of $\sigma \bar\Xi$, so:
- **Exact stationary projected second moment** (proved in `Papers.arxiv_2607_28185.counterexample_stationaryProjected_secondMoment_lt` in [`Witnesses.lean`](Papers/arxiv_2607_28185/Witnesses.lean)):
  $$\mathbb{E}_\mu\bigl[\|\bar H\|_F^2\bigr] = 1 < \frac{4}{3} = \frac{\sigma^2 (N - 1) d}{1 - \alpha^2}.$$
- **Exact stationary expected Dirichlet energy** (proved in `Papers.arxiv_2607_28185.counterexample_stationary_dirichletEnergy_lt` in [`Witnesses.lean`](Papers/arxiv_2607_28185/Witnesses.lean)):
  $$\mathbb{E}_\mu\bigl[\mathcal{E}(\bar H)\bigr] = 2 < \frac{8}{3} = \frac{\lambda_2(L)}{m}\,\frac{\sigma^2 (N - 1) d}{1 - \alpha^2}.$$

#### Amended Statements Verified in Lean
1. **Sharp two-sided bounds under Assumptions 4.1–4.4** (`stationaryProjected_secondMoment_ge`, `stationaryProjected_secondMoment_le`, and `escape_from_oversmoothing_thm_main` in [`Asymptotics.lean`](Papers/arxiv_2607_28185/Asymptotics.lean)):
   $$\sigma^2 (N - 1) d \le \mathbb{E}_\mu\bigl[\|\bar H\|_F^2\bigr] \le \frac{\sigma^2 (N - 1) d}{1 - \alpha^2},$$
   $$\lim_{t \to \infty} \mathbb{E}\bigl[\mathcal{E}(H^{(t)})\bigr] = \mathbb{E}_\mu\bigl[\mathcal{E}(\bar H)\bigr] \ge \frac{\lambda_2(L)}{m}\,\sigma^2 (N - 1) d > 0.$$
2. **Coercive lower bounds with $(1 - \beta^2)^{-1}$ factor** (`stationaryProjected_secondMoment_coercive_ge` and `escape_from_oversmoothing_coercive` in [`Asymptotics.lean`](Papers/arxiv_2607_28185/Asymptotics.lean)): whenever $\|\Delta(\bar H)\|_F \ge \beta \|\bar H\|_F$ for all $\bar H \in \mathcal{X}$ with $0 \le \beta \le \alpha < 1$,
   $$\mathbb{E}_\mu\bigl[\|\bar H\|_F^2\bigr] \ge \frac{\sigma^2 (N - 1) d}{1 - \beta^2} > 0, \qquad \mathbb{E}_\mu\bigl[\mathcal{E}(\bar H)\bigr] \ge \frac{\lambda_2(L)}{m}\,\frac{\sigma^2 (N - 1) d}{1 - \beta^2} > 0.$$

## Source & Attribution

- **Title**: *Persistent Gaussian Perturbations Prevent Oversmoothing in Recurrent Graph Neural Networks*
- **Author(s)**: Mostafa Haghir Chehreghani
- **Copyright**: Copyright © 2026 Mostafa Haghir Chehreghani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28185 (`arXiv:2607.28185v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, lemmas, propositions, theorems, and corollaries in Sections 3–5 of `arXiv:2607.28185v1` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

Two aspects of scope are noted explicitly:
1. **Repaired quantitative lower-bound constants in Theorem 5.4 and Theorem 5.6**: In `arXiv:2607.28185v1`, subtracting $\alpha^2 \mathbb{E}_\mu[\|\bar H\|_F^2]$ in the proof of Theorem 5.4 reverses the inequality sign, yielding the upper bound $\mathbb{E}_\mu[\|\bar H\|_F^2] \le \frac{\sigma^2 (N - 1) d}{1 - \alpha^2}$ rather than a lower bound of $\frac{\sigma^2 (N - 1) d}{1 - \alpha^2}$. Under the stated assumptions of the paper (Assumptions 4.1–4.4), the sharp unconditional lower bounds are $\sigma^2 (N - 1) d \le \mathbb{E}_\mu[\|\bar H\|_F^2]$ and $\frac{\lambda_2(L)}{m}\,\sigma^2 (N - 1) d \le \mathbb{E}_\mu[\mathcal{E}(\bar H)]$, while under an additional lower coercivity bound $\|\Delta(\bar H)\|_F \ge \beta \|\bar H\|_F$ ($0 \le \beta \le \alpha < 1$) the $(1 - \beta^2)^{-1}$ factor holds. In particular, all qualitative conclusions of the paper—strictly positive stationary Dirichlet energy, convergence $\mathbb{E}[\mathcal{E}(H^{(t)})] \to \mathbb{E}_\mu[\mathcal{E}(\bar H)]$, escape from oversmoothing, and impossibility of asymptotic feature collapse—hold unconditionally under Assumptions 4.1–4.4. The amended theorems are proved in [`Asymptotics.lean`](Papers/arxiv_2607_28185/Asymptotics.lean), formal counterexamples to the unamended bounds are proved in [`Witnesses.lean`](Papers/arxiv_2607_28185/Witnesses.lean), and full details are documented in `## Formalization Notes`.
2. **Empirical section**: Section 6 presents numerical experiments on synthetic Erdős–Rényi graphs and Cora with PyTorch Geometric; those empirical simulations are not formal mathematical statements and are outside the scope of the Lean formalization.

## Module Overview

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers.arxiv_2607_28185`](Papers/arxiv_2607_28185/) | — | Top-level public export bundle for the paper formalization |
| [`Papers.arxiv_2607_28185.Setting`](Papers/arxiv_2607_28185/Setting.lean) | Section 3 | Zero-mean projection $P = I_N - \frac{1}{N}\mathbf{1}\mathbf{1}^\top$, projected Gaussian noise $\bar\Xi = P\Xi$ (Lemma 3.1), normalized Dirichlet energy $\mathcal{E}(H)$ (Definition 3.1, Proposition 3.2, Lemma 3.3), and oversmoothing/escape predicates (Definitions 3.2 and 3.3) |
| [`Papers.arxiv_2607_28185.Dynamics`](Papers/arxiv_2607_28185/Dynamics.lean) | Section 4 | Deterministic and noisy recurrent GNN trajectories, projected update $\Delta(\bar H) = P F(\bar H)$, deterministic oversmoothing at $\sigma = 0$, canonical projected Gaussian noise law, and time-homogeneous Markov chain characterization (Proposition 4.1) |
| [`Papers.arxiv_2607_28185.Asymptotics`](Papers/arxiv_2607_28185/Asymptotics.lean) | Section 5 | Existence, uniqueness, and geometric $W_2$ ergodicity (Theorem 5.1), stationary second-moment balance (Proposition 5.2), contractive variance estimate (Lemma 5.3), stationary variance persistence (Theorem 5.4), uniform transient second-moment bounds (Lemma 5.5), and main Dirichlet energy lower bound and escape from oversmoothing (Theorem 5.6 and Corollary 5.7) |
| [`Papers.arxiv_2607_28185.Witnesses`](Papers/arxiv_2607_28185/Witnesses.lean) | Section 5 | Non-degenerate $K_3$ ($d = 2$) intended-domain witnesses, deterministic collapse baseline, and $K_2$ ($d = 1$) formalization notes counterexamples |
