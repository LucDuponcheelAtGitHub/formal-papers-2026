# Fixed-Time Convergence of Time-Varying Neurodynamic Systems for Mixed Variational Inequalities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2605.00002v1` (*Fixed-Time Convergence of Time-Varying Neurodynamic Systems for Mixed Variational Inequalities* by Vajahat Karim Khan, Vijendra Kumar Varshney, and Md. Kalimuddin Ahmad) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies between the compiled LaTeX source (`main.tex`, `arXiv:2605.00002v1`) and the amended theorems formalized in `Papers.arxiv_2605_00002`. Every item below is accompanied by a compiling counterexample theorem in `Papers/arxiv_2605_00002/ErrataCounterexamples.lean`.

---

### E1. Gain Dominance & Unguarded Residual Term in Disturbed Robustness (Theorem 3.3, Section 3.4, `main.tex:576–609`)

- **Compiled source statement (`main.tex:579–606`)**: Theorem 3.3 assumes
  $$
    \min\!\left\{
      \frac{\Upsilon_1(t)}{\Lambda^{1 - \rho_1}},\,
      \Upsilon_2(t) + \Upsilon_3(t)\|\phi(w)\|^{\rho_2}
    \right\} > q
  $$
  and defines $\mathcal{F}_2(t) = \int_{t_0}^t (\Upsilon_2(s) + \Upsilon_3(s)\|\phi(w)\|^{\rho_2} - q)\,ds$, omitting the contraction factors $(1 - \Xi)$ and $(1 - \Xi)^{\rho_2}$ that multiply $\Upsilon_1(t)/\Lambda^{1 - \rho_1}$ and $\Upsilon_2(t)$ in the Lyapunov derivative estimate (`main.tex:691–694`), and retaining the unguarded term $\Upsilon_3(t)\|\phi(w)\|^{\rho_2}$ (see also E2).
- **Counterexample (`Papers.arxiv_2605_00002.erratum_thmFT_robust_counterexample`)**: On $H = \mathbb{R}$ with $\Omega = \mathbb{R}$, $\Psi = 0$, $\Upsilon = \mathrm{id}$, $\zeta = 1$, $L = 1$, $\mu = 1/100$, $\rho_1 = 1/2$, $\rho_2 = 3/2$, constant gains $u_1 = 200$, $u_2 = 1$, $u_3 = 1$, $q = 17/20$, and disturbance $\mathcal{D}(w) = \tfrac{17}{20} w$, all stated hypotheses of Theorem 3.3 hold (since $u_1 / \Lambda^{1 - \rho_1} > 199 > 17/20$ and $u_2 = 1 > 17/20$), yet a nonzero constant equilibrium $w(t) = w_{\mathrm{eq}} \ge 10^4$ solves Eq. (21) without converging to $w^* = 0$ because $(1 - \Xi)^{\rho_2} u_2 < (3/13)^{3/2} < 17/20$.
- **Amended formalization (`Papers.arxiv_2605_00002.tvpnmDisturbed_fixedTime_convergence`)**: Replaces the dominance conditions by $(1 - \Xi) u_1(t) / \Lambda^{1 - \rho_1} > q$ and $(1 - \Xi)^{\rho_2} u_2(t) > q$, with net-gain weights $g_1(t) = (1 - \Xi) u_1(t) / \Lambda^{1 - \rho_1} - q$ and $g_2(t) = (1 - \Xi)^{\rho_2} u_2(t) - q$.

---

### E2. Intermediate Lyapunov Inequality in Theorem 3.2 & Upper Endpoint of $N_2$ in Corollary 3.1 (`main.tex:468`, `main.tex:529–531`)

- **Compiled source statement (`main.tex:468`, `main.tex:529–531`)**: In the proof of Theorem 3.2, the nonpositive third term $-(1 - \Xi)\Upsilon_3(t)\|w - w^*\|^2 / \|\phi(w)\| \le 0$ is replaced by $-(1 - \Xi)^{\rho_2}\Upsilon_3(t)\|\phi(w)\|^{\rho_2}\|w - w^*\|^{1 + \rho_2}$, which leads Corollary 3.1 (Eq. (20)) to allow any
  $$
    N_2 \in \Bigl[ 2^{p_2}(1 - \Xi)^{\rho_2}\beta_2,\; 2^{p_2}(1 - \Xi)^{\rho_2}\bigl(\beta_2 + \beta_3\|\phi(w(0))\|^{\rho_2}\bigr) \Bigr].
  $$
- **Counterexamples (`Papers.arxiv_2605_00002.erratum_thmFT_step_counterexample`, `Papers.arxiv_2605_00002.erratum_croFT_upper_N2_counterexample`)**:
  - For $H = \mathbb{R}$, $\Omega = \mathbb{R}$, $\Psi = 0$, $\Upsilon = \mathrm{id}$, $\mu = \zeta = L = 1$, $\rho_1 = 1/2$, $\rho_2 = 2$, $u_1 = u_2 = u_3 = 1$, and $w = 10$, the true third term is $-(1 - \Xi) \cdot 10$ whereas the paper's substituted bound is $-(1 - \Xi)^2 \cdot 10^4$, which is strictly smaller than the left-hand side (`erratum_thmFT_step_counterexample`).
  - For `FXT-PDM` on $H = \mathbb{R}$ with $\beta_1 = 1000$, $\beta_2 = 10^{-10}$, $\beta_3 = 1000$, $\rho_1 = 1/2$, $\rho_2 = 2$, and $w(0) = 10^4$, choosing $N_2$ at the upper endpoint $2^{p_2}(1 - \Xi)^{\rho_2}(\beta_2 + \beta_3\|\phi(w(0))\|^{\rho_2})$ yields a settling-time bound strictly below $1/20$, whereas the exact `FXT-PDM` trajectory satisfies $w(1/20) > 0$ (`erratum_croFT_upper_N2_counterexample`).
- **Amended formalization (`Papers.arxiv_2605_00002.fxtPdm_fixedTime_convergence`)**: Formalizes Corollary 3.1 at the sound lower endpoint $N_2 = 2^{p_2}(1 - \Xi)^{\rho_2}\beta_2$ (as well as the sharper bound `fxtPdm_fixedTime_convergence_sharp`), using a weighted AM–GM estimate (`tvpnm_term1_ineq`) that avoids the invalid third-term inequality in Theorem 3.2.

---

### E3. Missing Convexity Hypothesis in Lemma 4.1 (Section 4.1, `main.tex:740–767`)

- **Compiled source statement (`main.tex:740–742`)**: Lemma 4.1 asserts that $w^*$ is an optimal solution of $\min_{w \in \mathbb{R}^l} h(w) + \Psi(w)$ if and only if $w^*$ is an equilibrium point of `TV-PGDM` (Eq. (29)), under only differentiability and $L$-Lipschitz continuity of $\nabla h$ (`main.tex:716`).
- **Counterexample (`Papers.arxiv_2605_00002.erratum_cop_lemma_nonconvex_counterexample`)**: On $H = \mathbb{R}$ with $h(w) = -\cos w$ (smooth with $1$-Lipschitz gradient $\nabla h(w) = \sin w$) and $\Psi = 0$, the stationary local maximum $w^* = \pi$ is an equilibrium of Eq. (29), whereas $h(0) = -1 < 1 = h(\pi)$.
- **Amended formalization**: Proves the unconditional forward implication (`Papers.arxiv_2605_00002.tv_pgdm_minimizer_implies_equilibrium`) for arbitrary Fréchet differentiable $h$, and proves the full equivalence under `ConvexOn ℝ univ h` (`Papers.arxiv_2605_00002.tv_pgdm_sol_iff_equilibrium_of_convex`).

---

### E4. Omitted Candidate Variable $w^*$ and Convexity Hypotheses in Lemma 4.3 (Section 4.2, `main.tex:799–814`)

- **Compiled source statement (`main.tex:800–803`)**: Lemma 4.3 states that under $\zeta$-pseudomonotonicity and continuity of $\Upsilon$,
  $$
    w^* \in \operatorname{Sol}(\Upsilon, \Omega) \iff \min_{w \in \mathbb{R}^l} \sup_{y \in \mathbb{R}^l} \mathcal{M}(w, y) = \max_{y \in \mathbb{R}^l} \inf_{w \in \mathbb{R}^l} \mathcal{M}(w, y) = 0,
  $$
  whose right-hand side is independent of $w^*$ (and whose proof via Minty's lemma also uses convexity of $\Omega$ and $\Psi$).
- **Counterexample (`Papers.arxiv_2605_00002.erratum_mop_lemma_counterexample`)**: On $H = \mathbb{R}$ with $\Omega = [-1, 1]$, $\Psi = 0$, and $\Upsilon = \mathrm{id}$ ($1$-strongly monotone and continuous), both $\inf_{w \in \Omega} \sup_{y \in \Omega} \mathcal{M}(w, y)$ and $\sup_{y \in \Omega} \inf_{w \in \Omega} \mathcal{M}(w, y)$ equal $0$ (attained at $0 \in \Omega$), yet $w^* = 1 \notin \operatorname{Sol}(\mathrm{id}, [-1, 1])$.
- **Amended formalization**: Formalizes the exact saddle-point equivalence at $(w^*, w^*)$ (`Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_isSaddlePointOn_mopKernel`) and the value identities at a solution $w^*$ (`Papers.arxiv_2605_00002.mop_saddle_value_eq_zero`) under convexity of $\Omega$ and $\Psi$.

---

### E5. Step-Size Parameter $\mu = 0.5$ in Section 5 Example 1 (`main.tex:897`)

- **Compiled source statement (`main.tex:893–897`)**: Section 5, Example 1 sets $\mu = 0.5$ for $\Upsilon(w) = \arctan(w) + B w + p$ on $\Omega = \mathbb{R}_+^5$, where $B$ is the $5 \times 5$ tridiagonal matrix with diagonal $3$ and off-diagonal $-1$, and asserts that Assumptions `(A1)–(A3)` ($\mu L^2 < 2\zeta$) hold.
- **Counterexample (`Papers.arxiv_2605_00002.erratum_example1_mu_counterexample`)**: Any valid Lipschitz constant $L \ge 0$ of $\Upsilon$ on $\mathbb{R}_+^5$ satisfies $L \ge 3 + \sqrt{3}$ (along the eigenvector $(1, -\sqrt{3}, 2, -\sqrt{3}, 1)^\top$ of $B$), while any valid strong pseudomonotonicity modulus $\zeta > 0$ at $w^*$ satisfies $\zeta < 2$ (along $(1, \sqrt{3}, 2, \sqrt{3}, 1)^\top$). Hence $2\zeta < 4 < \tfrac{1}{2}(3 + \sqrt{3})^2 \le \mu L^2$ at $\mu = 0.5$, so `(A3)` cannot hold.
- **Amended formalization (`Papers.arxiv_2605_00002.ex1Upsilon_A3_repaired`, `Papers.arxiv_2605_00002.ex1_fxtPdm_convergence`)**: Verifies $\zeta = 3 - \sqrt{3}$ and $L = 4 + \sqrt{3}$ (`ex1Upsilon_A1`, `ex1Upsilon_A2`), establishes `(A3)` at the repaired step size $\mu = 1 / 15$, and proves `FXT-PDM` fixed-time convergence across all five initial states.

---

### E6. Uniqueness Attribution in Remark 1 (Section 2, `main.tex:190`)

- **Compiled source statement (`main.tex:190`)**: Remark 1 states that Assumption `(A2)` (Lipschitz continuity) guarantees uniqueness of a solution to $\operatorname{MVIP}(\Upsilon, \Omega)$.
- **Counterexample (`Papers.arxiv_2605_00002.erratum_remark1_uniqueness_counterexample`)**: For $\Upsilon = 0$ ($1$-Lipschitz), $\Omega = \mathbb{R}$, and $\Psi = 0$, both $w = 0$ and $w = 1$ solve $\operatorname{MVIP}(0, \mathbb{R})$.
- **Amended formalization (`Papers.arxiv_2605_00002.eq_of_isMixedVariationalInequalitySol`)**: Proves solution uniqueness under Assumption `(A1)` (strong pseudomonotonicity with $\zeta > 0$) rather than `(A2)`.

---

### E7. Lipschitz Domain in Lemma 2.4 (Section 2, `main.tex:300`)

- **Compiled source statement (`main.tex:300`)**: Lemma 2.4 assumes `(A2)` only on $\Omega$ (`main.tex:183–187`) while asserting its four bounds (i)–(iv) for all $w \in \mathbb{R}^l$ (which evaluates $\Upsilon(w)$ outside $\Omega$).
- **Counterexample (`Papers.arxiv_2605_00002.erratum_lemE25_off_domain_counterexample`)**: For $H = \mathbb{R}$, $\Omega = [0, 1]$, $\Psi = 0$, $\mu = \zeta = L = 1$, and $\Upsilon(w) = w$ on $w \le 1$ and $-1$ on $w > 1$, `(A1)–(A3)` hold on $\Omega$ with $w^* = 0$, yet $w = 101 / 100 \notin \Omega$ violates items (i), (iii), and (iv) of Lemma 2.4.
- **Amended formalization**: Proves both domain-restricted bounds for $w \in \Omega$ under `(A2)` on $\Omega$ (`mviOperator_sub_norm_le_on`–`norm_mviResidual_ge_on`) and global bounds for all $w \in H$ under global `(A2)` on $H$ (`mviOperator_sub_norm_le`–`norm_mviResidual_ge`).

## Source & Attribution

- **Title**: *Fixed-Time Convergence of Time-Varying Neurodynamic Systems for Mixed Variational Inequalities*
- **Author(s)**: Vajahat Karim Khan, Vijendra Kumar Varshney, Md. Kalimuddin Ahmad
- **Copyright**: Copyright © 2026 Vajahat Karim Khan, Vijendra Kumar Varshney, Md. Kalimuddin Ahmad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.00002 (`arXiv:2605.00002v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all formalizable definitions, lemmas, propositions, theorems, corollaries, and the benchmark numerical example from `main.tex` (`arXiv:2605.00002v1`), stated on canonical real Hilbert spaces (`NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`), $L^2$-product Hilbert spaces (`WithLp 2 (H₁ × H₂)`), and finite-dimensional Euclidean space (`EuclideanSpace ℝ (Fin 5)`).

### Summary of Formalization Notes & Amended Statements

As detailed in `## Formalization Notes` and proved via compiling counterexamples in `Papers/arxiv_2605_00002/ErrataCounterexamples.lean`, seven statements in `arXiv:2605.00002v1` require sharpened hypotheses or corrected constants to hold as Lean theorems:

1. **Disturbed robustness (Theorem 3.3, Section 3.4)**: Theorem 3.3 omits the contraction factors $(1 - \Xi)$ and $(1 - \Xi)^{\rho_2}$ from the gain dominance inequalities and includes an unguarded $u_3(t)\|\phi(w)\|^{\rho_2}$ term. It is formalized in amended form as `Papers.arxiv_2605_00002.tvpnmDisturbed_fixedTime_convergence`.
2. **Constant-gain projection upper bound (Corollary 3.1, Section 3.3)**: Corollary 3.1 is formalized at the sound lower endpoint $N_2 = 2^{p_2}(1 - \Xi)^{\rho_2}\beta_2$ (`Papers.arxiv_2605_00002.fxtPdm_fixedTime_convergence`), avoiding the invalid intermediate bound in `main.tex:468` that inflates the upper endpoint of $N_2$.
3. **Composite optimization equilibrium equivalence (Lemma 4.1, Section 4.1)**: Lemma 4.1 omits convexity of $h$; forward stationarity holds for general Fréchet differentiable $h$ (`Papers.arxiv_2605_00002.tv_pgdm_minimizer_implies_equilibrium`), while the full equivalence requires `ConvexOn ℝ univ h` (`Papers.arxiv_2605_00002.tv_pgdm_sol_iff_equilibrium_of_convex`).
4. **Minimax saddle-point characterization (Lemma 4.3, Section 4.2)**: Lemma 4.3 omits the candidate point $w^*$ on the right-hand side as well as convexity of $\Omega$ and $\Psi$; it is formalized via Minty equivalence and saddle-point characterization at $(w^*, w^*)$ (`Papers.arxiv_2605_00002.isMixedVariationalInequalitySol_iff_isSaddlePointOn_mopKernel`, `Papers.arxiv_2605_00002.mop_saddle_value_eq_zero`).
5. **Section 5 Example 1 step size (Example 1 / Figure 1, Section 5)**: The numerical choice $\mu = 0.5$ violates `(A3)` ($\mu L^2 < 2\zeta$) for every valid $(\zeta, L)$ of the example operator; fixed-time convergence is proved at the repaired step size $\mu = 1 / 15$ (`Papers.arxiv_2605_00002.ex1Upsilon_A3_repaired`, `Papers.arxiv_2605_00002.ex1_fxtPdm_convergence`).
6. **Preliminary uniqueness attribution (Remark 1, Section 2)**: Solution uniqueness holds under `(A1)` ($\zeta > 0$) rather than `(A2)` (`Papers.arxiv_2605_00002.eq_of_isMixedVariationalInequalitySol`).
7. **Global Lipschitz domain in forward-backward bounds (Lemma 2.4, Section 2)**: Lemma 2.4 requires global Lipschitz continuity `(A2)` on $H$ when $w$ ranges over all of $H$ (`Papers.arxiv_2605_00002.mviOperator_sub_norm_le`–`norm_mviResidual_ge`), with domain-restricted forms also proved on $\Omega$ (`*_on`).

Trajectory existence and uniqueness for discontinuous right-hand sides are modeled by taking an arbitrary trajectory $w : \mathbb{R} \to H$ continuous on $[t_0, +\infty)$ and satisfying the right-hand derivative differential equation wherever $w(t) \neq w^*$.

## Module Structure

- **`Papers/arxiv_2605_00002.lean`**: Root export module re-exporting all formalization submodules.
- **`Papers/arxiv_2605_00002/Prelims.lean`**: Constrained extended-real regularizer $\Psi + \delta_\Omega$, mixed variational inequality solutions (`Papers.arxiv_2605_00002.IsMixedVariationalInequalitySol`), constrained proximal operator (`Papers.arxiv_2605_00002.mviProx`), monotonicity hierarchy `(1)`, `(2)`, `(A1)`, `(A1*)`, uniqueness under `(A1)`, Pythagoras identity (Lemma 2.2), and domain-restricted/global forward-backward bounds (Lemma 2.3, Lemma 2.4).
- **`Papers/arxiv_2605_00002/TVPNM.lean`**: Fixed-point and equilibrium equivalences (Theorem 3.1, Lemma 3.1), `TVPNM` (Eq. (8)) fixed-time convergence (Theorem 3.2), constant-gain `FXT-PDM` (Eq. (17)) convergence (Corollary 3.1), and disturbed `PNM-D` (Eq. (21)) robustness (Theorem 3.3), built on `PaperLib.Analysis.ODE.FixedTimeLyapunov`.
- **`Papers/arxiv_2605_00002/Applications.lean`**: Composite optimization problems (`TV-PGDM`, Section 4.1, Lemma 4.1) and minimax optimization problems (`MOP`, Section 4.2, Lemma 4.2, Lemma 4.3, Corollary 4.1, product-Hilbert saddle-point formulation on `WithLp 2 (H₁ × H₂)`).
- **`Papers/arxiv_2605_00002/Examples.lean`**: 5-dimensional nonlinear complementarity problem (Section 5, Example 1) on `EuclideanSpace ℝ (Fin 5)` with exact spectral bounds ($\zeta = 3 - \sqrt{3}$, $L = 4 + \sqrt{3}$), repaired step size $\mu = 1 / 15$, and `FXT-PDM` convergence across all five initial states.
- **`Papers/arxiv_2605_00002/ErrataCounterexamples.lean`**: Compiling counterexamples on Hilbert and Euclidean spaces for the statement discrepancies recorded in `## Formalization Notes`.
