# Dynamic-Memory Fractional Calculus via Generator-Based Memory Construction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jehad Alzabut, *Dynamic-memory fractional calculus via generator-based memory construction: operational theory, semigroup structure, and applications* (`arXiv:2605.26326`).

## Formalization Notes

Formalization target: Jehad Alzabut, *Dynamic-memory fractional calculus via generator-based memory construction: operational theory, semigroup structure, and applications*, `arXiv:2605.26326` (`dynamic_memory_fractional_derivative.tex`).

All items below are proved and verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with compiling counterexamples and adjusted formulations.

### 1. Bernstein Generators and Kernel Regularity (Section 3.1, Theorem at lines 990–998)

- **Compiled statement**: If the dynamic memory generator $\Phi$ is a Bernstein function, then $\Phi(p, \Theta)^{-\alpha}$ is completely monotone for every $\alpha > 0$, and consequently the dynamic-memory kernel $\Psi_\alpha(t; \Theta)$ is nonnegative and completely monotone.
- **Note**: For any Bernstein function $\Phi$ and $\alpha > 0$, $\Phi(p)^{-\alpha}$ is indeed completely monotone on $(0, \infty)$ (`isCompletelyMonotoneOnIoi_rpow_neg_of_isBernsteinFunction`) and, by the Hausdorff–Bernstein–Widder theorem, is the Laplace transform of a unique positive Radon measure $\mu_\alpha$ on $[0, \infty)$ (`existsUnique_representsLaplaceOnIoi_of_isBernsteinFunction`). However, $\mu_\alpha$ need not admit a locally integrable density $\Psi_\alpha$, nor need an $L^1_{\mathrm{loc}}$ density be smooth or completely monotone:
  1. For the constant Bernstein function $\Phi(p) = 1$, $\Phi(p)^{-\alpha} = 1$ is the Laplace transform of the Dirac point mass $\delta_0$; no locally integrable function $\Psi_\alpha$ can satisfy $\mathcal{L}\{\Psi_\alpha\}(p) = 1$ (`not_exists_dmk_const_one`).
  2. For the shifted-exponential Bernstein generator $\Phi(p) = p + (1 - e^{-p})\mathbf{1}_{[0, \infty)}(p)$ (`shiftExpGenerator`), at $\alpha = 1$ we have $\mathcal{L}_{\mathbb{R}}\{\Psi_1\}(p) = (p + 1 - e^{-p})^{-1}$ (`realLaplaceTransform_shiftExpKernel`) for the delayed-series kernel $\Psi_1(t) = \sum_{n=0}^{\infty} \frac{(t - n)^n}{n!} e^{-(t - n)} \mathbf{1}_{t \ge n}$ (`shiftExpKernel`). Because $\Psi_1(1) = e^{-1} < e^{-3/2} + \frac{1}{2}e^{-1/2} = \Psi_1(3/2)$, $\Psi_1$ is neither nonincreasing nor completely monotone on $(0, \infty)$ (`not_monotone_kernel_shift_exp`).
- **Formalization**: When a continuous kernel $\Psi_\alpha$ satisfies $\mathcal{L}\{\Psi_\alpha\}(p) = \Phi(p)^{-\alpha}$ for a Bernstein generator $\Phi$, nonnegativity $\Psi_\alpha(t) \ge 0$ holds on $(0, \infty)$ (`dmk_nonneg_of_isBernsteinFunction`); complete monotonicity holds when the representing measure has a completely monotone density (as for $\Phi(p) = p$ and $\Phi(p) = p + \lambda$).

### 2. Caputo Eigenvalue Equation for Dynamic-Memory Mittag–Leffler Functions (Section 3.7, Theorem at lines 2512–2521)

- **Compiled statement**: For an arbitrary dynamic memory generator $\Phi$, $E_{\Phi, \alpha}(\lambda, t)$ satisfies
  $${}^c\mathcal{D}_\Phi^\alpha E_{\Phi, \alpha}(\lambda, t) = \lambda E_{\Phi, \alpha}(\lambda, t).$$
- **Note**: In the proof (lines 2534–2545), the Laplace transform of ${}^c\mathcal{D}_\Phi^\alpha E_{\Phi, \alpha}(\lambda, t)$ is evaluated using the hypothetical modified identity $\Phi(p)^\alpha X(p) - \Phi(p)^{\alpha - 1} E(0)$ from the preceding remark (lines 2470–2486), whereas the actual Caputo $\mathcal{DMFD}$ Laplace transform proved in Section 3.6 (line 2401; formalized in `realLaplaceTransform_caputoDmfd`) is
  $$\mathcal{L}\{{}^c\mathcal{D}_\Phi^\alpha E_{\Phi, \alpha}(\lambda, \cdot)\}(p) = \Phi(p)^{\alpha - 1}\bigl(p X(p) - E_{\Phi, \alpha}(\lambda, 0)\bigr).$$
  For $E_{\Phi, \alpha}(\lambda, 0) = 1$, this equals $\lambda X(p)$ if and only if $\Phi(p) = p$ (`realLaplaceTransform_caputoDmfd_dmmlf_eq_iff`).
- **Counterexample (`not_caputoDmfd_dmmlf_eq_of_two_mul`)**: For the admissible generator $\Phi(p) = 2p$ with $\alpha = 1/2$ and $\lambda = 1$, $E_{2p, 1/2}(1, t) = \frac{1}{2} E_{1/2}(t^{1/2}/\sqrt{2})$ satisfies
  $${}^c\mathcal{D}_{2p}^{1/2} E_{2p, 1/2}(1, t) = \frac{1}{2} E_{2p, 1/2}(1, t) \ne E_{2p, 1/2}(1, t) \qquad \text{for all } t > 0.$$
- **Formalization**: The eigenvalue identity holds unconditionally in the classical case $\Phi(p) = p$ (`caputoDmfd_mittagLefflerOne_eq`).

### 3. Initial Condition and Boundary Term in the Volterra Form of $\mathcal{DMFLS}$ (Sections 4.1–4.2, eqs. (4.2) at line 2645 and (4.3) at line 2712)

- **Compiled statement**: Solutions of the nested Caputo system
  $${}^c\mathcal{D}_\Phi^\alpha\bigl({}^c\mathcal{D}_\Phi^\beta x(t) + \lambda(t) x(t)\bigr) = \mathcal{A}x(t) + \mathcal{B}x(\sigma(t)) + \mathcal{F}\bigl(t, x(t), x(\sigma(t))\bigr), \quad x(0) = x_0,\; {}^c\mathcal{D}_\Phi^\beta x(0) = x_1,$$
  correspond to fixed points of
  $$(\mathbb{T}x)(t) = x_0 - \mathcal{I}_\Phi^\beta(\lambda x)(t) + \mathcal{I}_\Phi^{\alpha + \beta}\bigl(\mathcal{A}x + \mathcal{B}x(\sigma) + \mathcal{F}(\cdot, x, x(\sigma))\bigr)(t) + x_1 \Psi_\beta(t; \Theta).$$
- **Discrepancies**:
  1. Because $({}^c\mathcal{D}_\Phi^\beta x)(0) = \int_0^0 \Psi_{1-\beta}(-s) x'(s)\,ds = 0$ identically, whenever $x_1 \ne 0$ no classical solution exists for any kernel $\Psi$ (`not_exists_classicalLangevinSol_of_ic_ne_zero`). Moreover, for singular power-law kernels $\Psi_\beta(t) = t^{\beta - 1}/\Gamma(\beta)$ with $0 < \beta < 1$, the term $x_1 \Psi_\beta(t)$ blows up as $t \to 0^+$, so $\mathbb{T}(0) \notin C([0, \mathcal{T}], \mathbb{R}^d)$ (`not_continuousOn_langevinOp_rlKernel_of_ic_ne_zero`).
  2. When applying $\mathcal{I}_\Phi^\beta$ to ${}^c\mathcal{D}_\Phi^\beta x(t) + \lambda(t) x(t) = x_1 + \mathcal{I}_\Phi^\alpha(\cdots)(t)$, the inverse relation $\mathcal{I}_\Phi^\beta({}^c\mathcal{D}_\Phi^\beta x)(t) = x(t) - x(0)$ produces the boundary contribution $\mathcal{I}_\Phi^\beta(\lambda(0)x_0)(t) = \bigl(\int_0^t \Psi_\beta(s)\,ds\bigr)(\lambda(0)x_0)$ (`langevin_sol_to_exact_integral`). Without $\lambda(0)x_0 = 0$, a classical solution with $x_1 = 0$ need not satisfy $x = \mathbb{T}x$ (`exists_classicalLangevinSol_not_mild_of_lam_zero_ne`).
- **Formalization**: Under $x_1 = 0$ and $\lambda(0)x_0 = 0$ (together with continuity and semigroup hypotheses), every classical solution satisfies the mild Volterra equation $x = \mathbb{T}x$ (`langevin_sol_to_integral_when_ic_zero`).

### 4. Smallness Condition in Schauder Existence for $\mathcal{DMFLS}$ (Section 4.2, Theorems at lines 2769 and 2815)

- **Compiled statement**: Under hypotheses (H1)–(H4) (or (G1)–(G4)), the nonlinear $\mathcal{DMFLS}$ admits at least one solution (or mild solution) on $[0, \mathcal{T}]$.
- **Note**: Hypotheses (H1)–(H4) and (G1)–(G4) do not include a smallness or spectral bound ensuring that $\mathbb{T}$ maps a nonempty closed ball $B_R(0) \subset C([0, \mathcal{T}], \mathbb{R}^d)$ into itself; for linear equations $x = \mathbb{T}x$, a sub-unit norm bound is required to rule out resonance.
- **Counterexamples (`not_exists_mildLangevinSol_without_smallness`, `not_exists_classicalLangevinSol_without_smallness`)**: Taking $\Phi(p) = p$, $\alpha = \beta = 1/2$, $\mathcal{T} = 1$, $\sigma(t) = 1$, $\mathcal{A} = 0$, $\mathcal{B} = I$, $\lambda = 0$, $\mathcal{F} = 0$, $x_0 = 1$, and $x_1 = 0$ satisfies all hypotheses (H1)–(H4) and (G1)–(G4), yet any mild solution satisfies $x(t) = 1 + t x(1)$, forcing $x(1) = 1 + x(1)$, a contradiction.
- **Formalization**: Including the sub-unit bound $\|\Psi_\beta\|_{L^1(0,\mathcal{T})} C_\lambda + \|\Psi_{\alpha+\beta}\|_{L^1(0,\mathcal{T})}\bigl(\|\mathcal{A}\| + \|\mathcal{B}\| + 2\mathcal{M}\bigr) < 1$ (together with boundary regularity of $x_1 \Psi_\beta$) guarantees a self-mapped closed ball and existence via Schauder's fixed-point theorem (`exists_mildLangevinSol_schauder`, `exists_mildLangevinSol_lipschitz`).

### 5. Contraction Factor $2L$ in Uniqueness for $\mathcal{DMFLS}$ (Section 4.2, Theorem at line 2893)

- **Compiled statement**: Assuming (H1)–(H4) and
  $$\|\mathcal{I}_\Phi^{\alpha+\beta}\|\bigl(\|\mathcal{A}\| + \|\mathcal{B}\| + L\bigr) + \|\mathcal{I}_\Phi^\beta\|\|\lambda\| < 1,$$
  system (4.1) (Section 4.1) admits a unique solution on $[0, \mathcal{T}]$.
- **Note**: Because $\mathcal{F}(t, u, v)$ satisfies $\|\mathcal{F}(t, u_1, v_1) - \mathcal{F}(t, u_2, v_2)\| \le L(\|u_1 - u_2\| + \|v_1 - v_2\|)$, evaluating at $(x_i(t), x_i(\sigma(t)))$ yields $\|\mathcal{F}(t, x_1(t), x_1(\sigma(t))) - \mathcal{F}(t, x_2(t), x_2(\sigma(t)))\| \le 2L \|x_1 - x_2\|_\infty$, so the Lipschitz constant carries a factor of $2L$ rather than $L$.
- **Counterexample (`exists_two_mildLangevinSol_of_one_mul_L`)**: On $[0, 1]$ with $\Phi(p) = p$, $\alpha = \beta = 1/2$, $\mathcal{A} = \mathcal{B} = 0$, $\lambda = 0$, $\sigma(t) = 1$, $x_0 = x_1 = 0$, and $\mathcal{F}(t, u, v) = (\ln 2)(u + v)$, the printed inequality $1 \cdot \ln 2 < 1$ holds, yet both $x_1(t) = 0$ and $x_2(t) = (e^{(\ln 2)t} - 1)e$ are distinct mild solutions on $[0, 1]$.
- **Formalization**: Replacing $L$ by $2L$ in the contraction bound yields both existence and uniqueness via Banach's contraction principle (`langevin_sol_unique_of_contraction`).

### 6. Laplace Generator for Two-Parameter Mittag–Leffler Kernels (Section 4.4, Example 3 at lines 3154–3177)

- **Note**: The two-parameter Mittag–Leffler kernel $\Psi_\alpha(t) = t^{\alpha - 1} E_{\mu, \alpha}(-\theta t^\mu)$ (`mlKernel`) has unilateral Laplace transform $\mathcal{L}\{\Psi_\alpha\}(p) = p^{\mu - \alpha}/(p^\mu + \theta)$ (`realLaplaceTransform_mlKernel`), which cannot equal $\Phi(p)^{-\alpha}$ for an $\alpha$-independent generator $\Phi$ when $\mu, \theta > 0$ (`not_isDMK_mlKernel`). The genuine dynamic-memory kernel generated by $\Phi(p) = p + \theta p^{1 - \mu}$ is the Prabhakar kernel $\Psi_\alpha^{\mathrm{Pr}}(t) = t^{\alpha - 1} E_{\mu, \alpha}^\alpha(-\theta t^\mu)$ (`prabhakarKernel`, `isDMK_prabhakarKernel`), which coincides with $t^{\alpha - 1} E_{\mu, \alpha}(-\theta t^\mu)$ at $\alpha = 1$.

### 7. Kernel Inverse Condition $\Psi_\alpha * \Psi_{1-\alpha} = 1$ in Inverse and Taylor Relations (Section 3.4, Theorems at lines 1732 and 1995)

- **Note**: In the proofs of the left-inverse identity $\mathcal{D}_\Phi^\alpha \mathcal{I}_\Phi^\alpha x = x$, the Caputo–Volterra right-inverse identity $\mathcal{I}_\Phi^\alpha\,{}^c\mathcal{D}_\Phi^\alpha x = x - x(0)$, and the dynamic-memory Taylor-type formula $x(t) = x(0) + \mathcal{I}_\Phi^\alpha\,{}^c\mathcal{D}_\Phi^\alpha x(t)$, the preprint applies the semigroup property $\mathcal{I}_\Phi^\alpha \mathcal{I}_\Phi^{1-\alpha} = \mathcal{I}_\Phi^1$ and identifies $\mathcal{I}_\Phi^1 y(t)$ with $\int_0^t y(s)\,ds$. This identification holds if and only if $\Psi_1 \equiv 1$ (i.e., $\Phi(p) = p$), and fails for general generators such as tempered kernels $\Phi(p) = p + \lambda$ where $\Psi_1(t) = e^{-\lambda t}$.
- **Formalization**: `rlDmfd_dmfi_eq`, `dmfi_caputoDmfd_eq`, and `eq_add_dmfi_caputoDmfd` make this requirement explicit via the hypothesis `∀ z, halfLineConv (Ψ α) (Ψ (1 - α)) z = 1` (restricting those identities to kernels with $\Psi_1 \equiv 1$), while `dmfi_dmfi_eq` states the unrestricted semigroup identity $\mathcal{I}_\Phi^{1-\alpha} \mathcal{I}_\Phi^\alpha x = \mathcal{I}_{\Psi_1} x$ for general kernels.

## Source & Attribution

- **Title**: *Dynamic-memory fractional calculus via generator-based memory construction: operational theory, semigroup structure, and applications*
- **Author(s)**: Jehad Alzabut
- **Copyright**: Copyright © 2026 Jehad Alzabut (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.26326v1 (`arXiv:2605.26326v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, analytical theorems, operational identities, special-case kernel recoveries, existence and uniqueness theorems for the nonlinear dynamic-memory fractional Langevin system ($\mathcal{DMFLS}$), and statement-sharpening counterexamples from `dynamic_memory_fractional_derivative.tex` (`arXiv:2605.26326`) are formalized and machine-checked in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where compiled statements in the preprint omit boundary, smallness, or factor hypotheses (such as the $2L$ Lipschitz factor in Banach uniqueness, the self-mapping norm bound in Schauder existence, the $\lambda(0)x_0 = 0$ and $x_1 = 0$ initial-condition compatibility in the Volterra reformulation, the $\Phi(p) = p$ condition in the Caputo Mittag–Leffler eigenvalue identity, or the representing-measure vs. smooth-density distinction for Bernstein generators), the formalization proves the sharp corrected theorems together with compiling counterexamples to the unqualified statements; see `## Formalization Notes`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2605_26326` and are re-exported by [`Papers/arxiv-2605.26326.lean`](Papers/arxiv_2605_26326/):

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2605_26326/Defs.lean) | Sections 2, 3.1, 3.2 | Dynamic memory generators (`IsDMG`), Laplace-defined dynamic-memory kernels (`IsDMK`) and Lerch uniqueness, admissibility `(A1)–(A4)` (`IsAdmissibleDMG`), left/right $\mathcal{DMFI}$, $\mathcal{RL\;DMFD}$, $\mathcal{C\;DMFD}$, and consistency/admissibility proofs for classical (`rlKernel`) and tempered (`temperedKernel`) kernels. |
| [`SemigroupAndBernstein.lean`](Papers/arxiv_2605_26326/SemigroupAndBernstein.lean) | Sections 3.1, 3.3 | Laplace convolution product rule (`realLaplaceTransform_halfLineConv`), kernel and integral semigroup/commutativity theorems (`dmk_semigroup_of_continuousOn`, `dmfi_semigroup`, `dmfi_comm`), Bernstein complete monotonicity & Hausdorff–Bernstein–Widder representation, counterexamples (`not_exists_dmk_const_one`, `not_monotone_kernel_shift_exp`), and crossover generator (`crossoverDmg`). |
| [`CalculusAndLimits.lean`](Papers/arxiv_2605_26326/CalculusAndLimits.lean) | Sections 3.2, 3.4, 3.5 | Approximate-identity limits as $\alpha \to 1^-$ and $\alpha \to 0^+$, monotonicity preservation, left/right inverse relations, linearity & $L^\infty$ boundedness, nonlocal product & chain rules, integration by parts, dynamic-memory Taylor & mean-value formulas, and power/polynomial formulas. |
| [`LaplaceAndMittagLeffler.lean`](Papers/arxiv_2605_26326/LaplaceAndMittagLeffler.lean) | Sections 3.6, 3.7 | Unilateral real Laplace transforms of $\mathcal{DMFI}$ and $\mathcal{C\;DMFD}$, Laplace characterization of $\mathcal{DMMLF}$ (`IsDMMLF`), reduction to `Real.mittagLefflerOne` (`dmmlf_eq_mittagLefflerOne`), Caputo eigenvalue identity for $\Phi(p) = p$, and $\Phi(p) = 2p$ counterexample. |
| [`LangevinSystem.lean`](Papers/arxiv_2605_26326/LangevinSystem.lean) | Sections 4.1, 4.2 | $L^1$-kernel Arzelà–Ascoli compactness (`isCompact_closure_image_dmfi`), `LangevinParams`, classical and mild solution predicates (`IsClassicalLangevinSol`, `IsMildLangevinSol`), exact Volterra integral identity (`langevin_sol_to_exact_integral`), and initial-condition/boundary discrepancy theorems. |
| [`LangevinExistenceAndSchemes.lean`](Papers/arxiv_2605_26326/LangevinExistenceAndSchemes.lean) | Sections 4.2, 4.3, 4.4 | Bundled operator `langevinCMap`, Banach contraction existence & uniqueness (`langevin_sol_unique_of_contraction`), Schauder existence (`exists_mildLangevinSol_schauder`, `exists_mildLangevinSol_lipschitz`), sharpness counterexamples, concrete 2D tempered instantiation, predictor–corrector scheme, and classical/tempered/Mittag–Leffler/Prabhakar recoveries. |
