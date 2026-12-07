# Imaginary Barrier, Real Transfer: Non-Hermitian Dynamical Tunnelling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Eva-Maria Graefe, *"Imaginary Barrier,
Real Transfer: Non-Hermitian Dynamical Tunnelling"* (`arXiv:2608.16545v1`), inside
`namespace Papers.arxiv_2608_16545`.

## Formalization Notes

The notes below record four minor statement discrepancies encountered in the compiled LaTeX source
`dynamical_tunneling_absorbing_barrier.tex` (`arXiv:2608.16545v1`,
Eva-Maria Graefe, *Imaginary Barrier, Real Transfer: Non-Hermitian Dynamical Tunnelling*).
All four are algebraic/sign slips whose intended mathematical conclusions remain intact and are
formalized alongside machine-checked disproofs and adjusted formulations inside
`namespace Papers.arxiv_2608_16545` under standard Lean axioms.

---

### 1. Outer-Well Decoupling Limit Energy — Eq. (6)

- **Source location**: `dynamical_tunneling_absorbing_barrier.tex`, Eq. (6) (line 110, `arXiv:2608.16545v1`).
- **Source statement**: For $\Gamma_0 \to \infty$, the real outer-well limiting eigenvalues are written as
  $$E_{j,\text{ real}}^{(\infty)} = \frac{\hbar^2 \pi^2 j^2}{m(L-a)^2}.$$
- **Note**: Under the Hamiltonian $\hat{K} = \frac{1}{2m}\hat{p}^2 + V(\hat{q})$ in Eq. (2)
  with hard-wall boundary conditions on two outer segments of width $L - a$, the quantization
  condition $\sin((L-a)k) = 0$ with $k = \sqrt{2mE}/\hbar$ gives $k_j = \frac{j\pi}{L-a}$ and hence
  $$E_{j,\mathrm{real}}^{(\infty)} = \frac{\hbar^2 k_j^2}{2m} = \frac{\hbar^2 \pi^2 j^2}{2m(L-a)^2}.$$
  Equation (6) omits the factor of $2$ in the denominator. Note that the dashed black reference
  lines in the top-left panel of Fig. 3 (`Box_abs.pdf`, with $L = 4$, $a = 1$, $L - a = 3$, and
  dimensionless $\hbar = m = 1$) lie at $\pi^2 / 18 \approx 0.548$, $2\pi^2 / 9 \approx 2.193$,
  and $\pi^2 / 2 \approx 4.935$, matching the amended formula with the factor of $2$.
- **Lean 4 disproof & adjusted formulation** (`Papers/arxiv_2608_16545/SquareWellLimit.lean`):
  - Disproof: `Papers.arxiv_2608_16545.paper_outerWellEnergy_erratum` shows that for all
    $a < L$, $0 < m$, $0 < \hbar$, and $j \ge 1$, the Eq. (6) expression equals
    $2 \cdot \mathrm{outerWellEigenenergy}\;L\;a\;m\;\hbar\;j$ and strictly differs from the true
    limit.
  - Amended results: `Papers.arxiv_2608_16545.outerWellEigenenergy`,
    `Papers.arxiv_2608_16545.tendsto_even_or_odd_real_branch`,
    `Papers.arxiv_2608_16545.exists_outerWell_branches`, and
    `Papers.arxiv_2608_16545.exists_outerWell_eigenpair_branches`.

---

### 2. Inner-Barrier Decaying Wave Numbers — Prose before Eq. (7)

- **Source location**: `dynamical_tunneling_absorbing_barrier.tex`, line 111 (`arXiv:2608.16545v1`).
- **Source statement**: The text states that $\sin(a\tilde{k}) = 0$ or $\cos(a\tilde{k}) = 0$ yields
  $\tilde{k}_n = \frac{n\pi}{a}$.
- **Note**: While $\sin(a\tilde{k}) = 0$ occurs at integer multiples $\frac{n\pi}{a}$,
  $\cos(a\tilde{k}) = 0$ occurs at half-integer multiples $\frac{(2n+1)\pi}{2a}$. Combining both
  conditions gives $\tilde{k}_j = \frac{j\pi}{2a}$ ($j \in \mathbb{Z}$), omitting a factor of $2$
  in the denominator (e.g., $\tilde{k} = \frac{\pi}{2a}$ satisfies $\cos(a\tilde{k}) = 0$).
  Equation (7) immediately following (`E_{j,\mathrm{decay}}^{(\infty)} = \frac{\hbar^2\pi^2 j^2}{8ma^2} - i\Gamma_0`)
  already uses the corrected wave numbers $\tilde{k}_j = \frac{j\pi}{2a}$.
- **Lean 4 disproof & adjusted formulation** (`Papers/arxiv_2608_16545/SquareWellLimit.lean`):
  - Disproof and characterization: `Papers.arxiv_2608_16545.paper_decayWaveNumber_erratum`
    witnesses the counterexample $\tilde{k} = \frac{\pi}{2a}$ for all $a > 0$ and establishes the
    exact equivalence
    $$(\sin(a\tilde{k}) = 0 \lor \cos(a\tilde{k}) = 0) \iff \exists j \in \mathbb{Z},\; \tilde{k} = \frac{j\pi}{2a}.$$
  - Repaired Eq. (7) branches: `Papers.arxiv_2608_16545.innerBarrierDecayEnergy`,
    `Papers.arxiv_2608_16545.tendsto_decay_branch_even`,
    `Papers.arxiv_2608_16545.tendsto_decay_branch_odd`,
    `Papers.arxiv_2608_16545.exists_decay_branch`, and
    `Papers.arxiv_2608_16545.exists_decay_eigenpair_branch`.

---

### 3. Exact $3 \times 3$ Eigenvectors — Eq. (9)

- **Source location**: `dynamical_tunneling_absorbing_barrier.tex`, Eq. (9) (lines 134–135, `arXiv:2608.16545v1`).
- **Source statement**: For the Hamiltonian
  $$\hat{K} = \begin{pmatrix} 0 & -v & 0 \\ -v & -2i\gamma & -v \\ 0 & -v & 0 \end{pmatrix}$$
  in Eq. (8), Eq. (9) writes the eigenvectors for
  $\lambda_\pm = -i\gamma \pm \sqrt{2v^2 - \gamma^2}$ as $\phi_\pm = (v, \lambda_\pm, v)^T$.
- **Note**: Because the off-diagonal coupling entries are $-v$ rather than $+v$, the first
  component of $\hat{K}(v, \lambda_\pm, v)^T$ is $-v\lambda_\pm$ instead of $+v\lambda_\pm$.
  In fact, for $v > 0$ and $\gamma > 0$, $(v, \lambda_\pm, v)^T$ is not an eigenvector of $\hat{K}$
  for any eigenvalue $\mu \in \mathbb{C}$. The true eigenvectors are $(v, -\lambda_\pm, v)^T$.
- **Lean 4 disproof & adjusted formulation** (`Papers/arxiv_2608_16545/MatrixModel.lean`):
  - Disproofs: `Papers.arxiv_2608_16545.paper_eigvecPlus_erratum`,
    `Papers.arxiv_2608_16545.paper_eigvecMinus_erratum` (not $\lambda_\pm$-eigenvectors for
    any $v > 0$), and `Papers.arxiv_2608_16545.paper_eigvecPlus_not_eigenvector`,
    `Papers.arxiv_2608_16545.paper_eigvecMinus_not_eigenvector` (not $\mu$-eigenvectors for any
    $\mu \in \mathbb{C}$ when $v > 0, \gamma > 0$).
  - Amended results: `Papers.arxiv_2608_16545.eigvecPlus`,
    `Papers.arxiv_2608_16545.eigvecMinus`,
    `Papers.arxiv_2608_16545.hasEigenvector_eigPlus`,
    `Papers.arxiv_2608_16545.hasEigenvector_eigMinus`,
    `Papers.arxiv_2608_16545.eigenspace_plus_eq_span`,
    `Papers.arxiv_2608_16545.eigenspace_minus_eq_span`, and
    `Papers.arxiv_2608_16545.threeSiteHamiltonian_eq_conj_diagonal`.

---

### 4. Large-$\gamma$ Eigenvectors, Initial Expansion, and Time Evolution — Eqs. (11)–(13)

- **Source location**: `dynamical_tunneling_absorbing_barrier.tex`, Eqs. (11)–(13) (lines 154–163, `arXiv:2608.16545v1`).
- **Source statement**: Setting $\epsilon = v/\gamma \ll 1$, the source writes:
  - Eq. (11) (line 154):
    $\phi_+ \approx \frac{1}{\sqrt{2}}(1, -i\epsilon, 1)^T$, $\phi_- \approx (\epsilon, i, \epsilon)^T$;
  - Eq. (12) (line 158): $\psi(0) \approx \frac{1}{\sqrt{2}}\left(\phi_0 + \phi_+ + \frac{\epsilon}{\sqrt{2}}\phi_-\right)$;
  - Eq. (13) (line 163): $\psi(t) \approx \frac{1}{2}\left(1 + e^{-\gamma\epsilon^2 t},\; \frac{\epsilon}{\sqrt{2}}e^{-2\gamma t},\; -1 + e^{-\gamma\epsilon^2 t}\right)^T$.
- **Note**:
  1. Using the true eigenvectors $(v, -\lambda_\pm, v)^T$ and $\lambda_+ = -i v^2/\gamma + O(v\epsilon^3)$,
     $\lambda_- = -2i\gamma + i v^2/\gamma + O(v\epsilon^3)$, the leading-order eigenvectors are
     $\phi_+ \approx \frac{1}{\sqrt{2}}(1, +i\epsilon, 1)^T$ (opposite sign in the middle component)
     and $\phi_- \approx (\epsilon/2, i, \epsilon/2)^T$ (outer entries $\epsilon/2$ rather than $\epsilon$).
     The expressions in Eq. (11) yield $O(v)$ eigenvalue residuals ($\ge 2v$ and $\ge v$ for
     $\gamma \ge 2v > 0$), whereas the repaired approximations achieve $O(v\epsilon^2)$ residuals
     ($\le 2v\epsilon^2$).
  2. Expanding $(1,0,0)^T$ in the inaccurate Eq. (11) basis cancels in the middle component at $t = 0$
     only because the two discrepancies offset there, leaving a vector differing from $(1,0,0)^T$
     in Euclidean norm by $\epsilon^2/\sqrt{2} > 0$.
  3. Propagating the expansion to Eq. (13) produces a real middle entry
     $\frac{\epsilon}{2\sqrt{2}}e^{-2\gamma t}$ that is $O(\epsilon)$ nonzero at $t = 0$. The true
     middle entry of $e^{-i\hat{K}t}(1,0,0)^T$ is pure imaginary,
     $\frac{i\epsilon}{2}\bigl(e^{-\gamma\epsilon^2 t} - e^{-2\gamma t}\bigr) + O(\epsilon^2)$,
     vanishes at $t = 0$, and differs from Eq. (13) by $\frac{\epsilon}{2\sqrt{2}}$ at $t = 0$ and
     by at least $\frac{\epsilon}{8}$ at $t = 1/\gamma$ for all $\gamma \ge 20v > 0$.
  Notice that the outer-site transfer conclusion ($e^{-i\hat{K}t}(1,0,0)^T \to \frac{1}{2}(1,0,-1)^T$
  with decaying $O(\epsilon^2)$ middle-site population) holds unconditionally for all $v, \gamma > 0$.
- **Lean 4 disproofs & adjusted formulations** (`Papers/arxiv_2608_16545/MatrixDynamics.lean`):
  - Disproofs: `Papers.arxiv_2608_16545.paper_asymp_eigvec_erratum`,
    `Papers.arxiv_2608_16545.paper_asymp_init_expansion_erratum`, and
    `Papers.arxiv_2608_16545.paper_asymp_evolution_erratum`.
  - Repaired asymptotics and uniform error bounds:
    `Papers.arxiv_2608_16545.repairedAsympEigvecPlus`,
    `Papers.arxiv_2608_16545.repairedAsympEigvecMinus`,
    `Papers.arxiv_2608_16545.repairedAsympEigvecPlus_residual_le`,
    `Papers.arxiv_2608_16545.repairedAsympEigvecMinus_residual_le`,
    `Papers.arxiv_2608_16545.repairedAsympEvolution`,
    `Papers.arxiv_2608_16545.timeEvolution_sub_repairedAsympEvolution_norm_le`,
    `Papers.arxiv_2608_16545.timeEvolution_uniform_asymp` (uniform $\le 5(v/\gamma)^2$ error for
    all $v > 0$, $\gamma \ge 2v$, $t \ge 0$),
    `Papers.arxiv_2608_16545.norm_timeEvolution_center_le`, and
    `Papers.arxiv_2608_16545.norm_sq_timeEvolution_center_le`.

## Source & Attribution

- **Title**: *Imaginary Barrier, Real Transfer: Non-Hermitian Dynamical Tunnelling*
- **Author(s)**: Eva-Maria Graefe
- **Copyright**: Copyright © 2026 Eva-Maria Graefe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16545 (`arXiv:2608.16545v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All analytical models, spectral characterizations, parity symmetries,
  dissipativity/norm-decay laws, first-order overlaps and narrow-barrier asymptotics, general
  parity-doublet relaxation, exact quantization conditions, $\Gamma_0 \to \infty$ decoupling limits
  (including Banach fixed-point existence of converging eigenvalue branches), exact $3 \times 3$
  matrix dynamics (both away from and at the exceptional point), long-time dark-state relaxation,
  uniform large-damping error bounds, and the paraxial multimode waveguide model are formalized.
- **Numerical figures**: Plots of numerical eigenvalue continuations and split-operator /
  finite-difference wave-packet propagations at specific benchmark parameters (Figs. 1–3 and Fig. 5
  in `dynamical_tunneling_absorbing_barrier.tex`) are illustrative numerical simulations rather than
  formal proofs; the underlying operators, parameter profiles (including Fig. 5's $\mathrm{LiNbO}_3$
  / SiN parameters), limiting asymptotes, and asymptotic doublet-relaxation mechanisms are proved
  analytically.
- **Statement discrepancies**: Four minor algebraic/sign slips in the source preprint are
  disproved on the exact canonical carriers and amended; see `## Formalization Notes` for
  details on Eq. (6), the prose preceding Eq. (7) (line 111), Eq. (9), and Eqs. (11)–(13).

## Module Map

| File | Description | Source lines (`dynamical_tunneling_absorbing_barrier.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_16545.lean` | Root module re-exporting all five components | Full preprint (`arXiv:2608.16545v1`) |
| `Papers/arxiv_2608_16545/MatrixModel.lean` | $3 \times 3$ matrix Hamiltonian, eigenvalues, EP non-diagonalizability, diagonalization, resonance trapping, Eq. (9) disproof & repair | Lines 120–149 (Eqs. (8)–(9), Fig. 4) |
| `Papers/arxiv_2608_16545/MatrixDynamics.lean` | Exact $e^{-iKt}\|L\rangle$ and Jordan-block dynamics, $t \to \infty$ relaxation, $O((v/\gamma)^2)$ uniform asymptotics, Eqs. (11)–(13) disproofs & repairs | Lines 146–165 (Eqs. (10)–(13)) |
| `Papers/arxiv_2608_16545/SquareWell.lean` | Absorbing infinite square well, parity decomposition, $\mathrm{Re}(E) > 0$ & $-\Gamma_0 < \mathrm{Im}(E) < 0$, full quantization equivalence | Lines 69–97 (Eqs. (2)–(5)) |
| `Papers/arxiv_2608_16545/SquareWellLimit.lean` | $\Gamma_0 \to \infty$ decoupling limits (`outerWellEigenenergy`, `innerBarrierDecayEnergy`), Banach fixed-point branch existence, Eq. (6) & line 111 disproofs & repairs | Lines 106–118 (Eqs. (6)–(7), Fig. 3) |
| `Papers/arxiv_2608_16545/HarmonicAndWaveguide.lean` | Harmonic trap with Gaussian imaginary barrier, Hermite overlaps & $\sigma \to 0^+$ limits, parity-doublet relaxation, paraxial waveguide operator & $\mathrm{LiNbO}_3$/SiN loss profile | Lines 34, 46–66, 167–186 (Eqs. (1), (14), Figs. 1, 2, 5) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2608_16545
lake exe axioms --module Papers.arxiv_2608_16545
```
