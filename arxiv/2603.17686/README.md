# On Maximal Positive Invariant Set Computation for Rank-Deficient Linear Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bogdan Gheorghe, Daniel Ioan, Cristian Flutur, Ionela Prodan, and Florin Stoican, *"On maximal positive invariant set computation for rank-deficient linear systems"* (`arXiv:2603.17686v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Bogdan Gheorghe, Daniel Ioan, Cristian Flutur, Ionela Prodan, and Florin Stoican, *"On maximal positive invariant set computation for rank-deficient linear systems"* (`arXiv:2603.17686v1`), together with compiling Lean 4 counterexamples and amended statements.

### 1. Untransposed $U$ in Proposition 1, Eq. (23)

- **Location**: `chapters/4_main_idea.tex`, line 45 (Proposition 1, Eq. (23)).
- **Note**: Eq. (23) writes
  $$\Phi_x^{[2]} = \biggl\{x : F_z \begin{bmatrix} (S_{11})^p & (S_{11})^{p-1} T \end{bmatrix} U x \le \theta_z\biggr\}$$
  with $U x$ instead of $U^\top x$. In the proof (`chapters/4_main_idea.tex:59`), the transformed initial state is $y_0 = U^\top x_0$ (so $x_0 = U y_0$), and in Proposition 2 (`chapters/4_main_idea.tex:135`, Eq. (34)) the same lifting map is written with $U^\top x$. When $U$ is orthogonal with $U^\top \ne U$, using $U x$ applies the wrong orthogonal transformation.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2603_17686.counterexample_prop_p_untransposed_U` in `Papers/arxiv_2603_17686/PolyhedralMPI.lean` takes $d_1 = 2$, $d_2 = 1$, $n = 3$, $p = 1$ ($p + 1 = 2 < 3 = n$), $\bar k = 0$, $S_{11} = I_2$, $S_{12} = 0$, $S_{22} = 0$, orthogonal $U = \begin{bmatrix} R & 0 \\ 0 & 1 \end{bmatrix}$ with $R = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$, and $\overline{\mathcal{X}} = \{x \in \mathbb{R}^3 : I_3 x \le (0, 0, 0)\}$. For $x = ((0, -1), 0)$, $x \in \Phi_x$ holds ($U^\top x = ((-1, 0), 0) \le 0$), whereas $U x = ((1, 0), 0)$ yields $F_z \begin{bmatrix} S_{11}^1 & S_{11}^0 T \end{bmatrix} U x = ((0, 1), 0) \not\le (0, 0, 0)$.
  - Adjusted formulation: Replace $U x$ by $U^\top x$ in Eq. (23), formalized in `Papers.arxiv_2603_17686.prop_polyhedral_mpi`.

### 2. Nilpotency Index Off-by-One Between Eq. (19) and Eqs. (22)–(23)

- **Location**: `chapters/4_main_idea.tex`, lines 22 and 43–45 (Proposition 1, Eq. (19) and Eqs. (22)–(23)).
- **Note**: Eq. (19) assumes $(S_{22})^{p+1} = 0$, while Eq. (22) intersects only steps $k = 0, \dots, p - 1$ ($p$ iterations) and Eq. (23) evaluates the reduced dynamics starting at step $k = p$ under the assumption $y_{2, k} = 0$ for all $k \ge p$ (`chapters/4_main_idea.tex:95-106`). When $(S_{22})^{p+1} = 0$ holds with $(S_{22})^p \ne 0$, at $k = p$ the nilpotent component $y_{2, p} = (S_{22})^p y_{2, 0}$ need not vanish, so step $k = p$ is omitted from $\Phi_x^{[1]}$ and unconstrained in $\Phi_z$. Notice that Section 5 (`chapters/5_illustrative_example.tex:18`) and Remark 3 (`chapters/4_main_idea.tex:230`) match the convention $(S_{22})^p = 0$ ($p = \max_\ell p_\ell$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2603_17686.counterexample_prop_p_nilpotent_p_plus_one` in `Papers/arxiv_2603_17686/PolyhedralMPI.lean` takes $d_1 = 1$, $d_2 = 2$, $n = 3$, $p = 1$ ($p + 1 = 2 < 3 = n$), $S_{11} = I_1$, $S_{12} = 0$, $S_{22} = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ (so $(S_{22})^{p+1} = 0$ and $\mathrm{eig}(S_{22}) = \{0\}$), $U = I_3$, $\bar k = 0$, and $\overline{\mathcal{X}} = \{x \in \mathbb{R}^3 : x_{2, 1} \le 0\}$. The state $x = (0, (0, 1))$ satisfies both $\Phi_x^{[1]}$ ($k = 0$) and the reduced inequality from $\Phi_z$, yet $A_\circ x = (0, (1, 0)) \notin \overline{\mathcal{X}}$ at $k = 1$.
  - Adjusted formulation: Either assume $(S_{22})^p = 0$ ($p \ge 1$) for the step-$p$ split (`Papers.arxiv_2603_17686.prop_polyhedral_mpi` and `prop_cz_mpi`), or keep $(S_{22})^{p+1} = 0$ and split at step $p + 1$ with $\Phi_x^{[1]} = \bigcap_{k=0}^p \{x : F A_\circ^k x \le \theta\}$ and lifting matrix $\begin{bmatrix} (S_{11})^{p+1} & (S_{11})^p T \end{bmatrix} U^\top$ (`Papers.arxiv_2603_17686.prop_polyhedral_mpi_of_pow_succ_eq_zero` and `prop_cz_mpi_of_pow_succ_eq_zero`).

### 3. Omitted $U^\top$ Factor Before $c^{[1]}$ in Proposition 2, Eq. (32)

- **Location**: `chapters/4_main_idea.tex`, line 124 (Proposition 2, Eq. (32)).
- **Note**: In the constrained-zonotope intersection formula Eq. (32), the third block row of the equality right-hand side vector is written as
  $$c^{[2]} - \begin{bmatrix} (S_{11})^p & (S_{11})^{p-1} T \end{bmatrix} c^{[1]},$$
  omitting $U^\top$ before $c^{[1]}$, whereas the corresponding matrix block on line 123 includes $U^\top$ before $G^{[1]}$ ($\begin{bmatrix} (S_{11})^p & (S_{11})^{p-1} T \end{bmatrix} U^\top G^{[1]}$) and line 135 applies $\begin{bmatrix} (S_{11})^p & (S_{11})^{p-1} T \end{bmatrix} U^\top$ to $x = c^{[1]} + G^{[1]} \lambda_1$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2603_17686.counterexample_prop_cz_missing_U_transpose_on_center` in `Papers/arxiv_2603_17686/ZonotopeMPI.lean` takes $d_1 = 2$, $d_2 = 1$, $n = 3$, $p = 1$ ($p + 1 = 2 < 3 = n$), $S_{11} = I_2$, $S_{12} = 0$, $S_{22} = 0$, $U = \begin{bmatrix} R & 0 \\ 0 & 1 \end{bmatrix}$ with $R = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$, and singleton sets $\Phi_x^{[1]} = \{((0, 1), 0)\}$ ($c^{[1]} = ((0, 1), 0)$) and $\Phi_z = \{(1, 0)\}$ ($c^{[2]} = (1, 0)$). Then $c^{[1]} \in \Phi_x^{[1]} \cap \Phi_x^{[2]}$ since $\begin{bmatrix} I_2 & 0 \end{bmatrix} U^\top c^{[1]} = (1, 0)$, whereas omitting $U^\top$ before $c^{[1]}$ yields the inconsistent equality $(0, 0) = (1, 0) - (0, 1)$ and an empty constrained zonotope.
  - Adjusted formulation: Replace $c^{[1]}$ by $U^\top c^{[1]}$ in the third block of the equality vector in Eq. (32), formalized in `Papers.arxiv_2603_17686.prop_cz_mpi`.

## Source & Attribution

- **Title**: *On maximal positive invariant set computation for rank-deficient linear systems*
- **Author(s)**: Bogdan Gheorghe, Daniel Ioan, Cristian Flutur, Ionela Prodan, Florin Stoican
- **Copyright**: Copyright © 2026 Bogdan Gheorghe, Daniel Ioan, Cristian Flutur, Ionela Prodan, Florin Stoican (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17686 (`arXiv:2603.17686v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, algorithmic equivalences, structural remarks, benchmark systems, and counterexamples are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Section 2 (`Preliminaries.lean`)**: Open-loop LTI dynamics (Eq. (1)), static feedback closed-loop dynamics $x_{k+1} = (A + B K) x_k$ (Eq. (2)), closed-loop constraint set $\overline{\mathcal{X}} = \mathcal{X} \cap \{x : K x \in \mathcal{U}\}$ (Eq. (3)), standard MPI backward reachability sequence (Eq. (4)), finite-horizon intersection form (Eq. (5)), order-theoretic maximality (`IsGreatest`), polyhedral half-space representations (Eqs. (6)–(7)), and constrained-zonotope representation, convexity, compactness, intersection closure, and recursive predecessor steps (Eqs. (8)–(11)).
- **Section 3 & Section 4.1 (`PolyhedralMPI.lean`)**: Orthogonal Schur power identity $A_\circ^k = (U S U^\top)^k = U S^k U^\top$, zero eigenvalues and rank deficiency for nilpotent $(2,2)$ Schur blocks, deadbeat termination, upper-triangular block power expansion, nilpotent truncation, transition coupling matrix $T = \sum_{i=0}^p S_{11}^{-i} S_{12} S_{22}^i$ (Eq. (20)), reduced dynamics $z_{k+1} = S_{11} z_k$, Proposition 1 (Eqs. (21)–(24)) in both the $(S_{22})^p = 0$ and $(S_{22})^{p+1} = 0$ formulations, and fixed-point transfer to the infinite-horizon MPI set.
- **Section 4.2 & Section 4.3 (`ZonotopeMPI.lean`)**: Schur-coordinate decomposition, reduced constrained-zonotope constraint set (Eq. (36)), Proposition 2 (Eqs. (32)–(36)) in both nilpotency conventions, Algorithm 1 geometric equivalence between the polyhedral and constrained-zonotope branches, Remark 1 (early termination when $\bar k < p$), Remark 2 (translation invariance of $\Phi_x^{[2]}$ along the embedded $d_2$-dimensional null subspace), and Remark 3 (block-diagonal Jordan nilpotency filtration).
- **Section 2, Section 3 & Section 5 (`Examples.lean`)**: Infinity-norm unit hyperrectangles in zonotopic and half-space form, the Section 2 2D LTI benchmark, the Section 3 / Section 5.1 6D singular benchmark (including an explicit length-2 Jordan chain at $\lambda = 0$), the Section 5.2 Coupled Spring Experiment (CSE) continuous-time and forward-Euler discrete-time dynamics, and a joint non-vacuity witness on a non-degenerate $4 \times 4$ singular system.

Note on numerical experiments: the empirical MPT3/CasADi runtime and inequality-count plots in Figure 3 (`chapters/5_illustrative_example.tex:95-116`) are computational benchmarks rather than mathematical theorems; the underlying CSE mathematical model and all theoretical results are formalized.

## Module Map

- `Papers/arxiv_2603_17686.lean`: Root export module importing all submodules.
- `Papers/arxiv_2603_17686/Preliminaries.lean`: Section 2 LTI dynamics, MPI recurrence, polyhedral half-spaces, and constrained zonotopes.
- `Papers/arxiv_2603_17686/PolyhedralMPI.lean`: Section 3 Schur power identities and Section 4.1 Proposition 1.
- `Papers/arxiv_2603_17686/ZonotopeMPI.lean`: Section 4.2 Proposition 2, Section 4.3 Algorithm 1, and Remarks 1–3.
- `Papers/arxiv_2603_17686/Examples.lean`: Section 2, Section 3, and Section 5 dynamical benchmarks and joint non-vacuity.
- `## Formalization Notes`: Mathematical discrepancies identified in `arXiv:2603.17686v1` with Lean 4 counterexamples and adjusted formulations.
