# Learning to Discover Iterative Spectral Algorithms (`arXiv:2602.09530v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, polynomial state-space recurrences, neural
network engine parameterizations, spectral task metrics, and Chebyshev minimax optimality-gap theory
from *Learning to Discover Iterative Spectral Algorithms* (`arXiv:2602.09530v2`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in compiled `arXiv:2602.09530v2`
(*Learning to Discover Iterative Spectral Algorithms* by Zihang Liu, Oleg Balabanov, Yaoqing Yang,
and Michael W. Mahoney) along with their amended statements and compiling witnesses in
`namespace Papers.arxiv_2602_09530`.

### 1. Proposition 3.2 Terminal Readout Notation (Section 3.2, `sections/problem_setup.tex`)

- **Source location**: `sections/problem_setup.tex`, lines 145–159 (Section 3.2, Proposition 3.2).
- **Source statement**: Under $\gamma_k = 0$ for all $1 \le k < d$ and terminal readout coefficients
  $\eta_d = \alpha_d = \beta_d = 0$, Proposition 3.2 states that $\mathbf{C}_k$ satisfies the
  homogeneous three-term recurrence $\mathbf{C}_{k+1} = \eta_k \mathbf{C}_{k-1} + \alpha_k
  \mathbf{C}_k + \beta_k \mathbf{X} \mathbf{C}_k$ ($1 \le k < d$) and writes the output expansion as
  $$\mathbf{C}_d = \gamma_d \mathbf{I} + \gamma_d \sum_{k=1}^{d-1} \rho_k \mathbf{C}_k.$$
- **Note**: On the left-hand side of the display, $\mathbf{C}_d$ denotes the third block of
  $\mathbf{V}_d = [\mathbf{A}_d, \mathbf{B}_d, \mathbf{C}_d]^{\mathrm{T}}$, which is determined
  exclusively by $\mathbf{M}_0, \dots, \mathbf{M}_{d-1}$ prior to applying the terminal readout
  $\mathbf{M}_d = [\gamma_d \mathbf{I}, \eta_d \mathbf{I}, \alpha_d \mathbf{I} + \beta_d \mathbf{X}]$
  and is therefore independent of $\gamma_d$ and $\{\rho_k\}$. The expansion holds for the terminal
  readout output $\mathbf{V}_{d+1} = \mathbf{M}_d \mathbf{V}_d = P(\mathbf{X}) = \gamma_d \mathbf{A}_d$.
- **Witness & repair**: `Papers.arxiv_2602_09530.prop_basis_expansion_lhs_notation_counterexample`
  (`StateRecurrence.lean`) constructs a positive-definite diagonal matrix
  $\mathbf{X} = \mathrm{diag}(1, 2) \in \mathbb{R}^{2 \times 2}$ at $d = 2$ satisfying all
  assumptions of Proposition 3.2 ($\gamma_1 = 0$, $\eta_2 = \alpha_2 = \beta_2 = 0$, $\gamma_2 = 1$,
  $\rho_1 = 1$, $\beta_1 = 1$, $\eta_1 = \alpha_1 = 0$) for which
  $\mathbf{C}_2 = \mathbf{X}^2 \neq \mathbf{I} + \mathbf{X} = \gamma_2 \mathbf{I} + \gamma_2 \rho_1
  \mathbf{C}_1$, while `prop_basis_expansion` and `prop_basis_expansion_matrix` prove the identity
  for the terminal output `threeTermPoly c d` and `threeTermMatrixOutput c d X`.

### 2. Subnetwork Weight and Index Notation in Algorithms 2 and 3 (Appendix B.2, `sections/appendix.tex`)

- **Source location**: `sections/appendix.tex`, lines 156–175 (Appendix B.2, Algorithm 2) and
  lines 190–213 (Appendix B.2, Algorithm 3).
- **Source statements**:
  1. In Algorithm 2, line 156 declares $\mathbf{W}_1, \mathbf{W}_2 \in \mathbb{R}^{d_{\mathrm{in}}
     \times d_{\mathrm{hid}}}$, $\mathbf{W}_3 \in \mathbb{R}^{d_{\mathrm{hid}} \times k_0}$, and
     $\mathbf{W}_4 \in \mathbb{R}^{d_{\mathrm{hid}} \times 4}$ with $d_{\mathrm{in}} = 2 l_0$ and
     $d_{\mathrm{hid}} = 4 k_0 + 8$. While the prose (line 140) specifies that the second subnetwork
     is parameterized by $\mathbf{W}_2, \mathbf{W}_4$, line 170 writes
     $\mathbf{y}_2 \leftarrow \mathbf{W}_4^{\mathrm{T}} \sigma(\mathbf{W}_3^{\mathrm{T}} \mathbf{x})$
     (and line 168 writes $\min_{1 \le i \le n} |(\mathbf{y}_1)_i|$ for $\mathbf{y}_1 \in \mathbb{R}^{k_0}$).
  2. In Algorithm 3, line 197 declares output $\mathbf{e} \in \mathbb{R}^5$, whereas lines 202–210
     compute two vectors $\mathbf{y}_1, \mathbf{y}_2 \in \mathbb{R}^5$ (writing $\mathbf{x}$ in place
     of $\mathbf{x}_1, \mathbf{x}_2$ and $\mathbf{W}_3^{\mathrm{T}}$ in both lines 202 and 204
     despite declaring $\mathbf{W}_3, \mathbf{W}_4 \in \mathbb{R}^{d_{\mathrm{hid}} \times 5}$) and
     return the concatenation $\mathbf{e} \leftarrow [\mathbf{y}_1^{\mathrm{T}},
     \mathbf{y}_2^{\mathrm{T}}]^{\mathrm{T}} \in \mathbb{R}^{10}$.
- **Witness & repair**:
  - In `NeuralEngine.lean`, `eigenHiddenDim_ne_rank` proves $4 k_0 + 8 \neq k_0$ for every
    $k_0 \in \mathbb{N}$, confirming that $\sigma(\mathbf{W}_3^{\mathrm{T}} \mathbf{x}) \in
    \mathbb{R}^{k_0}$ cannot be multiplied on the left by $\mathbf{W}_4^{\mathrm{T}} \in
    \mathbb{R}^{4 \times d_{\mathrm{hid}}}$; `eigenSubnetwork2` and `eigenEmbedEval` implement
    $\mathbf{W}_4^{\mathrm{T}} \sigma(\mathbf{W}_2^{\mathrm{T}} \mathbf{x})$ and take the minimum
    over $i \in \mathrm{Fin}\,k_0$.
  - `linsolveEmbedEval_blocks_and_dim` proves $\neg\,\mathrm{Nonempty}(\mathrm{Fin}\,10 \simeq
    \mathrm{Fin}\,5)$ and formalizes the two-branch embedding into $\mathrm{Fin}\,10 \to \mathbb{R}$
    using $(\mathbf{W}_1, \mathbf{W}_3)$ on $\mathbf{x}_1$ and $(\mathbf{W}_2, \mathbf{W}_4)$ on
    $\mathbf{x}_2$.

### 3. Anchor-Layer Schedule Direction (Appendix C.2, `sections/appendix.tex`)

- **Source location**: `sections/appendix.tex`, lines 272–281 (Appendix C.2, Eqs. (18)–(19)).
- **Source statement**: For total training steps $T$ and current step $t$, lines 275–280 define the
  anchor layer $s = \lfloor T / t \rfloor$ and unnormalized weights $w_k^t = 1$ if $k = s$ and
  $1 / (k - s)^2$ otherwise, accompanied by the statement that at the beginning of training $w$ is
  larger for earlier layers and as training proceeds $s$ moves from the first layer to the last layer.
- **Note**: As a function of $t \ge 1$, $s(t) = \lfloor T / t \rfloor$ is antitone rather than
  monotone increasing: it starts at $s(1) = T$ and decreases to $s(T) = 1$, shifting weight from
  later layers toward layer $1$ as $t$ increases. In addition, adjacent layers $|k - s| = 1$ have
  $1 / (k - s)^2 = 1 = w_s^t$, so $w_s^t$ is a weak maximum across all $k$ and strict for $|k - s| \ge 2$.
- **Witness & repair**: `anchorLayer_antitone` and `anchorLayer_endpoint_weight_reversal`
  (`NeuralEngine.lean`) prove antitonicity of `anchorLayer T` and exhibit the weight reversal on
  $D = 5, T = 100$ between $t = 20$ ($s = 5$) and $t = 100$ ($s = 1$). `rawLayerWeight_succ`,
  `rawLayerWeight_le_quarter_of_dist_ge_two`, and `normalizedLayerWeight_simplex_and_max` establish
  exact weight bounds, while `progressiveAnchorLayer` ($\lceil D t / T \rceil$) and
  `progressiveAnchorLayer_monotone_and_endpoints` formalize the monotone $1$-to-$D$ progression.

### 4. Chebyshev Window Verification Objective Baseline and Uniqueness Conditions (Appendix G, `sections/appendix.tex`)

- **Source location**: `sections/appendix.tex`, lines 815–821 (Appendix G, Eq. (27)),
  cross-referenced from `sections/discussions.tex`, lines 7–9 (Section 6).
- **Source statement**: Eq. (27) defines
  $$\mathcal{L}(c_1, c_2) = \frac{\max_{t \in [-1, 1]} |P(c_1 t + c_2)|}{A(c_1)}$$
  with $A(c_1) = a_d c_1^d$, and states that if $P$ is a true Chebyshev polynomial then there exists
  a unique window parameter $(c_1^*, c_2^*)$ such that $\mathcal{L} \to 0$.
- **Note**:
  1. By the minimal norm bound in Condition 2 of the same section (line 815), every degree-$d$
     polynomial ($d \ge 1$) with nonzero leading coefficient $A(c_1)$ satisfies
     $\max_{t \in [-1, 1]} |P(c_1 t + c_2)| / |A(c_1)| \ge 2^{-(d-1)} > 0$. Thus the raw ratio in
     Eq. (27) is bounded below by $2^{-(d-1)}$ rather than $0$; it is the excess optimality gap
     $\max_{t \in [-1, 1]} |P(c_1 t + c_2)| / |A(c_1)| - 2^{-(d-1)}$ (described in Section 6, line 8
     as comparing the observed peak value to the theoretical minimax bound) that vanishes at scaled
     Chebyshev polynomials.
  2. Window uniqueness requires positive scale $c_1 > 0$ (since $t \mapsto -t$ preserves $[-1, 1]$)
     and degree $d \ge 2$ (since at $d = 1$, $T_1(t) = t$ is homogeneous and every $c_1 \neq 0$
     attains the minimax bound $2^0 = 1$ around the root).
- **Witness & repair**: In `ChebyshevMinimax.lean`, `chebyshevWindowRatio_ge_minimax` proves the
  lower bound $2^{-(d-1)} \le \text{chebyshevWindowRatio}\;P\;c_1\;c_2$ for all $d \ge 1$ and
  $c_1 \neq 0$; `chebyshevOptimalityGap_eq_zero_iff` characterizes vanishing of the excess gap;
  `chebyshevOptimalityGap_neg_window` and `deg_one_not_unique_pos_window_zero_gap` witness the sign
  symmetry and $d = 1$ scale family; and `existsUnique_pos_window_zero_gap` proves existence and
  uniqueness of $(c_1^*, c_2^*) = ((b - a)/2, (a + b)/2)$ with $c_1^* > 0$ for all $d \ge 2$.

## Source & Attribution

- **Title**: *Learning to Discover Iterative Spectral Algorithms*
- **Author(s)**: Zihang Liu, Oleg Balabanov, Yaoqing Yang, Michael W. Mahoney
- **Copyright**: Copyright © 2026 Zihang Liu, Oleg Balabanov, Yaoqing Yang, Michael W. Mahoney
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.09530 (`arXiv:2602.09530v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, and theorems in `Papers.arxiv_2602_09530` are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms
and zero external megatheorem dependencies.

- **Formalized mathematical content**:
  - Section 3 (`sections/problem_setup.tex`) & Appendix A.1 (`sections/appendix.tex`): modular
    three-block state transitions ($\mathbf{M}_0, \mathbf{M}_k, \mathbf{M}_d$), matrix-state and
    matrix-free vector-state recurrences, equivalence with scalar polynomial evaluation
    $P(\mathbf{X})$, Proposition 3.1 (affine three-term polynomial recurrence) and Chebyshev
    recurrence specialization, Proposition 3.2 (homogeneous three-term basis generation and learned
    terminal expansion), logarithmic convergence-rate ratio $\rho_{\log}$, and higher-order
    quadratic, rational resolvent, heavy-ball, and Nesterov transitions.
  - Section 4 (`sections/methodology_arxiv.tex`) & Appendices B–C (`sections/appendix.tex`): exact
    Gaussian error linear unit activation ($\mathrm{GeLU}$), backbone transition layer with learned
    scaling factor (Algorithm 1), boundary-anchored spectral probe window truncation/padding,
    eigenvalue and linear-system embedding layers (Algorithms 2 and 3), diagonal reduction and
    spectral similarity invariance, scale-invariant state normalization, clamped three-term
    training losses, and dynamic anchor-layer weighting.
  - Sections 5.1, 5.4 (`sections/experiments_arxiv.tex`), & 6 (`sections/discussions.tex`) and
    Appendices A.2, C.2, E, & G (`sections/appendix.tex`): Courant–Fischer eigenvalue separation
    metric and power/Chebyshev filter bounds, preconditioned linear-system operator-norm residual
    and its exact symmetric spectral reduction, Richardson and Chebyshev residual minimax optimality,
    symmetric positive-definite inverse square-root error and covariance whitening residual,
    equioscillation and minimal-norm Chebyshev window conditions, unique positive-window recovery
    for $d \ge 2$, and end-to-end bridges from the state recurrence and neural engine to Chebyshev
    filters and scale-invariant downstream metrics.
- **Non-theorem empirical content outside mathematical scope**: numerical benchmark tables and
  convergence plots on SuiteSparse matrices, synthetic Sobol-sampled training runs, and *E. coli*
  DNA $9$-mer Gram matrices (Section 5, Tables 1–4, Figures 2–14).
- **Statement discrepancies**: see `## Formalization Notes` for four minor notation and formula
  discrepancies in `arXiv:2602.09530v2` along with their machine-checked counterexample witnesses
  and amended theorems.

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2602_09530.lean` | Umbrella module re-exporting all formalization modules |
| `Papers/arxiv_2602_09530/Defs.lean` | Three-term recurrence coefficients, block transition matrices, matrix/vector/polynomial iterations, normalization, and Appendix A.1 extensions |
| `Papers/arxiv_2602_09530/StateRecurrence.lean` | Block-polynomial equivalence, Propositions 3.1 and 3.2, Chebyshev recurrence, degree and leading-coefficient formulas, diagonal/similarity invariance, and state normalization |
| `Papers/arxiv_2602_09530/NeuralEngine.lean` | Exact GeLU activation, Algorithms 1–3, boundary-anchored probe windows, $\rho_{\log}$ objective, three-term losses, and anchor-layer schedules |
| `Papers/arxiv_2602_09530/SpectralTasks.lean` | Eigenvalue separation, linear-system normalized residual, metric scale-invariance, inverse square-root and whitening errors, and Chebyshev preconditioner minimax optimality |
| `Papers/arxiv_2602_09530/ChebyshevMinimax.lean` | Chebyshev minimax window verification objective, equioscillation and minimal-norm conditions, unique optimal window recovery, and end-to-end recurrence/engine synthesis |
| `## Formalization Notes` | Documented statement discrepancies and compiling witnesses |
